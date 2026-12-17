import Svm.Harness.BlockCapture
import Svm.Conformance.Observable

/-!
# `block` fixtures

Executes one block the way Firedancer's harness does
(`fd_solfuzz_pb_block_run`, `src/flamenco/runtime/tests/fd_block_harness.c`)
and compares the bank hash and the capitalization.

Compared: the bank hash, capitalization, block cost, leader schedule and
post-state of the reported stake delegations.
-/

namespace Svm.Harness.BlockTest

def hex (b : ByteArray) : String :=
  b.foldl (fun s x => s ++ String.singleton (Nat.digitChar (x.toNat / 16))
    ++ String.singleton (Nat.digitChar (x.toNat % 16))) ""

/-- A block fixture after running the model on it. -/
structure Run where
  /-- The expected effects. -/
  out : Pb.Msg
  o : BlockOutcome
  /-- Addresses of the fixture's accounts. -/
  keys : Array Pubkey
  leaderStakes : Array VoteStake
  /-- What the probe reported, transaction by transaction. -/
  trace : Array String := #[]

/-- What can be checked of one transaction from its outcome alone: that the
model included it, and the conditions `commit_conserves` assumes
(`Svm/Proof/Conservation.lean`). -/
def outcomeTrace (i : Nat) (r : TxnOutcome) : Array String := Id.run do
  if let .rejected _ := r then return #[s!"txn {i}: rejected by the model"]
  let mut tr := #[]
  if r.signatureFee + r.priorityFee > 2 ^ 64 - 1 then
    tr := tr.push s!"txn {i}: fee does not fit in 64 bits"
  if let .executed r none := r then
    let a := r.admitted
    if !a.writable.getD 0 false then
      tr := tr.push s!"txn {i}: succeeded with a fee payer that is not writable"
    if r.after.size ≠ a.keys.size then
      tr := tr.push s!"txn {i}: execution returned {r.after.size} accounts for {a.keys.size} keys"
  return tr

/-- Which accounts address lookup tables see during step-by-step execution. -/
inductive LookupTableView where
  | currentTransaction | parentSlot

def LookupTableView.txnBank (view : LookupTableView) (b : SlotBank) (sysvars : SysvarCache) : Bank :=
  match view with
  | .currentTransaction => { Exec.bankWith b sysvars with parentAccount := b.account }
  | .parentSlot => Exec.bankWith b sysvars

private def finalizeRuntime (bank : SlotBank) (poh : ByteArray) (results : List TxnOutcome) :
    BlockResult BlockOutcome := do
  let some (bank, bankHash) := bank.finalize poh | throw (.failed .finalize)
  return { bank, bankHash, results }

/-- Firedancer's block fixture calls the runtime's prepare, execute and finalize
functions directly. The fixture format has no ledger footer. -/
def executeRuntimeFixture (programs : Exec.ProgramCache) (bank : SlotBank)
    (txns : List Txn) (poh : ByteArray) : BlockResult BlockOutcome := do
  let bank ← bank.prepareBlock
  let (bank, results) ← Exec.blockTxns programs bank txns
  finalizeRuntime bank poh results

/-- Run the instrumented transaction fold shared by fixtures and mainnet replay. -/
private def runTraced (setup : BlockSetup) (bank : SlotBank) (out : Pb.Msg) (view : LookupTableView)
    (afterTxns : SlotBank → BlockResult SlotBank)
    (probe : Nat → ByteArray → SlotBank → Array String := fun _ _ _ => #[]) :
    Except (String ⊕ Halt BlockError) Run := do
  let prepared ← bank.prepareBlock.mapError Sum.inr
  let programs := setup.programs.forFeatures prepared.features
  let (b, results, trace, _) ← setup.txns.zipIdx.foldlM
      (init := (prepared, (#[] : Array TxnOutcome), (#[] : Array String), Exec.SysvarMemo.empty))
      fun (b, rs, tr, sysvars) (tx, i) => do
    let tr := tr ++ probe i (setup.sigs.getD i ByteArray.empty) b
    let sysvars := sysvars.refresh b
    let r ← (Exec.executeTxn programs (view.txnBank b sysvars.cache) tx).mapError (Sum.inr ∘ Halt.gap)
    let tr := tr ++ outcomeTrace i r
    let bPrev := b
    let b ← (b.commit tx r).mapError (Sum.inr ∘ Halt.failed)
    -- Lamports are conserved by every included transaction
    -- (`Svm/Proof/Conservation.lean`).
    let tr :=
      let held (x : SlotBank) : Nat := r.keys.foldl (fun s k => s + (x.get k).lamports) 0
      if held b + r.signatureFee + r.priorityFee ≠ held bPrev then
        tr.push s!"txn {i}: lamports not conserved ({held bPrev} before, {held b} after, fee {r.signatureFee + r.priorityFee})"
      else tr
    -- A durable nonce is spent by the transaction that uses it
    -- (`Svm/Proof/Nonce.lean` proves this for failed transactions only).
    let tr := match r.nonce.bind fun n => r.keys[n.index]? with
      | some key =>
        if ((storedNonce (b.get key)).map (·.2)) == some tx.recentBlockhash then
          tr.push s!"txn {i}: its durable nonce is still usable after the transaction"
        else tr
      | none => tr
    return (b, rs.push r, tr, sysvars)
  let b ← (afterTxns b).mapError Sum.inr
  let o ← (finalizeRuntime b setup.poh results.toList).mapError Sum.inr
  return { out, o, keys := setup.captured.keys, leaderStakes := setup.bank.leaderStakes, trace }

/-- Trace a ledger block, including the same footer checks as direct execution. -/
def runBank (setup : BlockSetup) (bank : SlotBank) (out : Pb.Msg) (view : LookupTableView)
    (footer : Option Footer := none)
    (probe : Nat → ByteArray → SlotBank → Array String := fun _ _ _ => #[]) :=
  runTraced setup bank out view (·.applyFooter footer) probe

def blockError : Halt BlockError → String
  | .gap g => s!"unmodelled: {g}"
  | .failed .rejected => "invalid block: rejected transaction"
  | .failed .costLimit => "invalid block: transaction exceeds slot cost limits"
  | .failed .prepare => "unmodelled: block not executable (malformed sysvars)"
  | .failed .missingFooter => "invalid block: missing Alpenglow footer"
  | .failed .invalidRewardCertificate => "invalid block: invalid footer reward certificate"
  | .failed .finalize => "unmodelled: block not executable (malformed sysvars or fee reward without leader)"

def fromOutcome (setup : BlockSetup) (out : Pb.Msg) (o : BlockOutcome) : Except String Run := do
  let trace := o.results.toArray.zipIdx.foldl (fun tr (r, i) => tr ++ outcomeTrace i r) #[]
  return { out, o, keys := setup.captured.keys, leaderStakes := setup.bank.leaderStakes, trace }

/-- Execution-only replay from already parsed transactions. -/
def runSpec (setup : BlockSetup) (bank : SlotBank) (out : Pb.Msg) (footer : Option Footer := none) :
    Except String Run := do
  let blk : Block := { txns := setup.txns.toList, blockhash := setup.poh, footer }
  fromOutcome setup out (← (Exec.executeBlock setup.programs bank blk).mapError blockError)

private def runFixtureCtx (input out : Pb.Msg) : Except (String ⊕ Halt BlockError) Run := do
  let capture ← (BlockCapture.decode input).mapError Sum.inl
  let setup ← capture.fixtureSetup.mapError Sum.inl
  runTraced setup setup.bank out .currentTransaction pure

private def fixture (bytes : ByteArray) : Except String (Pb.Msg × Pb.Msg) := do
  let some fx := Pb.decode bytes | throw "undecodable fixture"
  let some input := fx.sub 2 | throw "bad input"
  if !fx.has 3 then throw "noeffects: fixture has no effects"
  let some out := fx.sub 3 | throw "bad output"
  return (input, out)

def run (bytes : ByteArray) : Except String Run := do
  let (input, out) ← fixture bytes
  (runFixtureCtx input out).mapError (Sum.elim id blockError)

private def checkResult (r : BlockResult BlockOutcome) (out : Pb.Msg) (details : Bool) : Except String (Array String) := do
  let inspect := r.toBool && !out.bool 1 && details
  let cost := if inspect then (out.sub 4).map (·.nat 1) else none
  let schedule := if inspect then out.sub 5 else none
  let some rows := (if inspect then out.subs 6 else some #[]) | throw "bad stake delegations"
  let keys ← rows.mapM fun row =>
    match Pubkey.ofBytes? (row.bytes 1) with | some k => pure k | none => throw "bad stake delegation key"
  let got ← (Conformance.observeBlock ⟨cost.isSome, keys, schedule.isSome⟩ r).mapError blockError
  let .committed effects := got | return if out.bool 1 then #[] else #["model rejected a block expected to succeed"]
  if out.bool 1 then return #["model accepted a block expected to fail"]
  let mut errs : Array String := #[]
  if effects.capitalization ≠ out.nat 2 then
    errs := errs.push s!"capitalization {effects.capitalization}, expected {out.nat 2}"
  if effects.bankHash ≠ out.bytes 3 then
    errs := errs.push s!"bank hash {hex effects.bankHash}, expected {hex (out.bytes 3)}"
  if effects.cost ≠ cost then errs := errs.push s!"block cost {effects.cost}, expected {cost}"
  for row in rows, s in effects.stakes do
    let some s := s | return errs.push s!"missing stake {hex (row.bytes 1)}"
    if s ≠ ⟨row.bytes 2, row.nat 3, row.nat 4, row.nat 5, row.nat 6, row.nat 7, row.nat 8⟩ then
      errs := errs.push s!"stake delegation {hex (row.bytes 1)} differs"
  if let some ls := schedule then
    let some s := effects.leaders | throw "unmodelled: no leader schedule"
    if s ≠ ⟨ls.nat 1, ls.nat 2, ls.nat 3, ls.nat 4, ls.nat 5, ls.bytes 6⟩ then
      errs := errs.push s!"leader schedule differs (hash {hex s.digest}, expected {hex (ls.bytes 6)})"
  return errs

def check (bytes : ByteArray) : Except String (Array String) := do
  let (input, out) ← fixture bytes
  let r ← match runFixtureCtx input out with
    | .ok r => pure (.ok r.o)
    | .error (.inl msg) => throw msg
    | .error (.inr halt) => pure (.error halt)
  checkResult r out true

/-- The state a block leaves, for building the next slot's fixture
(`tools/fd_oracle/gen_chain.py`): the accounts that exist among those the
fixture or its transactions name, then the bank's fields.  Little endian;
byte strings are length-prefixed. -/
def dump (bytes : ByteArray) : Except String ByteArray := do
  let r ← run bytes
  let b := r.o.bank
  let u64 (n : Nat) : ByteArray := storeLE (ByteArray.mk (Array.replicate 8 0)) 0 n 8
  let str (x : ByteArray) : ByteArray := u64 x.size ++ x
  let extra := #[Pubkey.sysvarClock, Pubkey.sysvarSlotHashes, Pubkey.sysvarSlotHistory,
    Pubkey.sysvarRecentBlockhashes, Pubkey.sysvarLastRestartSlot, Pubkey.incinerator]
    ++ r.leaderStakes.map (·.node) ++ r.leaderStakes.map (·.blockRevenueCollector)
    ++ r.leaderStakes.map (·.vote)
  let keys := (r.keys ++ extra ++ r.o.results.foldl (fun (acc : Array Pubkey) (x : TxnOutcome) => acc ++ x.keys) #[]).toList.eraseDups
  let live : List (Pubkey × Account) := keys.filterMap fun k => (b.account k).map (k, ·)
  let accts := live.foldl (init := u64 live.length) fun (acc : ByteArray) ((k, a) : Pubkey × Account) =>
    acc ++ k.bytes ++ u64 a.lamports ++ a.owner.bytes ++ ByteArray.mk #[if a.executable then 1 else 0]
      ++ str a.data
  let g := b.feeRateGovernor
  return accts ++ r.o.bankHash ++ b.lthash ++ u64 b.capitalization ++ u64 b.signatureCount
    ++ u64 b.lamportsPerSignature ++ u64 g.targetLamportsPerSignature ++ u64 g.targetSignaturesPerSlot
    ++ u64 g.minLamportsPerSignature ++ u64 g.maxLamportsPerSignature ++ u64 g.burnPercent
    ++ b.blockhashQueue.foldl (fun acc (h, lps) => acc ++ h ++ u64 lps) (u64 b.blockhashQueue.size)

/-- The inner hash of the bank `b` builds on: its bank hash is the hash of
this and the lattice hash `b` starts from (`SlotBank.bankHash`). The parent's
own parent bank hash is the newest entry of the slot hashes sysvar `b` starts
with, its signature count is `b.parentSignatureCount` and its blockhash the
newest of `b`'s queue. Refused unless it opens `b.parentBankHash`, as when the
parent crossed a hard fork. -/
def parentInner (b : SlotBank) : Except String ByteArray := do
  let some hashes := (b.account Pubkey.sysvarSlotHashes).bind (SlotHashesSysvar.decode ·.data)
    | throw "the parent bank has no slot hashes sysvar"
  let some (_, grand) := hashes.entries[0]? | throw "the parent bank's slot hashes are empty"
  let some (last, _) := b.blockhashQueue.back? | throw "the parent bank's blockhash queue is empty"
  let inner := Crypto.Sha256.hash (grand ++ Bytes.le 8 b.parentSignatureCount ++ last)
  unless Crypto.Sha256.hash (inner ++ b.lthash) == b.parentBankHash do
    throw "the parent's slot hash, signature count and blockhash do not open its bank hash"
  return inner

/-- The `SBNK` record of a replayed block (layout at `bankChange`) that ran
on `pre`: every address the block wrote (`post.changes`, which starts empty in
`pre`) whose live account differs between `pre` and `post`. Every write goes
through `SlotBank.put`, which moves the lattice hash by the written account's
image minus the one it replaces, so these changes take `pre.lthash` to
`post.lthash` exactly. -/
def encodeBankChange (pre : SlotBank) (poh : ByteArray) (r : Run) : Except String ByteArray := do
  let post := r.o.bank
  let inner ← parentInner pre
  let live (a : Option Account) : Option Account := a.filter (·.lamports != 0)
  let side : Option Account → ByteArray
    | none => ByteArray.mk #[0]
    | some a => ByteArray.mk #[1] ++ Bytes.le 8 a.lamports ++ a.owner.bytes
        ++ ByteArray.mk #[if a.executable then 1 else 0] ++ Bytes.le 8 a.data.size ++ a.data
  let (body, n) := post.changes.foldl (init := (ByteArray.empty, 0)) fun (body, n) k _ =>
    let a := live (pre.account k)
    let b := live (post.account k)
    let same := match a, b with
      | none, none => true
      | some x, some y => x.lamports == y.lamports && x.data == y.data && x.owner.bytes == y.owner.bytes
          && x.executable == y.executable
      | _, _ => false
    if same then (body, n) else (body ++ k.bytes ++ side a ++ side b, n + 1)
  let crossed := (post.hardForks.foldl (init := 0) fun n (s, c) =>
    if post.parentSlot < s && s ≤ post.slot then n + c else n) % 2 ^ 64
  return "SBNK".toUTF8 ++ Bytes.le 4 2 ++ Bytes.le 8 post.slot ++ Bytes.le 8 post.parentSlot
    ++ Bytes.le 8 crossed ++ post.parentBankHash ++ inner ++ poh ++ r.o.bankHash
    ++ Bytes.le 8 post.signatureCount ++ pre.lthash ++ post.lthash ++ Bytes.le 8 n ++ body

/-- A block fixture as one bank's account changes, for proofs of the bank
hash: every account the block changed, before and after, with the lattice
hash and bank hash on both sides, and the parent's inner hash, which with the
parent lattice hash opens the parent bank hash.  Refused unless the model's
bank hash is the one the fixture expects.  Little endian:

    "SBNK"  u32 2  u64 slot  u64 parent slot  u64 hard forks crossed
    parent bank hash (32)  parent inner hash (32)  blockhash (32)  bank hash (32)
    u64 signature count  parent lattice hash (2048)  lattice hash (2048)
    u64 changes;  per change: address (32), the account before, the account after
    an account: u8 0 when it does not exist, else
                u8 1  u64 lamports  owner (32)  u8 executable  u64 length  data

The parent inner hash is `sha256(parent's parent bank hash ‖ LE64 parent's
signature count ‖ parent's blockhash)`; an account that holds no lamports
does not exist. -/
def bankChange (bytes : ByteArray) : Except String ByteArray := do
  let (input, out) ← fixture bytes
  let capture ← BlockCapture.decode input
  let setup ← capture.fixtureSetup
  let r ← (runFixtureCtx input out).mapError (Sum.elim id blockError)
  if r.o.bankHash != out.bytes 3 then throw "the model's bank hash is not the fixture's"
  encodeBankChange setup.bank setup.poh r

/-- Two runtime fixtures in a row: `first` is a block fixture
and `second` the fixture `gen_chain.py` built on the model's state after
it.  The second block is executed on the bank the first one left, without
going through the second fixture's accounts, and compared with what
Firedancer reported for it. -/
def checkChain (first second : ByteArray) : Except String (Array String) := do
  let r ← run first
  let some fx := Pb.decode second | throw "undecodable fixture"
  let some input := fx.sub 2 | throw "bad input"
  let some out := fx.sub 3 | throw "noeffects: fixture has no effects"
  let some bankm := input.sub 6 | throw "bad bank"
  let some txms := input.subs 1 | throw "bad txns"
  let txns ← txms.mapM TxnTest.parseTxn
  -- `gen_chain.py` dumps the accounts and the bank's fields but not the
  -- status cache, so Firedancer runs the second block with an empty one (and
  -- the generator reuses the first block's transactions in it).
  let cache := Exec.ProgramCache.build r.o.bank.features (r.keys.filterMap r.o.bank.account)
  let parent := { r.o.bank with processed := ∅ }
  let child := parent.child r.o.bankHash (bankm.nat 4)
  checkResult (executeRuntimeFixture cache child txns.toList (bankm.bytes 10)) out false

end Svm.Harness.BlockTest
