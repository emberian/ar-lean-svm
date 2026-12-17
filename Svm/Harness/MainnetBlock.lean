import Svm.Harness.BlockTest
import Svm.Harness.SignedDump

/-!
# Mainnet blocks

A block as Firedancer dumps it while replaying a ledger (`[capture]
dump_block_to_pb`): `block-<slot>.blockctx`, the block's transactions and
the accounts they can touch as of the parent slot, and
`block-<slot>.footer`, written by the patch in
`tools/fd_oracle/replay_dump.patch`: the bank hash and capitalization
Firedancer computed, the footer's inputs, and the accounts the footer wrote.

A block can also come from a snapshot of its parent slot and the block's own
shreds (`solcap capture` in dregg-winter-workshop `consensus/solcap`). Its
`.footer` is then a `SOLCAP01` sidecar: the bank hash the leader wrote into
the block footer, the lattice hash and capitalization after the block only
where a snapshot of that slot gives them, the footer's certificates as signer
ranks, and the validators those ranks index. There is no Firedancer reward
plan to compare with and no footer post-state. In a chain of such captures
every context holds the accounts as of the first block's parent, and only the
first one holds its parent's bank fields.

The model executes the block and must arrive at the same bank hash, which is
the one the cluster agreed on.
-/

namespace Svm.Harness.MainnetBlock

structure Side where
  slot : Nat
  bankHash : ByteArray
  /-- The accounts lattice hash after the block, when the capture knows it. -/
  lthash : Option ByteArray
  /-- The capitalization after the block, when the capture knows it. -/
  capitalization : Option Nat
  footer : Option Footer
  /-- What Firedancer derived from the footer; the model derives it itself
  and is compared with this. -/
  plan : Option FooterPlan := none
  /-- The validators of the epoch as Firedancer's stake snapshot has them:
  vote account, identity, stake, compressed BLS key and whether that key
  is valid. -/
  validators : Array (Pubkey × Pubkey × Nat × ByteArray × Bool) := #[]
  /-- Accounts the footer wrote, as Firedancer left them. -/
  post : Array (Pubkey × Account)
  /-- Whether the context's bank fields and accounts are the parent's as
  observed. A `SOLCAP01` capture of a later block in a chain holds the
  accounts as of the chain's first parent and that parent's bank fields; only
  a chained replay can run it, on its own bank. -/
  parentObserved : Bool := true

structure Rd where
  b : ByteArray
  pos : Nat := 0

def Rd.take (r : Rd) (n : Nat) : Except String (ByteArray × Rd) :=
  if r.pos + n ≤ r.b.size then pure (r.b.extract r.pos (r.pos + n), { r with pos := r.pos + n })
  else throw "truncated sidecar"
def Rd.nat (r : Rd) (n : Nat) : Except String (Nat × Rd) := do
  let (x, r) ← r.take n; pure (loadLE x 0 n, r)
def Rd.key (r : Rd) : Except String (Pubkey × Rd) := do
  let (x, r) ← r.take 32
  match Pubkey.ofBytes? x with
  | some k => pure (k, r)
  | none => throw "bad key"
def Rd.i64 (r : Rd) : Except String (Int × Rd) := do
  let (x, r) ← r.nat 8; pure (Alpenglow.toI64 x, r)

def Rd.many (item : Rd → Except String (α × Rd)) : Nat → Rd → Except String (Array α × Rd)
  | 0, r => pure (#[], r)
  | n + 1, r => do
    let (x, r) ← item r
    let (xs, r) ← Rd.many item n r
    pure (#[x] ++ xs, r)

/-- An account as the dump tools write it. -/
def Rd.acct (r : Rd) : Except String ((Pubkey × Account) × Rd) := do
  let (k, r) ← r.key
  let (lamports, r) ← r.nat 8
  let (owner, r) ← r.key
  let (ex, r) ← r.nat 1
  let (len, r) ← r.nat 8
  let (data, r) ← r.take len
  pure ((k, { lamports, data, owner, executable := ex ≠ 0 }), r)

/-- `block-<slot>.post`: accounts as Firedancer left them after the block. -/
partial def parsePost (bytes : ByteArray) : Except String (Array (Pubkey × Account)) := do
  let mut r : Rd := { b := bytes }
  let mut out := #[]
  while r.pos < bytes.size do
    let (x, r') ← r.acct
    out := out.push x
    r := r'
  return out

def parseFiredancerSide (bytes : ByteArray) : Except String Side := do
  let r : Rd := { b := bytes }
  let (magic, r) ← r.take 8
  if magic ≠ "FDFOOT01".toUTF8 then throw "not a footer sidecar"
  let (slot, r) ← r.nat 8
  let (bankHash, r) ← r.take 32
  let (lthash, r) ← r.take 2048
  let (capitalization, r) ← r.nat 8
  let (hasFooter, r) ← r.nat 1
  if hasFooter = 0 then
    if r.pos != bytes.size then throw "unexpected data after absent footer"
    return { slot, bankHash, lthash := some lthash, capitalization := some capitalization, footer := none, post := #[] }
  if hasFooter != 1 then throw "invalid footer presence flag"
  let (time, r) ← r.nat 8
  let (_, r) ← r.take 32
  let (planOk, r) ← r.nat 1
  if planOk = 0 then throw "sidecar without a reward plan"
  let (hasReward, r) ← r.nat 1
  let (rewardSlot, r) ← r.nat 8
  let (rewardTime, r) ← r.i64
  let (totalStake, r) ← r.nat 8
  let (maxReward, r) ← r.nat 8
  let (slotsPerEpoch, r) ← r.nat 8
  let (migrationEpoch, r) ← r.nat 8
  let (_, r) ← r.nat 8
  let (hasFinal, r) ← r.nat 1
  let (finalSlot, r) ← r.nat 8
  let (finalTime, r) ← r.i64
  let (leaderVote, r) ← r.key
  let signer (r : Rd) : Except String ((Pubkey × Nat) × Rd) := do
    let (k, r) ← r.key; let (stake, r) ← r.nat 8; pure ((k, stake), r)
  let (n, r) ← r.nat 4
  let (rewardSigners, r) ← Rd.many signer n r
  let (m, r) ← r.nat 4
  let (finalSigners, r) ← Rd.many signer m r
  let (cnt, r) ← r.nat 4
  let (post, r) ← Rd.many Rd.acct cnt r
  if r.pos ≥ bytes.size then throw "sidecar without validator tables (re-dump with the current patch)"
  let validator (r : Rd) : Except String ((Pubkey × Pubkey × Nat × ByteArray × Bool × Nat) × Rd) := do
    let (vote, r) ← r.key
    let (node, r) ← r.key
    let (stake, r) ← r.nat 8
    let (bls, r) ← r.take 48
    let (ok, r) ← r.nat 1
    let (rank, r) ← r.nat 2
    pure ((vote, node, stake, bls, ok ≠ 0, rank), r)
  let certTable (r : Rd) : Except String ((Array (Pubkey × Pubkey × Nat × ByteArray × Bool × Nat) × List Nat) × Rd) := do
    let (present, r) ← r.nat 1
    if present = 0 then return ((#[], []), r)
    let (n, r) ← r.nat 4
    let (vs, r) ← Rd.many validator n r
    let (m, r) ← r.nat 4
    let (ranks, r) ← Rd.many (fun r => r.nat 2) m r
    pure ((vs, ranks.toList), r)
  let ((rewardTable, rewardRanks), r) ← certTable r
  let ((finalTable, finalRanks), _) ← certTable r
  let table := if rewardTable.isEmpty then finalTable else rewardTable
  let footer : Footer :=
    { producerTimeNanos := time
      reward := if hasReward = 0 then none else some { slot := rewardSlot, ranks := rewardRanks }
      final := if hasFinal = 0 then none else some { slot := finalSlot, ranks := finalRanks } }
  let plan : FooterPlan :=
    { leaderVote
      reward := if hasReward = 0 then none else some
        { slot := rewardSlot, timeNanos := rewardTime, totalStake, maxReward, slotsPerEpoch
          migrationEpoch, signers := rewardSigners.toList }
      final := if hasFinal = 0 then none else some
        { slot := finalSlot, timeNanos := finalTime, signers := finalSigners.toList.map (·.1) } }
  return { slot, bankHash, lthash := some lthash, capitalization := some capitalization, footer := some footer
           plan := some plan, post
           validators := table.map fun (vote, node, stake, bls, ok, _) => (vote, node, stake, bls, ok) }

/-- A `SOLCAP01` sidecar: slot, bank hash, whether the context's parent bank
and accounts are observed (`Side.parentObserved`), a flag and the lattice hash, a flag
and the capitalization, a flag and the footer (producer time; the reward and
the finalization certificate, each a flag, slot, `u32` count and `u16`
ranks), then the validators: `u32` count and per validator vote account,
identity, stake, compressed BLS key and whether it is valid. -/
def parseSolcapSide (bytes : ByteArray) : Except String Side := do
  let r : Rd := { b := bytes }
  let (magic, r) ← r.take 8
  if magic ≠ "SOLCAP01".toUTF8 then throw "not a SOLCAP01 sidecar"
  let (slot, r) ← r.nat 8
  let (bankHash, r) ← r.take 32
  let (observed, r) ← r.nat 1
  let parentObserved := observed = 1
  let (hasLt, r) ← r.nat 1
  let (lthash, r) ← if hasLt = 1 then (fun (x, r) => (some x, r)) <$> r.take 2048 else pure (none, r)
  let (hasCap, r) ← r.nat 1
  let (capitalization, r) ← if hasCap = 1 then (fun (x, r) => (some x, r)) <$> r.nat 8 else pure (none, r)
  let (hasFooter, r) ← r.nat 1
  if hasFooter = 0 then
    if r.pos != bytes.size then throw "unexpected data after absent footer"
    return { slot, bankHash, lthash, capitalization, footer := none, post := #[], parentObserved }
  let (time, r) ← r.nat 8
  let cert (r : Rd) : Except String (Option Cert × Rd) := do
    let (present, r) ← r.nat 1
    if present = 0 then return (none, r)
    let (slot, r) ← r.nat 8
    let (n, r) ← r.nat 4
    let (ranks, r) ← Rd.many (fun r => r.nat 2) n r
    pure (some { slot, ranks := ranks.toList }, r)
  let (reward, r) ← cert r
  let (final, r) ← cert r
  let (n, r) ← r.nat 4
  let validator (r : Rd) : Except String ((Pubkey × Pubkey × Nat × ByteArray × Bool) × Rd) := do
    let (vote, r) ← r.key
    let (node, r) ← r.key
    let (stake, r) ← r.nat 8
    let (bls, r) ← r.take 48
    let (ok, r) ← r.nat 1
    pure ((vote, node, stake, bls, ok ≠ 0), r)
  let (validators, r) ← Rd.many validator n r
  if r.pos != bytes.size then throw "trailing bytes in a SOLCAP01 sidecar"
  return { slot, bankHash, lthash, capitalization, footer := some { producerTimeNanos := time, reward, final }
           validators, post := #[], parentObserved }

def parseSide (bytes : ByteArray) : Except String Side :=
  if bytes.extract 0 8 == "SOLCAP01".toUTF8 then parseSolcapSide bytes else parseFiredancerSide bytes

/-- Check the sidecar against the replayed slot. A present footer can supply
BLS keys absent from the block context after its validator set is checked. -/
def withBls (s : Side) (setup : BlockSetup) (parentSource : Option EpochAccountSource := none)
    (carried : Option SlotBank := none) : Except String BlockSetup := do
  if s.slot != setup.bank.slot then throw "footer sidecar slot differs from block context"
  if s.footer.isNone then
    -- A recorded absence is judged on the fork being replayed. Older blocks
    -- without Alpenglow footer data remain outside the dump harness's scope.
    let _ ← ((carried.getD setup.bank).applyFooter none).mapError BlockTest.blockError
    throw "unmodelled: block without footer"
  -- A full epoch capture already contains the parent fork's ranked sets.
  -- A certificate may describe a different epoch from this block.
  if setup.epochSource == .epochSnapshot || parentSource == some .epochSnapshot then return setup
  let keys : Std.HashMap ByteArray (Pubkey × Nat × ByteArray × Bool) :=
    s.validators.foldl (fun t (vote, node, stake, bls, ok) => t.insert vote.bytes (node, stake, bls, ok)) {}
  if keys.size ≠ setup.bank.leaderStakes.size then
    throw s!"validator sets differ: {keys.size} in the sidecar, {setup.bank.leaderStakes.size} in the block context"
  let stakes ← setup.bank.leaderStakes.mapM fun v =>
    match keys[v.vote.bytes]? with
    | some (node, stake, bls, ok) =>
      if node ≠ v.node || stake ≠ v.stake then throw "validator sets differ in an identity or a stake"
      else pure { v with blsPubkey := if ok then some bls else none }
    | none => throw "validator of the block context missing in the sidecar"
  return { setup with bank := { setup.bank with leaderStakes := stakes } }

/-- Compare the footer plan the model derives on `b` with Firedancer's. -/
def planDiffs (b : SlotBank) (s : Side) : Array String := Id.run do
  let (some f, some want) := (s.footer, s.plan) | return #[]
  match Alpenglow.plan b f with
  | .error e => return #[s!"footer plan: {e}"]
  | .ok none => return #["footer plan: the model finds the footer invalid"]
  | .ok (some got) =>
    let mut errs := #[]
    if got.leaderVote ≠ want.leaderVote then
      errs := errs.push s!"footer plan: leader vote account {BlockTest.hex got.leaderVote.bytes}, Firedancer {BlockTest.hex want.leaderVote.bytes}"
    let canon (l : List Pubkey) : List String := (l.map fun k => BlockTest.hex k.bytes).mergeSort (· ≤ ·)
    match got.reward, want.reward with
    | some g, some w =>
      if canon (g.signers.map (·.1)) ≠ canon (w.signers.map (·.1))
          || (g.signers.map (·.2)).foldl (· + ·) 0 ≠ (w.signers.map (·.2)).foldl (· + ·) 0 then
        errs := errs.push s!"footer plan: reward signers differ ({g.signers.length} computed, {w.signers.length} in the dump)"
      if (g.timeNanos, g.totalStake, g.maxReward, g.slotsPerEpoch, g.migrationEpoch)
          ≠ (w.timeNanos, w.totalStake, w.maxReward, w.slotsPerEpoch, w.migrationEpoch) then
        errs := errs.push s!"footer plan: reward (time, total stake, budget, slots per epoch, migration epoch) {(g.timeNanos, g.totalStake, g.maxReward, g.slotsPerEpoch, g.migrationEpoch)}, Firedancer {(w.timeNanos, w.totalStake, w.maxReward, w.slotsPerEpoch, w.migrationEpoch)}"
    | none, none => pure ()
    | _, _ => errs := errs.push "footer plan: reward certificate present on one side only"
    match got.final, want.final with
    | some g, some w =>
      if canon g.signers ≠ canon w.signers then
        errs := errs.push s!"footer plan: finalization signers differ ({g.signers.length} computed, {w.signers.length} in the dump)"
      if g.timeNanos ≠ w.timeNanos then
        errs := errs.push s!"footer plan: finalization time {g.timeNanos}, Firedancer {w.timeNanos}"
    | none, none => pure ()
    | _, _ => errs := errs.push "footer plan: finalization certificate present on one side only"
    return errs

/-- Validate the replay seed before admitting packets. Both admission and
the signature list use the transaction messages of the same capture. -/
private def signedSetup (input : Pb.Msg) (wire : ByteArray) :
    Except String (BlockSetup × SignedDump.Admitted) := do
  let capture ← BlockCapture.decode input
  let seed ← capture.replayBank
  let a ← SignedDump.checkPackets wire capture.messages
  return (capture.withTxns seed a.verified.txns.toArray, a)

private def checkedSetup (s : Side) (input : Pb.Msg) (wire : ByteArray) :
    Except String (BlockSetup × SignedDump.Admitted) := do
  let (setup, admitted) ← signedSetup input wire
  return (← withBls s setup, admitted)

/-- Two-phase wire replay: only the authenticated projection is executed.
`Exec.wireBlock_eq_verified` relates this split (needed for the protobuf
comparison) to the pure wire entry point. -/
private def runChecked (setup : BlockSetup) (a : SignedDump.Admitted) (bank : SlotBank)
    (input : Pb.Msg) (footer : Option Footer) : Except String BlockTest.Run := do
  BlockTest.fromOutcome setup input (← (Exec.executeVerifiedBlock setup.programs bank a.verified
    setup.poh footer).mapError BlockTest.blockError)

/-- Run the model on a dumped block and compare with what Firedancer computed. -/
private def checkUsing (run : Side → Pb.Msg → Except String BlockTest.Run)
    (ctx side : ByteArray) (post : Option ByteArray) : Except String (Array String) := do
  let s ← parseSide side
  if !s.parentObserved then throw "unmodelled: a capture whose parent bank comes from a chain (use mainnet-chain)"
  let some input := Pb.decode ctx | throw "undecodable block context"
  let r ← run s input
  let mut errs : Array String := #[]
  if r.o.bankHash ≠ s.bankHash then
    errs := errs.push s!"bank hash {BlockTest.hex r.o.bankHash}, expected {BlockTest.hex s.bankHash}"
  if let some cap := s.capitalization then
    if r.o.bank.capitalization ≠ cap then
      errs := errs.push s!"capitalization {r.o.bank.capitalization}, expected {cap}"
  if let some lt := s.lthash then
    if r.o.bank.lthash ≠ lt then errs := errs.push "lthash differs"
  errs := errs ++ planDiffs r.o.bank s ++ r.trace
  if !errs.isEmpty then
    let all ← match post with
      | some p => parsePost p
      | none => pure #[]
    -- Is Firedancer's lattice hash the parent's plus the changes to the
    -- dumped accounts?  And does the model write outside the dump?
    if post.isSome then
      let some bankm := input.sub 6 | throw "bad bank"
      let some acctMsgs := input.subs 2 | throw "bad accounts"
      let pre ← acctMsgs.mapM parseAcct
      let accounts := CapturedAccounts.ofRows pre
      let explained := all.foldl (init := bankm.bytes 12) fun h (k, a) =>
        LtHash.update h k ((accounts.lookup k).getD emptyAccount) (if a.lamports = 0 then emptyAccount else a)
      if let some lt := s.lthash then
        errs := errs.push (if explained = lt then "Firedancer's lthash is explained by the dumped accounts"
          else "Firedancer's lthash is NOT explained by the dumped accounts")
      let dumped : Std.HashSet ByteArray := all.foldl (fun t (k, _) => t.insert k.bytes) {}
      for o in r.o.results do
        for k in o.keys, w in o.writable do
          if w && !dumped.contains k.bytes then
            errs := errs.push s!"the model writes {BlockTest.hex k.bytes}, which is not in the dump"
    for (k, a) in s.post ++ all do
      let got := r.o.bank.get k
      if a.lamports = 0 then
        if got.lamports ≠ 0 then errs := errs.push s!"account {BlockTest.hex k.bytes} exists, expected none"
      else if got.lamports ≠ a.lamports || got.owner ≠ a.owner || got.data ≠ a.data
          || got.executable ≠ a.executable then
        let off := (List.range (min got.data.size a.data.size)).find? fun i => got.data.get! i ≠ a.data.get! i
        errs := errs.push s!"account {BlockTest.hex k.bytes}: lamports {got.lamports}/{a.lamports} size {got.data.size}/{a.data.size} first data difference at {off}"
  return errs

def check (ctx side wire : ByteArray) (post : Option ByteArray := none) :=
  checkUsing (fun s input => do
    let (setup, a) ← checkedSetup s input wire
    runChecked setup a setup.bank input s.footer) ctx side post

/-- A captured block as one bank's account changes (`BlockTest.encodeBankChange`),
refused unless the replay reproduces the expected bank hash and, where the
capture knows them, the lattice hash and capitalization. -/
def bankChange (ctx side wire : ByteArray) : Except String ByteArray := do
  let s ← parseSide side
  if !s.parentObserved then throw "a capture whose parent bank comes from a chain (use mainnet-chain)"
  let some input := Pb.decode ctx | throw "undecodable block context"
  let (setup, a) ← checkedSetup s input wire
  let r ← runChecked setup a setup.bank input s.footer
  if r.o.bankHash ≠ s.bankHash then throw "the model's bank hash is not the expected one"
  if let some lt := s.lthash then
    if r.o.bank.lthash ≠ lt then throw "the model's lattice hash is not the expected one"
  if let some cap := s.capitalization then
    if r.o.bank.capitalization ≠ cap then throw "the model's capitalization is not the expected one"
  BlockTest.encodeBankChange setup.bank setup.poh r

def checkExecutionOnly (ctx side : ByteArray) (post : Option ByteArray := none) :=
  checkUsing (fun s input => do
    let capture ← BlockCapture.decode input
    let setup ← withBls s (← capture.replaySetup)
    BlockTest.runSpec setup setup.bank input s.footer) ctx side post

/-! ## Chained replay

A dumped block starts from the accounts Firedancer had.  In a chain, only
the first block does: each later block runs on the bank the model itself
left (`SlotBank.child`), and an account comes from the dump only if no
earlier block of the chain had it in view.  An error in any account, balance
or counter therefore carries into the following blocks, and the model's
state is also compared with the dump's, account by account, wherever they
overlap. -/

/-- The model's state after the blocks so far. -/
structure Chain where
  bank : SlotBank
  bankHash : ByteArray
  /-- Authority of the initial bank. A later sparse dump cannot downgrade a
  carried snapshot, nor can a later full dump replace the carried epoch state. -/
  epochSource : EpochAccountSource
  /-- Addresses observed or written, including known absences. Values live
  in `bank`; this set records only the extent of sparse-replay knowledge. -/
  known : Std.HashSet ByteArray := {}

/-- Fill previously unseen addresses only. A known absence is authoritative
even if a later capture reports a live account. -/
private def fillUnseen (known : Std.HashSet ByteArray) (captured : CapturedAccounts)
    (s : AccountStore) (k : Pubkey) : AccountStore :=
  if known.contains k.bytes then s
  else s.set k ((captured.lookup k).bind Account.live?)

/-- Continue the model's bank. The dump supplies a slot number and fallback
account observations, never the fork's epoch state, fees, hashes or capitalization. -/
def Chain.replayChild (c : Chain) (slot : Nat) (captured : CapturedAccounts) : SlotBank :=
  let child := c.bank.child c.bankHash slot
  let parentStore := captured.keys.foldl (fillUnseen c.known captured) child.parentStore
  { child with parentStore }

theorem Chain.replayChild_lookup (c : Chain) (slot : Nat) (captured : CapturedAccounts) (k : Pubkey) :
    (c.replayChild slot captured).parentAccount k =
      if !c.known.contains k.bytes && captured.keys.contains k then (captured.lookup k).bind Account.stored?
      else c.bank.account k := by
  have step (s : AccountStore) (q : Pubkey) :
      (fillUnseen c.known captured s q).lookup k =
        if !c.known.contains k.bytes && (q == k) then (captured.lookup k).bind Account.stored? else s.lookup k := by
    by_cases same : q = k
    · subst q; cases h : c.known.contains k.bytes <;> cases v : captured.lookup k <;>
        simp [fillUnseen, h, v, AccountStore.lookup_set] <;> exact Account.map_live? _
    · by_cases known : c.known.contains q.bytes <;>
        simp [fillUnseen, known, same, Ne.symm same, AccountStore.lookup_set]
  have fold (xs : List Pubkey) (s : AccountStore) :
      (xs.foldl (fillUnseen c.known captured) s).lookup k =
        if !c.known.contains k.bytes && xs.contains k then (captured.lookup k).bind Account.stored? else s.lookup k := by
    induction xs generalizing s with
    | nil => simp
    | cons q xs ih =>
      rw [List.foldl_cons, ih, step]
      by_cases same : q = k <;> cases c.known.contains k.bytes <;> cases h : xs.contains k <;>
        simp_all <;> grind
  simp only [replayChild, SlotBank.parentAccount, ← Array.foldl_toList, Array.contains_toList,
    fold, SlotBank.child, SlotBank.lookup_accounts]

structure ChainStep where
  chain : Chain
  errs : Array String
  /-- Accounts of this block's dump that the chain already knew, and how
  many of them the model has in a different state than the dump. -/
  overlap : Nat := 0
  diverged : Nat := 0
  /-- The block as one bank's account changes (`BlockTest.encodeBankChange`),
  from the bank it ran on. -/
  change : ByteArray := .empty

def sameAccount (a b : Account) : Bool :=
  a.lamports == b.lamports && a.owner == b.owner && a.executable == b.executable
    && a.data.size == b.data.size && hash a.data == hash b.data

private structure Pending where
  side : Side
  input : Pb.Msg
  setup : BlockSetup
  admitted : SignedDump.Admitted
  bank : SlotBank
  epochSource : EpochAccountSource
  known : Std.HashSet ByteArray
  errs : Array String
  overlap : Nat
  diverged : Nat

private def beginStep (prev : Option Chain) (ctx side wire : ByteArray) : Except String Pending := do
  let s ← parseSide side
  let some input := Pb.decode ctx | throw "undecodable block context"
  let parentSource := prev.map Chain.epochSource
  let (setup, admitted) ← signedSetup input wire
  let mut errs : Array String := #[]
  let mut overlap := 0
  let mut diverged := 0
  let known := (prev.map Chain.known).getD {}
  let carried ← match prev with
    | none => pure none
    | some c =>
      if setup.bank.parentSlot ≠ c.bank.slot then
        throw s!"chain broken: block {setup.bank.slot} builds on slot {setup.bank.parentSlot}, the chain is at {c.bank.slot}"
      if !s.parentObserved then
        pure (some (c.replayChild setup.bank.slot setup.captured))
      else
        for (k, reported) in setup.captured.observed do
          if known.contains k then
            let some key := Pubkey.ofBytes? k | throw "invalid captured address"
            let st := c.bank.account key
            overlap := overlap + 1
            let agrees := match st, reported with
              | none, none => true
              | some actual, some expected => sameAccount actual expected
              | _, _ => false
            if !agrees then
              diverged := diverged + 1
              if diverged ≤ 5 then
                errs := errs.push s!"before the block, account {BlockTest.hex k}: model lamports {(st.map (·.lamports)).getD 0} size {(st.map (·.data.size)).getD 0}, dump lamports {(reported.map (·.lamports)).getD 0} size {(reported.map (·.data.size)).getD 0}"
        let child := c.replayChild setup.bank.slot setup.captured
        if child.capitalization ≠ setup.bank.capitalization then
          errs := errs.push s!"before the block, capitalization {child.capitalization}, dump {setup.bank.capitalization}"
        if child.lthash ≠ setup.bank.lthash then errs := errs.push "before the block, lthash differs from the dump's"
        if child.blockhashQueue ≠ setup.bank.blockhashQueue then
          errs := errs.push "before the block, blockhash queue differs from the dump's"
        if child.lamportsPerSignature ≠ setup.bank.lamportsPerSignature then
          errs := errs.push s!"before the block, lamports per signature {child.lamportsPerSignature}, dump {setup.bank.lamportsPerSignature}"
        pure (some child)
  let setup ← withBls s setup parentSource carried
  return ⟨s, input, setup, admitted, carried.getD setup.bank, parentSource.getD setup.epochSource, known, errs, overlap, diverged⟩

private def Pending.finish (p : Pending) (o : BlockOutcome) : Except String ChainStep := do
  let ⟨s, input, setup, _, pre, epochSource, known, errs, overlap, diverged⟩ := p
  let r ← BlockTest.fromOutcome setup input o
  let mut errs := errs
  if r.o.bankHash ≠ s.bankHash then
    errs := errs.push s!"bank hash {BlockTest.hex r.o.bankHash}, expected {BlockTest.hex s.bankHash}"
  if let some cap := s.capitalization then
    if r.o.bank.capitalization ≠ cap then
      errs := errs.push s!"capitalization {r.o.bank.capitalization}, expected {cap}"
  if let some lt := s.lthash then
    if r.o.bank.lthash ≠ lt then errs := errs.push "lthash differs"
  errs := errs ++ planDiffs r.o.bank s ++ r.trace
  -- Remember newly observed pre-state, then overlay the model's actual writes.
  -- A historical certificate signer or reward recipient need not appear in
  -- this block's capture or transactions. A deletion must override later dumps.
  let remember := fun (t : Std.HashSet ByteArray) (k : Pubkey) => t.insert k.bytes
  let known := setup.captured.keys.foldl remember known
  let known := r.o.results.foldl (fun t o => o.keys.foldl remember t) known
  let known := r.o.bank.changes.foldl (fun t k _ => remember t k) known
  let change ← match BlockTest.encodeBankChange pre setup.poh r with
    | .ok change => pure change
    | .error e => do errs := errs.push s!"bank change export: {e}"; pure .empty
  return ⟨⟨r.o.bank, r.o.bankHash, epochSource, known⟩, errs, overlap, diverged, change⟩

/-- Run one step with only this slot's candidates, starting from the carried bank. -/
def chainStep (prev : Option Chain) (ctx side wire : ByteArray) : Except String ChainStep := do
  let p ← beginStep prev ctx side wire
  let o ← (Exec.executeVerifiedBlock p.setup.programs p.bank
    p.admitted.verified p.setup.poh p.side.footer).mapError BlockTest.blockError
  p.finish o

/-- Same admission, parent account view, post-state checks and account delta.
Only the auxiliary image history crosses the boundary outside the chain state. -/
def chainStepCarrying (old : Option Exec.ProgramHistory) (prev : Option Chain) (ctx side wire : ByteArray) :
    Except String (ChainStep × Exec.ProgramHistory) := do
  let p ← beginStep prev ctx side wire
  let (o, next) ← (Exec.executeVerifiedCarrying old p.setup.programs p.bank
    p.admitted.verified p.setup.poh p.side.footer).mapError BlockTest.blockError
  return (← p.finish o, next)

/-- One-step simulation for every prior history, including an unrelated fork:
erasing the auxiliary cache preserves the whole checked chain step or its error. -/
theorem chainStepCarrying_eq (old prev ctx side wire) :
    (chainStepCarrying old prev ctx side wire).map Prod.fst = chainStep prev ctx side wire := by
  unfold chainStepCarrying chainStep
  cases beginStep prev ctx side wire with
  | error => rfl
  | ok p =>
    let b := p.bank
    have h := Exec.executeVerifiedCarrying_eq old p.setup.programs b p.admitted.verified p.setup.poh p.side.footer
    simp only [bind, Except.bind, Exec.executeVerifiedBlock_eq]
    rw [← h]
    cases hc : Exec.executeVerifiedCarrying old p.setup.programs b p.admitted.verified p.setup.poh p.side.footer with
    | error => rfl
    | ok pair =>
      obtain ⟨o, next⟩ := pair
      simp only [Except.mapError, Except.map]
      cases p.finish o <;> rfl

/-- The observable trace of a streamed replay. The `Chain` in a step is
always used as the next parent; the only other state is private to `step`. -/
def chainTrace {σ : Type}
    (step : σ → Option Chain → ByteArray → ByteArray → ByteArray → Except String (ChainStep × σ))
    (state : σ) (prev : Option Chain) : List (ByteArray × ByteArray × ByteArray) → Except String (List ChainStep)
  | [] => .ok []
  | (ctx, side, wire) :: rest => do
    let (st, next) ← step state prev ctx side wire
    return st :: (← chainTrace step next (some st.chain) rest)

/-- Induction over arbitrary signed captures, with no validity, cache-hit
or feature-stability hypotheses. The two runs have identical bank states,
diagnostics and deltas at every successful step and the same first error. -/
theorem chainTraceCarrying_eq (inputs old prev) :
    chainTrace (fun h p c s w => (chainStepCarrying h p c s w).map fun (st, next) => (st, some next))
      old prev inputs =
    chainTrace (fun (_ : Unit) p c s w => (chainStep p c s w).map fun st => (st, ())) () prev inputs := by
  induction inputs generalizing old prev with
  | nil => rfl
  | cons block rest ih =>
    obtain ⟨ctx, side, wire⟩ := block
    have he := chainStepCarrying_eq old prev ctx side wire
    simp only [chainTrace, ← he]
    cases chainStepCarrying old prev ctx side wire with
    | error => rfl
    | ok pair =>
      obtain ⟨st, next⟩ := pair
      exact congrArg (fun r : Except String (List ChainStep) => do return st :: (← r))
        (ih (some next) (some st.chain))

/-- Probe a copy against each successive committed bank without inserting
the copy into the real block. A copy must not be executed: it is rejected
as already processed, or, for a transaction with a durable nonce, because
its nonce has been used.  Returns the copies by outcome and the copies that
were not rejected. -/
def dupCheck (ctx side wire : ByteArray) : Except String (List (String × Nat) × Array String) := do
  let s ← parseSide side
  let some input := Pb.decode ctx | throw "undecodable block context"
  let (setup, _) ← checkedSetup s input wire
  let prepared ← setup.bank.prepareBlock.mapError BlockTest.blockError
  let programs := setup.programs.forFeatures prepared.features
  let mut b := prepared
  let mut sysvars := Exec.SysvarMemo.empty
  let mut counts : List (String × Nat) := []
  let mut bad : Array String := #[]
  for (tx, i) in setup.txns.zipIdx do
    sysvars := sysvars.refresh b
    let first ← (Exec.executeTxn programs (Exec.bankWith b sysvars.cache) tx).mapError fun g =>
      BlockTest.blockError (.gap g)
    b := ← (b.commit tx first).mapError (BlockTest.blockError ∘ Halt.failed)
    sysvars := sysvars.refresh b
    let copy ← (Exec.executeTxn programs (Exec.bankWith b sysvars.cache) tx).mapError fun g =>
      BlockTest.blockError (.gap g)
    let what := if copy.stage ≠ TxnStage.rejected then "EXECUTED"
      else s!"rejected: {repr copy.error}" ++ (if first.nonce.isSome then " (durable nonce)" else "")
    counts := match counts.find? (·.1 = what) with
      | some _ => counts.map fun (w, n) => if w = what then (w, n + 1) else (w, n)
      | none => (what, 1) :: counts
    if copy.stage ≠ TxnStage.rejected then bad := bad.push s!"copy of transaction {i} was executed"
  return (counts, bad)

/-- Pre-state of the accounts of a dumped transaction fixture. -/
def fixturePre (bytes : ByteArray) : Except String (ByteArray × Array AcctState) := do
  let some fx := Pb.decode bytes | throw "undecodable fixture"
  let some input := fx.sub 2 | throw "bad input"
  let some tx := input.sub 1 | throw "bad txn"
  let some acctMsgs := input.subs 2 | throw "bad accounts"
  return ((tx.bytesAll 4).getD 0 .empty, ← acctMsgs.mapM parseAcct)

/-- Run a dumped block and, before each transaction, compare the model's
accounts with the pre-state Firedancer recorded for that transaction. -/
def traceBlock (ctx side wire : ByteArray) (pre : Std.HashMap ByteArray (Array AcctState)) :
    Except String (Array String) := do
  let s ← parseSide side
  let some input := Pb.decode ctx | throw "undecodable block context"
  let probe (i : Nat) (sig : ByteArray) (b : SlotBank) : Array String :=
    match pre[sig]? with
    | none => #[s!"txn {i} {BlockTest.hex (sig.extract 0 8)}: no fixture"]
    | some accts => accts.filterMap fun a =>
      let got := b.get a.address
      let data := a.data.getD ByteArray.empty
      if got.lamports ≠ a.lamports || (a.lamports ≠ 0 && (got.data ≠ data || got.owner ≠ a.owner)) then
        -- Where the data first differs, and how many bytes differ in all.
        let n := min got.data.size data.size
        let diffs := (List.range n).filter fun j => got.data.get! j ≠ data.get! j
        let off := diffs.headD n
        some s!"txn {i} {BlockTest.hex (sig.extract 0 8)}: before it, account {BlockTest.hex a.address.bytes} lamports {got.lamports}/{a.lamports} size {got.data.size}/{data.size} owner {BlockTest.hex (got.owner.bytes.extract 0 8)}/{BlockTest.hex (a.owner.bytes.extract 0 8)}; {diffs.length} bytes differ, first off {off}: {BlockTest.hex (got.data.extract off (off + 32))} / {BlockTest.hex (data.extract off (off + 32))}; {(diffs.take 24).map fun j => (j, got.data.get! j, data.get! j)}"
      else none
  let (setup, _) ← checkedSetup s input wire
  let r ← (BlockTest.runBank setup setup.bank input .parentSlot (footer := s.footer) (probe := probe)).mapError
    (Sum.elim id BlockTest.blockError)
  return r.trace

end Svm.Harness.MainnetBlock
