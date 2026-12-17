import Svm.Harness.Bench

/-!
# Trace statistics of a dumped block

`svm-test trace-stats <block.blockctx> <out-dir>` replays one dumped block the
way `Bench.run` does, with `Svm.TraceStats` on, and writes

* `txns.tsv`: one row per transaction (stage, success, compute units, programs);
* `runs.tsv`: one row per run of the interpreter (transaction, depth, program,
  steps, distinct segments, how it ended, every counter, syscalls);
* `segs.tsv`: one row per straight-line segment of a program that ran;
* `syscalls.tsv`: syscall keys and names.
-/

namespace Svm.Harness.TraceStatsRun

open Svm.TraceStats

def hexDigit (n : Nat) : Char := if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

def hex (x : Nat) (digits : Nat) : String :=
  String.ofList ((List.range digits).reverse.map fun i => hexDigit ((x >>> (4 * i)) % 16))

def syscallNames : List String :=
  ["abort", "sol_panic_", "sol_alloc_free_", "sol_log_", "sol_log_64_", "sol_log_compute_units_",
   "sol_log_pubkey", "sol_create_program_address", "sol_try_find_program_address", "sol_sha256",
   "sol_keccak256", "sol_secp256k1_recover", "sol_sha512", "sol_blake3", "sol_get_clock_sysvar",
   "sol_get_epoch_schedule_sysvar", "sol_get_rent_sysvar", "sol_get_last_restart_slot",
   "sol_get_sysvar", "sol_get_epoch_stake", "sol_memcpy_", "sol_memmove_", "sol_memcmp_",
   "sol_memset_", "sol_invoke_signed_c", "sol_invoke_signed_rust", "sol_set_return_data",
   "sol_get_return_data", "sol_log_data", "sol_get_processed_sibling_instruction",
   "sol_get_stack_height", "sol_get_epoch_rewards_sysvar", "sol_curve_validate_point",
   "sol_curve_group_op", "sol_curve_multiscalar_mul", "sol_curve_decompress",
   "sol_curve_pairing_map", "sol_alt_bn128_group_op", "sol_alt_bn128_compression",
   "sol_big_mod_exp", "sol_poseidon"]

def tab (xs : List String) : String := "\t".intercalate xs

/-- Write `runs.tsv`, `segs.tsv` and `syscalls.tsv` from what was observed. -/
def dump (out : System.FilePath) : IO Unit := do
  IO.FS.createDirAll out
  let st ← state.get
  let header := tab (["tx", "depth", "prog", "steps", "segs", "status", "path"] ++
    (List.range nCounters).map (fun j => s!"c{j}") ++ ["syscalls"])
  let runRows := st.runs.map fun r => tab
    ([toString r.tx, toString r.depth, hex r.prog.toNat 16, toString r.steps, toString r.segs,
      toString r.status, hex r.path.toNat 16] ++ r.cnt.toList.map toString ++
     [",".intercalate (r.sys.toList.map fun (key, c, u) => s!"{hex key.toNat 8}:{c}:{u}")])
  IO.FS.writeFile (out / "runs.tsv") ("\n".intercalate (header :: runRows.toList) ++ "\n")
  let segRows := st.segs.toArray.map fun ((prog, pc), g) => tab
    [hex prog.toNat 16, toString pc, toString g.count, toString g.len, toString g.loads,
     toString g.stores, toString g.liveIn, toString g.liveOut, toString g.rows, toString g.txs]
  IO.FS.writeFile (out / "segs.tsv")
    ("\n".intercalate (tab ["prog", "pc", "count", "len", "loads", "stores", "live_in", "live_out",
      "rows", "txs"] :: segRows.toList) ++ "\n")
  let pathRows := st.paths.toArray.map fun ((prog, entry, h), (c, n, txs, _)) => tab
    [hex prog.toNat 16, toString entry, hex h.toNat 16, toString c, toString n, toString txs]
  IO.FS.writeFile (out / "paths.tsv")
    ("\n".intercalate (tab ["prog", "entry", "path", "count", "own_len", "txs"] :: pathRows.toList)
      ++ "\n")
  let reuseRows := (st.reuse.toArray.qsort fun a b => a.1 < b.1).map fun (blk, t, sg, pa) =>
    tab [toString blk, toString t, toString sg, toString pa]
  IO.FS.writeFile (out / "reuse.tsv")
    ("\n".intercalate (tab ["block", "instructions", "in_earlier_segments", "in_earlier_function_paths"]
      :: reuseRows.toList) ++ "\n")
  IO.FS.writeFile (out / "syscalls.tsv")
    ("\n".intercalate (syscallNames.map fun n => tab [hex (symbolKey n).toNat 8, n]) ++ "\n")

def run (ctx side wire : ByteArray) (out : System.FilePath) : IO Unit := do
  let some input := Pb.decode ctx | throw (IO.userError "undecodable block context")
  let some msgs := input.subs 1 | throw (IO.userError "bad transactions")
  let txns ← IO.ofExcept (SignedDump.admit wire msgs)
  let parsed : Except String (BlockSetup × MainnetBlock.Side) := do
    let s ← MainnetBlock.parseSide side
    let capture ← BlockCapture.decode input
    let setup ← MainnetBlock.withBls s (capture.withTxns (← capture.replayBank) txns)
    pure (setup, s)
  let (setup, s) ← IO.ofExcept parsed
  let prepared := setup.bank.prepareBlock.map fun b => (b, setup.programs.forFeatures b.features)
  let (prepared, cache) ← IO.ofExcept (prepared.mapError BlockTest.blockError)
  let mut b := prepared
  let mut rows : Array String := #[tab ["tx", "sig", "stage", "ok", "cu", "cu_limit", "accounts",
    "instrs", "programs"]]
  let mut sysvars := Exec.SysvarMemo.empty
  let mut i := 0
  state.modify fun st => { st with on := true }
  for tx in setup.txns, sig in setup.sigs do
    let k := i
    state.modify fun st => { st with tx := k }
    sysvars := sysvars.refresh b
    let bank := Exec.bankWith b sysvars.cache
    let r ← IO.lazyPure fun _ => Exec.executeTxn cache bank tx
    let r ← IO.ofExcept (r.mapError fun g => BlockTest.blockError (.gap g))
    b := ← IO.ofExcept ((b.commit tx r).mapError (BlockTest.blockError ∘ Halt.failed))
    rows := rows.push <| tab
      [toString k, Bench.hexPrefix sig, Bench.stageName r.stage, toString r.error.isNone,
       toString (r.unitLimit - r.computeUnitsLeft), toString r.unitLimit, toString r.keys.size,
       toString tx.instrs.size, ",".intercalate (Bench.programs tx)]
    i := i + 1
  state.modify fun st => { st with on := false }
  let fin := (b.applyFooter s.footer).toOption.bind fun a => a.finalize setup.poh
  let hashOk := match fin with
    | some (_, h) => h == s.bankHash
    | none => false
  IO.FS.createDirAll out
  IO.FS.writeFile (out / "txns.tsv") ("\n".intercalate rows.toList ++ "\n")
  dump out
  let st ← state.get
  IO.println s!"slot {s.slot}: {setup.txns.size} transactions, {st.runs.size} runs, {st.segs.size} segments, bank hash {if hashOk then "matches" else "DIFFERS"}"


/-! ## `svm-test dump-tx`

`svm-test dump-tx <block.blockctx> <tx>[-<last>] <out-dir>` replays the block up
to and including the last transaction, dumping every run of the interpreter each
transaction in the range makes into `<out-dir>/tx<k>/run-<i>.bin` (in the order the
runs were entered), listing them in `tx<k>/runs.tsv` and the transactions in
`txns.tsv`.

A run file is a sequence of little-endian `u64` fields and byte strings (a
`u64` length, then the bytes), in this order:

* `SVMRUN02` (eight bytes); run index, depth, parent run and the index of the
  parent's syscall that invoked it (both `2^64 - 1` for a top-level run),
  transaction index;
* the program: sBPF version, entry pc, text offset, hash of the text words,
  number of text words, 1 when feature `virtual_address_space_adjustments` is on (then
  sBPF v0 has no stack frame gaps), the ELF as the loader takes it (empty when the block's
  program cache holds no program with that text);
* the entry machine: 16 registers, compute units, heap size, stack size, the
  input regions (count; each: address offset, reserved size, writable 0/1,
  host base, bytes);
* the syscalls (count; each: key, pc, r1 to r5, units before and after, r0
  after, status 0 returned / 1 error, callee run or `2^64 - 1`, the changed
  ranges of VM memory (count; each: virtual address, new bytes), the input
  region sizes after (count; each size));
  a changed range of the stack or heap is at the region's start plus the offset in its
  bytes (the stack's frames packed, without the gaps of its address space);
* the exit: status (0 exit, 1 fault, 2 syscall error, 3 out of fuel), steps,
  r0, compute units left, the writable input regions as they ended (count;
  each: region index, bytes).
-/

def none64 : Nat := 2 ^ 64 - 1

def putU64 (b : ByteArray) (x : Nat) : ByteArray := Id.run do
  let mut b := b
  for i in [0:8] do
    b := b.push ((x >>> (8 * i)) % 256).toUInt8
  return b

def putBytes (b d : ByteArray) : ByteArray := (putU64 b d.size).append d

/-- ELF bytes of every program in the block's cache, by the hash of its text. -/
def elfByText (cache : Exec.ProgramCache) : Std.HashMap UInt64 ByteArray := Id.run do
  let mut out : Std.HashMap UInt64 ByteArray := {}
  for (_, entries) in cache.buckets.toList do
    for e in entries do
      match e.image.get with
      | none => pure ()
      | some image =>
        let a := e.source
        let elf :=
          if a.owner == Pubkey.bpfLoaderUpgradeable then a.data.extract programdataMetadataSize a.data.size
          else a.data
        out := out.insert (textHash image.ready.program) elf
  return out

def encodeRun (tx id : Nat) (r : DumpRun) (callees : Std.HashMap (Nat × Nat) Nat)
    (elf : ByteArray) : ByteArray := Id.run do
  let mut b := "SVMRUN02".toUTF8
  b := putU64 b id
  b := putU64 b r.depth
  let (pr, ps) := r.parent.getD (none64, none64)
  b := putU64 (putU64 b pr) ps
  b := putU64 b tx
  for x in [r.version, r.entryPc, r.textOff, r.textHash.toNat, r.textWords, if r.vasAdjust then 1 else 0] do
    b := putU64 b x
  b := putBytes b elf
  b := putU64 b r.regs.size
  for x in r.regs do b := putU64 b x.toNat
  for x in [r.cu, r.heapSize, r.stackSize, r.input.size] do
    b := putU64 b x
  for g in r.input do
    b := putU64 (putU64 (putU64 (putU64 b g.vaddrOffset) g.addressSpaceReserved)
      (if g.writable then 1 else 0)) g.hostBase
    b := putBytes b g.data
  b := putU64 b r.sys.size
  for h : j in [0:r.sys.size] do
    let e := r.sys[j]
    b := putU64 (putU64 b e.key.toNat) e.pc
    for x in e.args do b := putU64 b x.toNat
    for x in [e.cuBefore, e.cuAfter, e.r0.toNat, e.status, (callees.get? (id, j)).getD none64,
        e.changes.size] do
      b := putU64 b x
    for (va, bytes) in e.changes do
      b := putBytes (putU64 b va.toNat) bytes
    b := putU64 b e.regionSizes.size
    for x in e.regionSizes do b := putU64 b x
  for x in [r.status.getD 4, r.steps, r.r0.toNat, r.cuLeft] do
    b := putU64 b x
  let w := (r.final.zipIdx).filter fun (g, _) => g.writable
  b := putU64 b w.size
  for (g, i) in w do
    b := putBytes (putU64 b i) g.data
  return b

def nameOf (key : UInt32) : String :=
  (syscallNames.find? fun n => symbolKey n == key).getD (hex key.toNat 8)

/-- Write the dump of transaction `tx`'s runs to `out`. -/
def writeDump (out : System.FilePath) (tx : Nat) (elfs : Std.HashMap UInt64 ByteArray) : IO Unit := do
  IO.FS.createDirAll out
  let st ← dumpRef.get
  let mut callees : Std.HashMap (Nat × Nat) Nat := {}
  for h : q in [0:st.runs.size] do
    if let some (p, j) := st.runs[q].parent then callees := callees.insert (p, j) q
  let mut rows := #[tab ["run", "depth", "parent", "parent_sys", "steps", "status", "cu", "cu_left",
    "regions", "text_hash", "elf_bytes", "syscalls"]]
  for h : id in [0:st.runs.size] do
    let r := st.runs[id]
    let elf := (elfs.get? r.textHash).getD ByteArray.empty
    IO.FS.writeBinFile (out / s!"run-{id}.bin") (encodeRun tx id r callees elf)
    let (pr, ps) := match r.parent with
      | some (p, j) => (toString p, toString j)
      | none => ("-", "-")
    let sys := r.sys.foldl (init := (#[] : Array (UInt32 × Nat))) fun acc e =>
      match acc.findIdx? (·.1 == e.key) with
      | some i => acc.modify i fun (k, c) => (k, c + 1)
      | none => acc.push (e.key, 1)
    rows := rows.push <| tab
      [toString id, toString r.depth, pr, ps, toString r.steps, toString (r.status.getD 4),
       toString r.cu, toString r.cuLeft, toString r.input.size, hex r.textHash.toNat 16,
       toString elf.size, ",".intercalate (sys.toList.map fun (k, c) => s!"{nameOf k}:{c}")]
  IO.FS.writeFile (out / "runs.tsv") ("\n".intercalate rows.toList ++ "\n")

/-- Replay the block up to transaction `last`, dumping the runs of transactions `first`
to `last` into `<out>/tx<k>/`, and list them in `<out>/txns.tsv`. -/
def dumpTx (ctx side wire : ByteArray) (first last : Nat) (out : System.FilePath) : IO Unit := do
  let some input := Pb.decode ctx | throw (IO.userError "undecodable block context")
  let some msgs := input.subs 1 | throw (IO.userError "bad transactions")
  let txns ← IO.ofExcept (SignedDump.admit wire msgs)
  let parsed : Except String (BlockSetup × MainnetBlock.Side) := do
    let s ← MainnetBlock.parseSide side
    let capture ← BlockCapture.decode input
    let setup ← MainnetBlock.withBls s (capture.withTxns (← capture.replayBank) txns)
    pure (setup, s)
  let (setup, _) ← IO.ofExcept parsed
  if last ≥ setup.txns.size || first > last then
    throw (IO.userError s!"the block has {setup.txns.size} transactions")
  let prepared := setup.bank.prepareBlock.map fun b => (b, setup.programs.forFeatures b.features)
  let (prepared, cache) ← IO.ofExcept (prepared.mapError BlockTest.blockError)
  let mut b := prepared
  let mut sysvars := Exec.SysvarMemo.empty
  let elfs := elfByText cache
  let mut rows := #[tab ["tx", "sig", "ok", "cu", "runs"]]
  let mut i := 0
  for tx in setup.txns, sig in setup.sigs do
    if i > last then break
    let k := i
    let inRange := first ≤ k && k ≤ last
    if inRange then dumpRef.set { on := true }
    sysvars := sysvars.refresh b
    let bank := Exec.bankWith b sysvars.cache
    let r ← IO.lazyPure fun _ => Exec.executeTxn cache bank tx
    dumpRef.modify fun st => { st with on := false }
    let r ← IO.ofExcept (r.mapError fun g => BlockTest.blockError (.gap g))
    b := ← IO.ofExcept ((b.commit tx r).mapError (BlockTest.blockError ∘ Halt.failed))
    if inRange then
      writeDump (out / s!"tx{k}") k elfs
      let st ← dumpRef.get
      rows := rows.push <| tab [toString k, Bench.hexPrefix sig, toString r.error.isNone,
        toString (r.unitLimit - r.computeUnitsLeft), toString st.runs.size]
      dumpRef.set {}
    i := i + 1
  IO.FS.createDirAll out
  IO.FS.writeFile (out / "txns.tsv") ("\n".intercalate rows.toList ++ "\n")
  IO.println s!"transactions {first} to {last}: {rows.size - 1} dumped to {out}"

end Svm.Harness.TraceStatsRun
