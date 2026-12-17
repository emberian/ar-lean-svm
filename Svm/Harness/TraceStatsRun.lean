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

end Svm.Harness.TraceStatsRun
