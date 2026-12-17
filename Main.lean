import Svm.Harness

open Svm Svm.Harness

/-- `s` without its last `k` characters. -/
def dropEnd (s : String) (k : Nat) : String := String.ofList (s.toList.take (s.length - k))

def readWire (ctx : System.FilePath) : IO ByteArray := do
  let path := ctx.withExtension "wire"
  unless ← path.pathExists do
    throw (IO.userError s!"missing {path}: checked replay needs signed wire transactions; use mainnet --execution-only for older dumps")
  IO.FS.readBinFile path

def usage : String :=
  "usage: svm-test instr <firedancer>/src/flamenco/vm/instr_test\n" ++
  "       svm-test vmdiff <cases> <expected>\n" ++
  "       svm-test serialize <test-vectors>/vm_serialization/fixtures\n" ++
  "       svm-test syscall <test-vectors>/syscall/fixtures\n" ++
  "       svm-test elf <test-vectors>/elf_loader/fixtures\n" ++
  "       svm-test instrfx <test-vectors>/instr/fixtures/<dir>\n" ++
  "       svm-test txn <test-vectors>/txn/fixtures\n" ++
   "       svm-test block <test-vectors>/block/fixtures\n" ++
   "       svm-test wire <packet>\n" ++
   "       svm-test recover-wire <blockctx> <new-wire-file>\n" ++
   "       svm-test mainnet [--execution-only | --dup] <dump-dir | block.blockctx>\n" ++
   "       svm-test mainnet-chain <dump-dir>"

def runVmDiff (cases expected : System.FilePath) : IO UInt32 := do
  let (n, errs) ← VmDiff.runFiles cases expected
  for e in errs.toList.take 10 do IO.eprintln e
  IO.println s!"vmdiff: {n} cases, {errs.size} mismatches"
  return if errs.isEmpty && n > 0 then 0 else 1

def runInstr (dir : System.FilePath) : IO UInt32 := do
  let mut total := 0
  let mut failed := 0
  for (v, sub, files) in InstrTest.suites do
    for f in files do
      let path := dir / sub / s!"{f}.instr"
      let (n, errs) ← InstrTest.runFile v path
      total := total + n
      failed := failed + errs.size
      for e in errs.toList.take 20 do IO.eprintln e
      if errs.size > 20 then IO.eprintln s!"... {errs.size - 20} more in {path}"
      IO.println s!"{sub}/{f}.instr: {n} fixtures, {errs.size} mismatches"
  IO.println s!"total: {total} fixtures, {failed} mismatches"
  return if failed == 0 && total > 0 then 0 else 1

/-- Replay dumped mainnet blocks, each on its own: every `block-<slot>.blockctx`
in a directory (with its `.footer` and `.wire`), or one such file.
`--execution-only` executes the dumped transactions without signed packets,
for older dumps without `.wire` files. `--dup` also probes a copy of each
transaction after it commits, on blocks that replay correctly; a copy must be
rejected. `--dup` needs the signed packets, so the two flags exclude each
other. -/
def runMainnet (args : List String) : IO UInt32 := do
  let (flags, pos) := args.partition (·.startsWith "--")
  let [path] := pos | IO.eprintln usage; return 2
  unless flags.all (["--execution-only", "--dup"].contains ·) do
    IO.eprintln usage
    return 2
  let execOnly := flags.contains "--execution-only"
  let dup := flags.contains "--dup"
  if execOnly && dup then
    IO.eprintln "--dup needs signed packets and cannot be combined with --execution-only"
    return 2
  let p : System.FilePath := path
  let mut files := #[p]
  if ← p.isDir then
    files := ((← p.readDir).filter (·.fileName.endsWith ".blockctx")).map (·.path)
    files := files.qsort (·.toString < ·.toString)
  else if !path.endsWith ".blockctx" then
    IO.eprintln usage
    return 2
  let shown := ((← IO.getEnv "SVM_SHOW").bind String.toNat?).getD 12
  let par := ((← IO.getEnv "SVM_PAR").bind String.toNat?).getD 8
  let mut failed := 0
  let mut skipped := 0
  let mut executed := 0
  let mut rest := files.toList
  while !rest.isEmpty do
    let batch := rest.take par
    rest := rest.drop par
    let mut tasks := #[]
    for f in batch do
      let ctx ← IO.FS.readBinFile f
      let side ← IO.FS.readBinFile (f.withExtension "footer")
      let postPath := f.withExtension "post"
      let post ← if ← postPath.pathExists then some <$> IO.FS.readBinFile postPath else pure none
      let wire ← if execOnly then pure none else some <$> readWire f
      let replay (_ : Unit) : Except String (Array String × List (String × Nat) × Nat) := do
        match wire with
        | none => return (← MainnetBlock.checkExecutionOnly ctx side post, [], 0)
        | some w =>
          let errs ← MainnetBlock.check ctx side w post
          if !dup || !errs.isEmpty then return (errs, [], 0)
          let (counts, bad) ← MainnetBlock.dupCheck ctx side w
          return (bad, counts, bad.size)
      tasks := tasks.push (f.fileName.getD f.toString, Task.spawn replay)
    for (n, t) in tasks do
      match t.get with
      | .error e =>
        if e.startsWith "unmodelled:" || e.startsWith "baseline:" then
          skipped := skipped + 1; IO.eprintln s!"skip {n}: {e}"
        else
          failed := failed + 1; IO.eprintln s!"FAIL {n}: {e}"
      | .ok (errs, counts, copies) =>
        executed := executed + copies
        if errs.isEmpty then IO.println s!"ok {n}"
        else
          failed := failed + 1
          IO.eprintln s!"FAIL {n}:"
          for e in errs.toList.take shown do IO.eprintln s!"  {e}"
        for (w, k) in counts do IO.println s!"  {k} copies {w}"
    (← IO.getStdout).flush
  let label := " ".intercalate ("mainnet" :: flags)
  let copies := if dup then s!", {executed} copies executed" else ""
  IO.println s!"{label}: {files.size} blocks, {failed} mismatches, {skipped} skipped{copies}"
  return if failed == 0 && skipped == 0 && files.size > 0 then 0 else 1

def command (args : List String) : IO UInt32 := do
  match args with
  | ["instr", dir] => runInstr dir
  | ["vmdiff", cases, expected] => runVmDiff cases expected
  | ["syscall", dir] => do
    let t ← runDir "syscall" dir SyscallTest.check (showMax := 25)
    return if t.failed == 0 && t.total > 0 then 0 else 1
  | ["elf", dir] => do
    let t ← runDir "elf_loader" dir ElfTest.check (showMax := 25)
    return if t.failed == 0 && t.total > 0 then 0 else 1
  | ["instrfx", dir] => do
    let shown := ((← IO.getEnv "SVM_SHOW").bind String.toNat?).getD 30
    let t ← runDir "instr" dir InstrExec.check (showMax := shown)
    return if t.failed == 0 && t.total > 0 then 0 else 1
  | ["txn", dir] => do
    let shown := ((← IO.getEnv "SVM_SHOW").bind String.toNat?).getD 30
    let t ← runDir "txn" dir TxnTest.check (showMax := shown)
    return if t.failed == 0 && t.total > 0 then 0 else 1
  | ["block", dir] => do
    let shown := ((← IO.getEnv "SVM_SHOW").bind String.toNat?).getD 30
    let t ← runDir "block" dir BlockTest.check (showMax := shown)
    return if t.failed == 0 && t.total > 0 then 0 else 1
  | ["block-outcomes", path] => do
    -- What each transaction of a block fixture did in the model.
    match BlockTest.run (← IO.FS.readBinFile path) with
    | .error e => IO.eprintln s!"error: {e}"; return 1
    | .ok r =>
      for (o, i) in r.o.results.zipIdx do
        IO.println s!"txn {i}: {reprStr o.stage} {reprStr o.error}"
      IO.println "valid true"
      return 0
  | ["wire", path] => do
    let v ← IO.ofExcept (Wire.verify (← IO.FS.readBinFile path))
    IO.println (BlockTest.hex v.txn.messageHash)
    return 0
  | ["recover-wire", ctx, dst] => do
    if ← System.FilePath.pathExists dst then throw (IO.userError s!"{dst} already exists")
    let bytes ← IO.ofExcept (SignedDump.recover (← IO.FS.readBinFile ctx))
    IO.FS.writeBinFile dst bytes
    IO.println s!"recovered signature-checked packets to {dst}"
    return 0
  | ["trace-stats", ctxPath, out] => do
    let ctx : System.FilePath := ctxPath
    TraceStatsRun.run (← IO.FS.readBinFile ctx) (← IO.FS.readBinFile (ctx.withExtension "footer")) (← readWire ctx) out
    return 0
  | ["dump-tx", ctxPath, tx, out] => do
    let ctx : System.FilePath := ctxPath
    let range : Option (Nat × Nat) := match tx.splitOn "-" with
      | [a] => a.toNat?.map fun k => (k, k)
      | [a, b] => do pure ((← a.toNat?), (← b.toNat?))
      | _ => none
    let some (first, last) := range | throw (IO.userError s!"not a transaction index or range: {tx}")
    TraceStatsRun.dumpTx (← IO.FS.readBinFile ctx) (← IO.FS.readBinFile (ctx.withExtension "footer")) (← readWire ctx) first last out
    return 0
  | "mainnet" :: rest => runMainnet rest
  | ["mainnet-chain", dir] => do
    -- Consecutive dumped blocks, each on the model's own state after the
    -- previous one.
    let names := (← System.FilePath.readDir dir).map (·.fileName) |>.filter (·.endsWith ".blockctx")
    let names := names.qsort (· < ·)
    let mut chain : Option MainnetBlock.Chain := none
    let mut history : Option Exec.ProgramHistory := none
    let mut failed := 0
    let mut done := 0
    for n in names do
      let ctx ← IO.FS.readBinFile (dir ++ "/" ++ n)
      let side ← IO.FS.readBinFile (dir ++ "/" ++ (dropEnd n ".blockctx".length) ++ ".footer")
      -- Trace statistics number a chain's runs by block: block index times 1,000,000.
      Svm.TraceStats.state.modify fun st => { st with tx := (done + 1) * 1000000 }
      match MainnetBlock.chainStepCarrying history chain ctx side (← readWire (dir ++ "/" ++ n)) with
      | .error e => IO.eprintln s!"stop at {n}: {e}"; break
      | .ok (st, next) =>
        done := done + 1
        chain := some st.chain
        history := some next
        if st.errs.isEmpty then IO.println s!"ok {n} (overlap {st.overlap} accounts, known {st.chain.known.size})"
        else
          failed := failed + 1
          IO.eprintln s!"FAIL {n} ({st.diverged} of {st.overlap} overlapping accounts differ):"
          for e in st.errs.toList.take 12 do IO.eprintln s!"  {e}"
      (← IO.getStdout).flush
    IO.println s!"mainnet-chain: {done} of {names.size} blocks, {failed} mismatches"
    return if failed == 0 && done == names.size && done > 0 then 0 else 1
  | ["mainnet-trace", ctxPath, sidePath, txDir] => do
    -- Find where a dumped block and the model part ways: `txDir` holds the
    -- transaction fixtures Firedancer dumped for the same slot.
    let mut pre : Std.HashMap ByteArray (Array AcctState) := {}
    for e in ← System.FilePath.readDir txDir do
      match MainnetBlock.fixturePre (← IO.FS.readBinFile e.path) with
      | .ok (sig, accts) => pre := pre.insert sig accts
      | .error err => IO.eprintln s!"{e.fileName}: {err}"
    IO.println s!"{pre.size} transaction fixtures"
    match MainnetBlock.traceBlock (← IO.FS.readBinFile ctxPath) (← IO.FS.readBinFile sidePath) (← readWire ctxPath) pre with
    | .error e => IO.eprintln s!"error: {e}"; return 1
    | .ok lines =>
      -- Differences first; the fixtures may cover only some transactions.
      for l in (lines.toList.filter (!·.endsWith "no fixture")).take 60 do IO.println l
      if (← IO.getEnv "SVM_TRACE_ALL").isSome then for l in lines do IO.println l
      IO.println s!"{lines.size} lines"
      return 0
  | ["bench", ctxPath, sidePath] => do
    -- Time one dumped mainnet block; JSON on standard output
    -- (`tools/bench/bench.py`).
    IO.println (← Bench.run (← IO.FS.readBinFile ctxPath) (← IO.FS.readBinFile sidePath) (← readWire ctxPath))
    return 0
  | ["blockdump", src, dst] => do
    -- Post-states of the block fixtures in `src`, for `gen_chain.py`.
    IO.FS.createDirAll dst
    let mut n := 0
    let files ← fixFiles src
    for f in files, r in ← parMapFiles files BlockTest.dump do
      if let .ok d := r then
        IO.FS.writeBinFile (System.FilePath.mk dst / (f.fileName.getD "x" ++ ".post")) d
        n := n + 1
    IO.println s!"{n} post-states"
    return 0
  | ["bankchange", src, dst] => do
    -- The account changes of the block fixtures in `src` (`BlockTest.bankChange`).
    IO.FS.createDirAll dst
    let mut n := 0
    let files ← fixFiles src
    for f in files, r in ← parMapFiles files BlockTest.bankChange do
      if let .ok d := r then
        IO.FS.writeBinFile (System.FilePath.mk dst / (f.fileName.getD "x" ++ ".bank")) d
        n := n + 1
    IO.println s!"{n} banks"
    return 0
  | ["chain", blocks, chains] => do
    -- Replay a runtime fixture and the child fixture from `gen_chain.py`.
    let mut total := 0
    let mut failed := 0
    let mut skipped := 0
    for f in ← fixFiles chains do
      let name := dropEnd (f.fileName.getD "") ".chain.fix".length
      let first := System.FilePath.mk blocks / name
      if !(← first.pathExists) then continue
      total := total + 1
      match BlockTest.checkChain (← IO.FS.readBinFile first) (← IO.FS.readBinFile f) with
      | .error e => skipped := skipped + 1; if skipped ≤ 5 then IO.eprintln s!"skip {f}: {e}"
      | .ok errs =>
        if !errs.isEmpty then
          failed := failed + 1
          if failed ≤ 5 then IO.eprintln s!"FAIL {f}: {errs}"
    IO.println s!"chain: {total} pairs, {failed} mismatches, {skipped} skipped"
    return if failed == 0 && total > 0 then 0 else 1
  | ["serialize", dir] => do
    let t ← runDir "vm_serialization" dir SerializeTest.check
    return if t.failed == 0 && t.total > 0 then 0 else 1
  | _ => IO.eprintln usage; return 2

/-- With `SVM_TRACE_STATS=<dir>` every command also writes the trace
statistics of the runs it made (`Svm.TraceStats`); run it with
`LEAN_NUM_THREADS=1` so that runs do not interleave. -/
def main (args : List String) : IO UInt32 := do
  match ← IO.getEnv "SVM_TRACE_STATS" with
  | none => command args
  | some out =>
    Svm.TraceStats.state.modify fun st => { st with on := true, auto := true }
    let rc ← command args
    TraceStatsRun.dump out
    return rc
