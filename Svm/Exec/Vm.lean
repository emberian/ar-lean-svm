import Svm.Spec.Sbpf.Vm
import Svm.Exec.Memory
import Svm.Exec.TraceStats

/-! The executable step returns the original machine on a fault so the
nonfaulting path can hand its only reference to the next register or memory
write. `runPreparedFuel` shares one decoded instruction table across steps.
`stepPrepared_eq` and `runPreparedFuel_eq` include the meter, fault state
and syscall environment, not just the successful result. -/

namespace Svm

/-- `ExecResult` with the machine to report on a fault. -/
inductive ExecResultF where
  | next (m : Machine)
  | syscall (key : U32) (m : Machine)
  | exit (m : Machine)
  | fault (f : Fault) (m : Machine)

/-- An `ExecResult` with `m` as the machine of a fault. -/
def ExecResult.keep (m : Machine) : ExecResult → ExecResultF
  | .next m' => .next m'
  | .syscall key m' => .syscall key m'
  | .exit m' => .exit m'
  | .fault f => .fault f m

/-- `ExecResultF.withCu` is `ExecResult.withCu` (`withCu_keep`). -/
def ExecResultF.withCu : ExecResultF → Nat → StepResult
  | .next m, cu => .next { m with cu }
  | .syscall key m, cu => .syscall key { m with cu }
  | .exit m, cu => .exit { m with cu }
  | .fault f m, cu => .fault f { m with cu }

theorem withCu_keep (r : ExecResult) (m : Machine) (cu : Nat) :
    (r.keep m).withCu cu = r.withCu m cu := by
  cases r <;> rfl

/-- `exec`, with a fault reporting the input machine (`execFast_eq`).
Every fault arm returns `m` before anything is written to it, so `m` is
used once on every path. -/
def execFast (p : Program) (m : Machine) : Instr → ExecResultF
  | .alu w op d src =>
    match aluEval p.version w op src.isImm (m.getReg d) (src.sx m) with
    | .ok x => .next ((m.setReg d x).advance)
    | .error f => .fault f m
  | .neg w d => .next ((m.setReg d (negEval w (m.getReg d))).advance)
  | .pqr w op d src =>
    match pqrEval w op (m.getReg d) (src.sx m) (src.zx m) with
    | .ok x => .next ((m.setReg d x).advance)
    | .error f => .fault f m
  | .hor64 d imm => .next ((m.setReg d (m.getReg d ||| (zx32 imm <<< 32))).advance)
  | .lddw d lo =>
    match p.text[m.pc + 1]? with
    | none => .fault .executionOverrun m
    | some w2 =>
      .next ((m.setReg d (zx32 lo ||| (zx32 (RawInstr.ofWord w2).imm <<< 32))).advance 2)
  | .endian big d bits =>
    match endianEval big bits (m.getReg d) with
    | .ok x => .next ((m.setReg d x).advance)
    | .error f => .fault f m
  | .load sz d src off =>
    let vaddr := m.getReg src + sx16 off
    match m.mem.translate p.memCfg vaddr sz.bytes false with
    | none => .fault (.accessViolation vaddr sz.bytes false) m
    | some l => .next ((m.setReg d (m.mem.load l sz.bytes)).advance)
  | .store sz d off src =>
    let vaddr := m.getReg d + sx16 off
    let mem := m.mem.growForWrite p.memCfg vaddr sz.bytes
    match mem.translate p.memCfg vaddr sz.bytes true with
    | none => .fault (.accessViolation vaddr sz.bytes true) m
    | some l => .next ((m.setMem (mem.store l sz.bytes (src.sx m))).advance)
  | .ja off => .next (m.setPc (jumpTarget m.pc off))
  | .jmp w c d src off =>
    let taken :=
      match w with
      | .w64 => c.eval (m.getReg d) (src.sx m)
      | .w32 => c.eval32 (lo32 (m.getReg d)) (lo32 (src.sx m))
    .next (if taken then m.setPc (jumpTarget m.pc off) else m.advance)
  | .call src imm =>
    if p.version.staticSyscalls then
      if src.val = 0 then
        if p.isSyscall imm then .syscall imm m.advance else .fault .unsupportedInstruction m
      else if src.val = 1 then
        let target : Int := (m.pc : Int) + imm.toInt32.toInt + 1
        if target < 0 ∨ target ≥ (p.text.size : Int) then .fault .unsupportedInstruction m
        else
          match pushFrame p m with
          | .ok m' => .next (m'.setPc target.toNat)
          | .error f => .fault f m
      else .fault .unsupportedInstruction m
    else if p.isSyscall imm then .syscall imm m.advance
    else if imm = entrypointKey then
      match pushFrame p m with
      | .ok m' => .next (m'.setPc p.entryPc)
      | .error f => .fault f m
    else
      let target := (pchashInverse imm).toNat
      if target ≥ p.text.size ∨ !p.isCalldest target then .fault .unsupportedInstruction m
      else
        match pushFrame p m with
        | .ok m' => .next (m'.setPc target)
        | .error f => .fault f m
  | .callx d src imm =>
    match pushFrame p m with
    | .error f => .fault f m
    | .ok m' =>
      let vaddr :=
        if p.version.callxUsesSrcReg then m.getReg src
        else if p.version.callxUsesDstReg then m'.getReg d
        else m'.getReg ⟨imm.toNat % 16, Nat.mod_lt _ (by decide)⟩
      let region := (vaddr >>> 32).toNat
      let target := ((vaddr &&& 0xffffffff) - UInt64.ofNat p.textOff).toNat / 8
      if region ≠ 1 ∨ target ≥ p.text.size then .fault .callOutsideTextSegment m
      else .next (m'.setPc target)
  | .exit =>
    match m.frames with
    | [] => .exit m
    | f :: rest =>
      let m := (((((m.setReg 6 f.r6).setReg 7 f.r7).setReg 8 f.r8).setReg 9 f.r9).setReg 10 f.r10)
      .next ((m.setFrames rest).setPc (f.pc + 1))

theorem execFast_eq (p : Program) (m : Machine) (i : Instr) :
    execFast p m i = (exec p m i).keep m := by
  cases i <;> simp only [execFast, exec]
  all_goals repeat' first | rfl | (split <;> try simp_all only)

@[specialize] def stepPrepared (p : Program) (fetch : Nat → Option (Option Instr)) (s : VmState) : StepResult :=
  match s.cu with
  | 0 => .fault .exceededMaxInstructions s
  | cu + 1 =>
    match fetch s.pc with
    | none => .fault .executionOverrun { s with cu }
    | some di =>
      match di with
      | none => .fault .unsupportedInstruction { s with cu }
      | some (.store sz d off src) =>
        let vaddr := s.getReg d + sx16 off
        let v := src.sx s.toMachine
        let mem := s.mem.growForWrite p.memCfg vaddr sz.bytes
        match mem.translate p.memCfg vaddr sz.bytes true with
        | none => .fault (.accessViolation vaddr sz.bytes true) { s with cu }
        | some l =>
          let pc := s.pc + 1
          -- Give up the state's reference to the memory before writing.
          let s : VmState := { s with mem := Memory.empty, cu }
          .next { s with mem := mem.store l sz.bytes v, pc }
      | some i => (execFast p s.toMachine i).withCu cu

def fetchWord (p : Program) (pc : Nat) : Option (Option Instr) :=
  p.text[pc]?.map fun w => decode p.version (RawInstr.ofWord w)

theorem stepPrepared_eq (p : Program) (fetch : Nat → Option (Option Instr))
    (correct : ∀ pc, fetch pc = fetchWord p pc) (s : VmState) : step p s = stepPrepared p fetch s := by
  unfold step stepPrepared
  cases s.cu with
  | zero => rfl
  | succ cu =>
    simp only [correct, fetchWord]
    cases p.text[s.pc]? with
    | none => rfl
    | some w =>
      simp only [Option.map_some]
      cases decode p.version (RawInstr.ofWord w) with
      | none => rfl
      | some i =>
        cases i <;> first | (simp only [execFast_eq, withCu_keep]; done) | skip
        simp only [exec]
        split <;> simp_all [ExecResult.withCu, Machine.setMem, Machine.advance, Machine.setPc]

def stepFast (p : Program) := stepPrepared p (fetchWord p)

@[csimp] theorem step_eq_stepFast : @step = @stepFast := by
  funext p s
  exact stepPrepared_eq p _ (fun _ => rfl) s

/-- The thunk and its invariant belong to the executable image, not to `Program`. -/
structure Decoded (p : Program) where
  words : Thunk (Array (Option Instr))
  correct : words.get = p.text.map (fun w => decode p.version (RawInstr.ofWord w))

def Decoded.prepare (p : Program) : Decoded p :=
  ⟨Thunk.mk fun _ => p.text.map fun w => decode p.version (RawInstr.ofWord w), rfl⟩

/-- `runFuel` as compiled (`runFuel_eq_runFuelFast`).  `runFuel` reads
`s'.cu` after the syscall handler returns, so the state before the syscall
stays alive during the handler and every buffer the handler writes is
copied; here the units are read first and the state is handed over (the
handler's writes then go in place, see `Sys.writeBytesFast`). -/
def runPreparedFuelCore {σ : Type} (p : Program) (d : Decoded p) (h : SyscallHandler σ) : Nat → VmState → σ → Outcome σ
  | 0, s, env => .fault .exceededMaxInstructions { s with cu := 0 } env
  | fuel + 1, s, env =>
    match stepPrepared p (fun pc => d.words.get[pc]?) s with
    | .next s' => runPreparedFuelCore p d h fuel s' env
    | .exit s' => .exit s' env
    | .fault f s' => .fault f s' env
    | .syscall key s' =>
      let cu := s'.cu
      let ⟨status, s'', env'⟩ := h key s' env
      let vm := { s'' with cu := min s''.cu cu }
      match status with
      | .ok () => runPreparedFuelCore p d h fuel vm env'
      | .error e => ⟨.error e, vm, env'⟩

theorem runPreparedFuelCore_eq {σ} (p : Program) (d : Decoded p) (h : SyscallHandler σ) (fuel : Nat) :
    runFuel p h fuel = runPreparedFuelCore p d h fuel := by
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    funext s env
    rw [runFuel, runPreparedFuelCore, stepPrepared_eq p (fun pc => d.words.get[pc]?)
      (fun pc => by simp [d.correct, fetchWord]) s]
    simp only [ih]
    cases stepPrepared p (fun pc => d.words.get[pc]?) s <;> first | rfl | (split <;> simp_all)

/-- The loop of `runPreparedFuelCore` that keeps a dump of run `id` in
`Svm.TraceStats.dumpRef`: each syscall with the memory its handler changed, and
the exit. It returns what the plain loop returns. -/
unsafe def runPreparedFuelDumped {σ : Type} (p : Program) (d : Decoded p) (h : SyscallHandler σ)
    (id : Nat) (fuel : Nat) (s : VmState) (env : σ) : Outcome σ :=
  let rec go (fuel steps : Nat) (s : VmState) (env : σ) : Outcome σ :=
    match fuel with
    | 0 =>
      let s := { s with cu := 0 }
      TraceStats.dumpLeave id 3 steps s (.fault .exceededMaxInstructions s env)
    | fuel + 1 =>
      match stepPrepared p (fun pc => d.words.get[pc]?) s with
      | .next s' => go fuel (steps + 1) s' env
      | .exit s' => TraceStats.dumpLeave id 0 (steps + 1) s' (.exit s' env)
      | .fault f s' => TraceStats.dumpLeave id 1 (steps + 1) s' (.fault f s' env)
      | .syscall key s' =>
        let cu := s'.cu
        let ⟨status, s'', env'⟩ := h key s' env
        let vm := { s'' with cu := min s''.cu cu }
        match status with
        | .ok () =>
          let vm := TraceStats.dumpSyscall id key s' vm 0
          go fuel (steps + 1) vm env'
        | .error e =>
          let vm := TraceStats.dumpSyscall id key s' vm 1
          TraceStats.dumpLeave id 2 (steps + 1) vm ⟨.error e, vm, env'⟩
  go fuel 0 s env

/-- The loop of `runPreparedFuelCore` that also keeps the statistics of
`Svm.TraceStats` for the run. It returns what the plain loop returns. -/
unsafe def runPreparedFuelObserved {σ : Type} (p : Program) (d : Decoded p) (h : SyscallHandler σ)
    (fuel : Nat) (s : VmState) (env : σ) : Outcome σ :=
  match TraceStats.dumpEnter p s with
  | some id => runPreparedFuelDumped p d h id fuel s env
  | none =>
  match TraceStats.enter s with
  | none => runPreparedFuelCore p d h fuel s env
  | some depth =>
    let prog := TraceStats.programPrefix p s.mem
    let rec go (fuel : Nat) (s : VmState) (env : σ) (o : TraceStats.Obs) (fp : TraceStats.FP) :
        Outcome σ :=
      match fuel with
      | 0 => TraceStats.leave prog depth 3 o fp (.fault .exceededMaxInstructions { s with cu := 0 } env)
      | fuel + 1 =>
        let (o, fp) :=
          if s.cu == 0 then (o, fp)
          else
            match d.words.get[s.pc]? with
            | some (some i) =>
              let start := if o.cur.len == 0 then s.pc else o.cur.start
              let len := o.cur.len + 1
              (TraceStats.observe p s i o,
                if TraceStats.isTransfer i then fp.step p i start len else fp)
            | _ => (o, fp)
        match stepPrepared p (fun pc => d.words.get[pc]?) s with
        | .next s' => go fuel s' env o fp
        | .exit s' => TraceStats.leave prog depth 0 o fp (.exit s' env)
        | .fault f s' => TraceStats.leave prog depth 1 o fp (.fault f s' env)
        | .syscall key s' =>
          let cu := s'.cu
          let ⟨status, s'', env'⟩ := h key s' env
          let vm := { s'' with cu := min s''.cu cu }
          let o := o.syscall key (cu - vm.cu)
          match status with
          | .ok () => go fuel vm env' o fp
          | .error e => TraceStats.leave prog depth 2 o fp ⟨.error e, vm, env'⟩
    go fuel s env (TraceStats.Obs.start p.memCfg s) {}

/-- The loop the executable runs: `runPreparedFuelCore`, observed while
`Svm.TraceStats.state` is on. -/
@[implemented_by runPreparedFuelObserved]
def runPreparedFuel {σ : Type} (p : Program) (d : Decoded p) (h : SyscallHandler σ) (fuel : Nat)
    (s : VmState) (env : σ) : Outcome σ :=
  runPreparedFuelCore p d h fuel s env

theorem runPreparedFuel_eq {σ} (p : Program) (d : Decoded p) (h : SyscallHandler σ) (fuel : Nat) :
    runFuel p h fuel = runPreparedFuel p d h fuel :=
  runPreparedFuelCore_eq p d h fuel

def runFuelFast {σ} (p : Program) (h : SyscallHandler σ) := runPreparedFuel p (.prepare p) h

@[csimp] theorem runFuel_eq_runFuelFast : @runFuel = @runFuelFast := by
  funext σ p h fuel
  exact runPreparedFuel_eq p _ h fuel

def runFast {σ} (p : Program) (h : SyscallHandler σ) (s : VmState) (env : σ) : Outcome σ :=
  runFuelFast p h (s.cu + 1) s env

@[csimp] theorem run_eq_runFast : @run = @runFast := by
  funext σ p h s env
  simp only [run, runFast, ← runFuel_eq_runFuelFast]

end Svm
