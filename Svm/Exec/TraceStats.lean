import Svm.Spec.Sbpf.Vm
import Std.Data.HashMap

/-!
# Trace statistics

What a run of the interpreter looks like to a prover that would prove it
instruction by instruction, straight-line segment by segment, or along its
whole trace: how many instructions of each class run, which of them act on
values that depend on the serialized input (the rest are the same in every
run that takes the same path), how loads and stores address memory, which
straight-line segments run and how often, and what each syscall costs in
compute units.

`Svm.Exec.Vm` runs `Observed.run` in place of the plain loop while `state.on`
is set (`svm-test trace-stats`). Nothing here is part of the model: the
observed loop returns exactly what the plain loop returns.

A *segment* is the instructions from an entry pc (the start of a run, or the
instruction after a jump, call, syscall or exit) up to and including the next
such instruction.

The input dependence is a forward shadow: at the start of a run every byte of
the input region depends on the input and nothing else does; an instruction's
result depends on the input when an operand does.
-/

namespace Svm.TraceStats

/-- Counter slots. Classes take two slots: every execution, and executions
with an operand that depends on the input. -/
def nCounters : Nat := 80

def cAddSub := 0
def cAndOr := 1
def cXor := 2
def cMov := 3
def cShiftImm := 4
def cShiftReg := 5
def cMul := 6
def cDiv := 7
def cNeg := 8
def cConst := 9
def cEndian := 10
def cLoad := 11
def cStore := 12
def cJa := 13
def cJcc := 14
def cCall := 15
def cCallx := 16
def cExit := 17
def cSyscall := 18

def kLoadFrame := 40
def kLoadAddrDep := 41
def kLoadStack := 42
def kLoadHeap := 43
def kLoadInput := 44
def kLoadRodata := 45
def kStoreFrame := 47
def kStoreAddrDep := 48
def kStoreStack := 49
def kStoreHeap := 50
def kStoreInput := 51
def kTaken := 53
def kAlu32 := 54
def kSegs := 55
def kLiveIn := 56
def kLiveOut := 57
def kLoadBytes := 58
def kStoreBytes := 59
def kCopyBytes := 60
def kCopyDepBytes := 61
def kJccEq := 62
def kShape := 63
def kRegions := 64
def kInputBytes := 65

def classNames : Array String :=
  #["addsub", "andor", "xor", "mov", "shift_imm", "shift_reg", "mul", "div", "neg", "const",
    "endian", "load", "store", "ja", "jcc", "call", "callx", "exit", "syscall"]

/-- One segment of one program, over every run observed. -/
structure Seg where
  count : Nat := 0
  len : Nat := 0
  loads : Nat := 0
  stores : Nat := 0
  /-- Registers read before the segment writes them. -/
  liveIn : Nat := 0
  /-- Registers the segment writes. -/
  liveOut : Nat := 0
  /-- Instructions that need a relation of their own: additions,
  subtractions, AND, OR, comparisons, shifts by a register, products,
  quotients. -/
  rows : Nat := 0
  /-- Transactions in which the segment ran. -/
  txs : Nat := 0
  lastTx : Nat := 0
  /-- Block (the run's transaction number divided by 1,000,000) in which the
  segment first ran. -/
  first : Nat := 0

/-- One run of the interpreter: a program invoked by a transaction or by
another program. -/
structure Run where
  tx : Nat
  depth : Nat
  /-- First eight bytes of the program id. -/
  prog : UInt64
  steps : Nat
  cnt : Array Nat
  /-- Per syscall key: calls, compute units charged while the handler ran
  (for an invocation, the callee's units included). -/
  sys : Array (UInt32 × Nat × Nat)
  segs : Nat
  /-- 0 exit, 1 fault, 2 error or gap, 3 out of fuel. -/
  status : Nat
  /-- Hash of the sequence of segments the run executed. -/
  path : UInt64

structure State where
  on : Bool := false
  /-- Number the runs at depth 0 as transactions (fixture harnesses, which do
  not say where a transaction starts). -/
  auto : Bool := false
  tx : Nat := 0
  depth : Nat := 0
  runs : Array Run := #[]
  segs : Std.HashMap (UInt64 × Nat) Seg := {}
  /-- Per program, entry pc and path hash of a function activation: how often
  that path ran, its own instructions (callees excluded), transactions. -/
  paths : Std.HashMap (UInt64 × Nat × UInt64) (Nat × Nat × Nat × Nat) := {}
  /-- Block in which each function path first ran. -/
  pathFirst : Std.HashMap (UInt64 × Nat × UInt64) Nat := {}
  /-- Per block: instructions executed, those in segments that ran in an
  earlier block, those in function paths that ran in an earlier block. -/
  reuse : Std.HashMap Nat (Nat × Nat × Nat) := {}

instance : Inhabited State := ⟨{}⟩

initialize state : IO.Ref State ← IO.mkRef {}

/-- The segment being executed. -/
structure Cur where
  start : Nat := 0
  len : Nat := 0
  loads : Nat := 0
  stores : Nat := 0
  rows : Nat := 0
  read : UInt32 := 0
  writ : UInt32 := 0

@[inline] def bit (r : Reg) : UInt32 := (1 : UInt32) <<< r.val.toUInt32

@[inline] def dep (regs : UInt32) (r : Reg) : Bool := regs &&& bit r != 0

@[inline] def setDep (regs : UInt32) (r : Reg) (b : Bool) : UInt32 :=
  if b then regs ||| bit r else regs &&& ~~~(bit r)

@[inline] def Cur.reads (c : Cur) (r : Reg) : Cur :=
  if c.writ &&& bit r != 0 then c else { c with read := c.read ||| bit r }

@[inline] def Cur.writes (c : Cur) (r : Reg) : Cur := { c with writ := c.writ ||| bit r }

def popCount (x : UInt32) : Nat := Id.run do
  let mut n := 0
  for i in [0:16] do
    if (x >>> i.toUInt32) &&& 1 != 0 then n := n + 1
  return n

@[inline] def bump (cnt : Array Nat) (i : Nat) (n : Nat := 1) : Array Nat := cnt.modify i (· + n)

/-- Count an execution of class `c`; `d` says an operand depends on the input. -/
@[inline] def cls (cnt : Array Nat) (c : Nat) (d : Bool) : Array Nat :=
  let cnt := bump cnt (2 * c)
  if d then bump cnt (2 * c + 1) else cnt

def anyFlag (a : ByteArray) (off : Nat) : Nat → Bool
  | 0 => false
  | n + 1 => (if h : off < a.size then a[off] != 0 else false) || anyFlag a (off + 1) n

def allFlag (a : ByteArray) (off : Nat) : Nat → Bool
  | 0 => true
  | n + 1 => (if h : off < a.size then a[off] != 0 else false) && allFlag a (off + 1) n

def fill (a : ByteArray) (off : Nat) (v : UInt8) : Nat → ByteArray
  | 0 => a
  | n + 1 => fill (if off < a.size then a.set! off v else a) (off + 1) v n

/-- The shadow of memory. Stack and heap flags mark bytes that depend on the
input; input flags mark bytes that no longer do (they were overwritten by a
value that does not). -/
structure Shadow where
  stack : ByteArray
  heap : ByteArray
  input : Array ByteArray

def Shadow.depAt (sh : Shadow) (l : Loc) (n : Nat) : Bool :=
  match l.region with
  | .stack => anyFlag sh.stack l.off n
  | .heap => anyFlag sh.heap l.off n
  | .input i =>
    match sh.input[i]? with
    | some a => !allFlag a l.off n
    | none => true
  | _ => false

def Shadow.setAt (sh : Shadow) (l : Loc) (n : Nat) (d : Bool) : Shadow :=
  match sh, l.region with
  | ⟨stack, heap, input⟩, .stack => ⟨fill stack l.off (if d then 1 else 0) n, heap, input⟩
  | ⟨stack, heap, input⟩, .heap => ⟨stack, fill heap l.off (if d then 1 else 0) n, input⟩
  | ⟨stack, heap, input⟩, .input i =>
    ⟨stack, heap, input.modify i fun a => fill a l.off (if d then 0 else 1) n⟩
  | sh, _ => sh

/-- Mark `n` bytes at `vaddr` when they translate for a store. -/
def Shadow.setVaddr (sh : Shadow) (cfg : MemCfg) (mem : Memory) (vaddr : U64) (n : Nat) (d : Bool) :
    Shadow :=
  match mem.translate cfg vaddr n true with
  | some l => sh.setAt l n d
  | none => sh

/-- Copy the flags of `n` bytes, one byte at a time, and count the bytes
copied that depend on the input. -/
def Shadow.copy (sh : Shadow) (cfg : MemCfg) (mem : Memory) (dst src : U64) (n : Nat) :
    Shadow × Nat := Id.run do
  let mut flags : ByteArray := ByteArray.emptyWithCapacity n
  let mut deps := 0
  for i in [0:n] do
    let d :=
      match mem.translate cfg (src + i.toUInt64) 1 false with
      | some l => sh.depAt l 1
      | none => false
    if d then deps := deps + 1
    flags := flags.push (if d then 1 else 0)
  let mut sh := sh
  for i in [0:n] do
    sh := sh.setVaddr cfg mem (dst + i.toUInt64) 1 (flags.get! i != 0)
  return (sh, deps)

def kMemcpy : UInt32 := symbolKey "sol_memcpy_"
def kMemmove : UInt32 := symbolKey "sol_memmove_"
def kMemset : UInt32 := symbolKey "sol_memset_"
def kMemcmp : UInt32 := symbolKey "sol_memcmp_"
def kSha256 : UInt32 := symbolKey "sol_sha256"
def kKeccak : UInt32 := symbolKey "sol_keccak256"
def kBlake3 : UInt32 := symbolKey "sol_blake3"
def kCreatePda : UInt32 := symbolKey "sol_create_program_address"
def kFindPda : UInt32 := symbolKey "sol_try_find_program_address"
def kClock : UInt32 := symbolKey "sol_get_clock_sysvar"
def kRent : UInt32 := symbolKey "sol_get_rent_sysvar"
def kEpochSchedule : UInt32 := symbolKey "sol_get_epoch_schedule_sysvar"
def kSysvar : UInt32 := symbolKey "sol_get_sysvar"
def kReturnData : UInt32 := symbolKey "sol_get_return_data"
def kLog : UInt32 := symbolKey "sol_log_"
def kLog64 : UInt32 := symbolKey "sol_log_64_"
def kLogData : UInt32 := symbolKey "sol_log_data"
def kLogPubkey : UInt32 := symbolKey "sol_log_pubkey"
def kLogCu : UInt32 := symbolKey "sol_log_compute_units_"
def kSetReturn : UInt32 := symbolKey "sol_set_return_data"
def kInvokeRust : UInt32 := symbolKey "sol_invoke_signed_rust"
def kInvokeC : UInt32 := symbolKey "sol_invoke_signed_c"
def kStackHeight : UInt32 := symbolKey "sol_get_stack_height"

/-- The shadow of a syscall, from the registers it is called with. The
runtime's writes into the caller's account views after an invocation are not
followed; account bytes already count as depending on the input. -/
def syscallShadow (cfg : MemCfg) (key : UInt32) (s : VmState) (regs : UInt32) (sh : Shadow)
    (cnt : Array Nat) : UInt32 × Shadow × Array Nat :=
  let r (i : Fin 16) := s.reg[i.val]'i.isLt
  if key == kMemcpy || key == kMemmove then
    let n := (r 3).toNat
    let (sh, deps) := sh.copy cfg s.mem (r 1) (r 2) n
    (setDep regs 0 false, sh, bump (bump cnt kCopyBytes n) kCopyDepBytes deps)
  else if key == kMemset then
    let n := (r 3).toNat
    let d := dep regs 2
    let sh := Id.run do
      let mut sh := sh
      for i in [0:n] do
        sh := sh.setVaddr cfg s.mem (r 1 + i.toUInt64) 1 d
      return sh
    (setDep regs 0 false, sh, cnt)
  else if key == kMemcmp then (setDep regs 0 false, sh.setVaddr cfg s.mem (r 4) 4 true, cnt)
  else if key == kSha256 || key == kKeccak || key == kBlake3 then
    (setDep regs 0 false, sh.setVaddr cfg s.mem (r 3) 32 true, cnt)
  else if key == kCreatePda then (setDep regs 0 true, sh.setVaddr cfg s.mem (r 4) 32 true, cnt)
  else if key == kFindPda then
    (setDep regs 0 true, (sh.setVaddr cfg s.mem (r 4) 32 true).setVaddr cfg s.mem (r 5) 1 true, cnt)
  else if key == kClock then (setDep regs 0 false, sh.setVaddr cfg s.mem (r 1) 40 true, cnt)
  else if key == kRent then (setDep regs 0 false, sh.setVaddr cfg s.mem (r 1) 17 true, cnt)
  else if key == kEpochSchedule then (setDep regs 0 false, sh.setVaddr cfg s.mem (r 1) 33 true, cnt)
  else if key == kSysvar then
    (setDep regs 0 false, sh.setVaddr cfg s.mem (r 2) (r 4).toNat true, cnt)
  else if key == kReturnData then
    (setDep regs 0 true,
      (sh.setVaddr cfg s.mem (r 1) (r 2).toNat true).setVaddr cfg s.mem (r 3) 32 true, cnt)
  else if key == kLog || key == kLog64 || key == kLogData || key == kLogPubkey || key == kLogCu
      || key == kSetReturn || key == kInvokeRust || key == kInvokeC || key == kStackHeight then
    (setDep regs 0 false, sh, cnt)
  else (setDep regs 0 true, sh, cnt)

/-- Whether `call` with these fields is a syscall, as `exec` decides it. -/
def isSyscallCall (p : Program) (src : Reg) (imm : U32) : Bool :=
  if p.version.staticSyscalls then src.val == 0 && p.isSyscall imm else p.isSyscall imm

/-- What the loop carries besides the machine. -/
structure Obs where
  regs : UInt32
  /-- Register flags saved by internal calls, innermost first. -/
  frames : List UInt32
  sh : Shadow
  cnt : Array Nat
  cur : Cur
  segs : Std.HashMap Nat Seg
  sys : Std.HashMap UInt32 (Nat × Nat)
  steps : Nat

/-- Close the current segment. -/
def closeSeg (cnt : Array Nat) (cur : Cur) (segs : Std.HashMap Nat Seg) :
    Array Nat × Std.HashMap Nat Seg :=
  if cur.len == 0 then (cnt, segs)
  else
    let li := popCount cur.read
    let lo := popCount cur.writ
    let cnt := bump (bump (bump cnt kSegs) kLiveIn li) kLiveOut lo
    let segs := segs.alter cur.start fun
      | none => some { count := 1, len := cur.len, loads := cur.loads, stores := cur.stores,
                       liveIn := li, liveOut := lo, rows := cur.rows }
      | some g => some { g with count := g.count + 1, len := max g.len cur.len }
    (cnt, segs)

/-- Account for the instruction about to run in state `s`. -/
def observe (p : Program) (s : VmState) (i : Instr) (o : Obs) : Obs :=
  match o with
  | ⟨regs, frames, sh, cnt, cur, segs, sys, steps⟩ =>
  let cur := if cur.len == 0 then { cur with start := s.pc } else cur
  let cur := { cur with len := cur.len + 1 }
  let steps := steps + 1
  let opDep (src : Operand) : Bool :=
    match src with
    | .reg r => dep regs r
    | .imm _ => false
  let opRead (c : Cur) (src : Operand) : Cur :=
    match src with
    | .reg r => c.reads r
    | .imm _ => c
  let reg (r : Reg) : U64 := s.reg[r.val]'r.isLt
  match i with
  | .alu w op d src =>
    let a := dep regs d
    let b := opDep src
    let cnt := if w == .w32 then bump cnt kAlu32 else cnt
    let (c, dd, row) : Nat × Bool × Nat :=
      match op with
      | .add | .sub => (cAddSub, a || b, 1)
      | .or | .and => (cAndOr, a || b, 1)
      | .xor => (cXor, a || b, 0)
      | .mov => (cMov, b, 0)
      | .lsh | .rsh | .arsh => if src.isImm then (cShiftImm, a, 0) else (cShiftReg, a || b, 1)
      | .mul => (cMul, a || b, 1)
      | .div | .mod => (cDiv, a || b, 1)
    let cur := if op == .mov then cur else cur.reads d
    let cur := (opRead cur src).writes d
    ⟨setDep regs d dd, frames, sh, cls cnt c dd, { cur with rows := cur.rows + row }, segs, sys, steps⟩
  | .neg _ d =>
    let a := dep regs d
    ⟨regs, frames, sh, cls cnt cNeg a, { (cur.reads d).writes d with rows := cur.rows + 1 }, segs, sys,
      steps⟩
  | .pqr _ op d src =>
    let dd := dep regs d || opDep src
    let c := match op with
      | .lmul | .uhmul | .shmul => cMul
      | _ => cDiv
    let cur := (opRead (cur.reads d) src).writes d
    ⟨setDep regs d dd, frames, sh, cls cnt c dd, { cur with rows := cur.rows + 1 }, segs, sys, steps⟩
  | .hor64 d _ =>
    ⟨regs, frames, sh, cls cnt cConst (dep regs d), (cur.reads d).writes d, segs, sys, steps⟩
  | .lddw d _ => ⟨setDep regs d false, frames, sh, cls cnt cConst false, cur.writes d, segs, sys, steps⟩
  | .endian _ d _ =>
    ⟨regs, frames, sh, cls cnt cEndian (dep regs d), (cur.reads d).writes d, segs, sys, steps⟩
  | .load sz d src off =>
    let vaddr := reg src + sx16 off
    let addrDep := dep regs src
    let cnt := if src.val == 10 then bump cnt kLoadFrame else cnt
    let cnt := if addrDep then bump cnt kLoadAddrDep else cnt
    let cnt := bump cnt kLoadBytes sz.bytes
    let (valDep, cnt) :=
      match s.mem.translate p.memCfg vaddr sz.bytes false with
      | none => (true, cnt)
      | some l =>
        let cnt :=
          match l.region with
          | .stack => bump cnt kLoadStack
          | .heap => bump cnt kLoadHeap
          | .input _ => bump cnt kLoadInput
          | _ => bump cnt kLoadRodata
        (sh.depAt l sz.bytes || addrDep, cnt)
    let cur := (cur.reads src).writes d
    ⟨setDep regs d valDep, frames, sh, cls cnt cLoad valDep, { cur with loads := cur.loads + 1 }, segs,
      sys, steps⟩
  | .store sz d off src =>
    let vaddr := reg d + sx16 off
    let addrDep := dep regs d
    let valDep := opDep src
    let cnt := if d.val == 10 then bump cnt kStoreFrame else cnt
    let cnt := if addrDep then bump cnt kStoreAddrDep else cnt
    let cnt := bump cnt kStoreBytes sz.bytes
    let (sh, cnt) :=
      match s.mem.translate p.memCfg vaddr sz.bytes true with
      | none => (sh, cnt)
      | some l =>
        let cnt :=
          match l.region with
          | .stack => bump cnt kStoreStack
          | .heap => bump cnt kStoreHeap
          | _ => bump cnt kStoreInput
        (sh.setAt l sz.bytes (valDep || addrDep), cnt)
    let cur := opRead (cur.reads d) src
    ⟨regs, frames, sh, cls cnt cStore valDep, { cur with stores := cur.stores + 1 }, segs, sys, steps⟩
  | .ja _ =>
    let (cnt, segs) := closeSeg (cls cnt cJa false) cur segs
    ⟨regs, frames, sh, cnt, {}, segs, sys, steps⟩
  | .jmp w c d src off =>
    let dd := dep regs d || opDep src
    let taken :=
      match w with
      | .w64 => c.eval (reg d) (src.sx s.toMachine)
      | .w32 => c.eval32 (lo32 (reg d)) (lo32 (src.sx s.toMachine))
    let _ := off
    let cnt := if taken then bump cnt kTaken else cnt
    let cnt := if c == .eq || c == .ne then bump cnt kJccEq else cnt
    let cur := opRead (cur.reads d) src
    let (cnt, segs) := closeSeg (cls cnt cJcc dd) { cur with rows := cur.rows + 1 } segs
    ⟨regs, frames, sh, cnt, {}, segs, sys, steps⟩
  | .call src imm =>
    if isSyscallCall p src imm then
      let (regs, sh, cnt) := syscallShadow p.memCfg imm s regs sh cnt
      let cur := ((((cur.reads 1).reads 2).reads 3).reads 4).reads 5
      let (cnt, segs) := closeSeg (cls cnt cSyscall false) (cur.writes 0) segs
      ⟨regs, frames, sh, cnt, {}, segs, sys, steps⟩
    else
      let (cnt, segs) := closeSeg (cls cnt cCall false) cur segs
      ⟨regs, regs :: frames, sh, cnt, {}, segs, sys, steps⟩
  | .callx d src _ =>
    let dd := dep regs d || dep regs src
    let (cnt, segs) := closeSeg (cls cnt cCallx dd) cur segs
    ⟨regs, regs :: frames, sh, cnt, {}, segs, sys, steps⟩
  | .exit =>
    let (cnt, segs) := closeSeg (cls cnt cExit false) cur segs
    match frames with
    | [] => ⟨regs, [], sh, cnt, {}, segs, sys, steps⟩
    | saved :: rest =>
      -- r6 to r10 return to the caller's values.
      let keep : UInt32 := 0x7c0
      ⟨(regs &&& ~~~keep) ||| (saved &&& keep), rest, sh, cnt, {}, segs, sys, steps⟩

/-- Count a syscall and the compute units charged while its handler ran. -/
def Obs.syscall (o : Obs) (key : UInt32) (cu : Nat) : Obs :=
  match o with
  | ⟨regs, frames, sh, cnt, cur, segs, sys, steps⟩ =>
    ⟨regs, frames, sh, cnt, cur, segs,
      sys.alter key fun
        | none => some (1, cu)
        | some (c, u) => some (c + 1, u + cu),
      steps⟩

/-- A function activation in progress: the pc it was entered at, the hash of
its own segments and syscalls, and its own instruction count. -/
structure Fr where
  entry : Nat := 0
  hash : UInt64 := 0xcbf29ce484222325
  own : Nat := 0

/-- Paths: of the whole run, and of each function activation (a callee's
instructions belong to the callee's path, not the caller's). -/
structure FP where
  path : UInt64 := 0xcbf29ce484222325
  stack : List Fr := [{}]
  done : Std.HashMap (Nat × UInt64) (Nat × Nat) := {}

@[inline] def mix (h x : UInt64) : UInt64 :=
  let h := (h ^^^ x) * 0x100000001b3
  h ^^^ (h >>> 29)

def FP.finish (done : Std.HashMap (Nat × UInt64) (Nat × Nat)) (f : Fr) :
    Std.HashMap (Nat × UInt64) (Nat × Nat) :=
  if f.own == 0 then done
  else done.alter (f.entry, f.hash) fun
    | none => some (1, f.own)
    | some (c, n) => some (c + 1, n)

/-- Account for a segment that ends with the transfer of control `i`. -/
def FP.step (fp : FP) (p : Program) (i : Instr) (start len : Nat) : FP :=
  match fp with
  | ⟨path, stack, done⟩ =>
    let path := mix path start.toUInt64
    let (top, rest) : Fr × List Fr :=
      match stack with
      | [] => ({}, [])
      | f :: r => (f, r)
    let top : Fr :=
      { entry := if top.own == 0 then start else top.entry, hash := mix top.hash start.toUInt64
        own := top.own + len }
    match i with
    | .call src imm =>
      if isSyscallCall p src imm then
        ⟨mix path imm.toUInt64, { top with hash := mix top.hash (imm.toUInt64 ||| 0x10000000000) } :: rest,
          done⟩
      else ⟨path, {} :: top :: rest, done⟩
    | .callx .. => ⟨path, {} :: top :: rest, done⟩
    | .exit =>
      match rest with
      | [] => ⟨path, [top], done⟩
      | _ => ⟨path, rest, FP.finish done top⟩
    | _ => ⟨path, top :: rest, done⟩

def isTransfer : Instr → Bool
  | .ja .. | .jmp .. | .call .. | .callx .. | .exit => true
  | _ => false

/-- First eight bytes of the program id: the serialized input ends with it. -/
def programPrefix (p : Program) (mem : Memory) : UInt64 := Id.run do
  let mut last : ByteArray := ByteArray.empty
  for r in mem.input do
    if r.data.size ≥ 32 then last := r.data
  let mut x : UInt64 := 0
  if last.size ≥ 32 then
    for i in [0:8] do
      x := (x <<< 8) ||| (last.get! (last.size - 32 + i)).toUInt64
  -- With several input regions the last one does not end with the program
  -- id (the bytes there are addresses or zeros): name the program by its text.
  if mem.input.size > 1 || x == 0 || (x &&& 0xffffffff) == 0x04000000 then
    let mut h : UInt64 := mix 0xcbf29ce484222325 p.text.size.toUInt64
    for i in [0:16] do
      h := mix h (p.text.getD (i * p.text.size / 16) 0)
    return h ||| 0xff00000000000000
  return x

/-- The byte at an offset of the input's address space. -/
def vget (input : Array InputRegion) (o : Nat) : Option UInt8 := do
  let r ← input.find? fun r => r.vaddrOffset ≤ o && o < r.vaddrOffset + r.data.size
  pure (r.data.get! (o - r.vaddrOffset))

def vget64 (input : Array InputRegion) (o : Nat) : Option Nat := do
  let mut x := 0
  for i in [0:8] do
    let v ← vget input (o + 7 - i)
    x := x * 256 + v.toNat
  pure x

def vend (input : Array InputRegion) : Nat :=
  input.foldl (fun m r => max m (r.vaddrOffset + r.data.size)) 0

/-- The byte ranges that fix the shape of an input in the aligned layout:
the account count, each record's marker and flags, each data length, and the
instruction length. `none` when the input does not parse as that layout. -/
def shapeAligned (input : Array InputRegion) : Option (Array (Nat × Nat)) := do
  let n ← vget64 input 0
  if n > 256 then failure
  let mut o := 8
  let mut out : Array (Nat × Nat) := #[(0, 8)]
  for _ in [0:n] do
    let m ← vget input o
    out := out.push (o, 8)
    if m == 0xff then
      let len ← vget64 input (o + 80)
      if len > accSzMax then failure
      out := out.push (o + 80, 8)
      o := (o + 88 + len + 10240 + 7) / 8 * 8 + 8
    else o := o + 8
  let ixLen ← vget64 input o
  out := out.push (o, 8)
  -- A tail may follow the program id (padding and record addresses).
  if o + 8 + ixLen + 32 ≤ vend input then pure out else failure

/-- The same for the unaligned layout of the deprecated loader. -/
def shapeUnaligned (input : Array InputRegion) : Option (Array (Nat × Nat)) := do
  let n ← vget64 input 0
  if n > 256 then failure
  let mut o := 8
  let mut out : Array (Nat × Nat) := #[(0, 8)]
  for _ in [0:n] do
    let m ← vget input o
    if m == 0xff then
      let len ← vget64 input (o + 43)
      if len > accSzMax then failure
      out := (out.push (o, 3)).push (o + 43, 8) |>.push (o + 51 + len + 32, 1)
      o := o + 51 + len + 32 + 1 + 8
    else
      out := out.push (o, 1)
      o := o + 1
  let ixLen ← vget64 input o
  out := out.push (o, 8)
  -- A tail may follow the program id (padding and record addresses).
  if o + 8 + ixLen + 32 ≤ vend input then pure out else failure

/-- The shadow at the start of a run: every input byte depends on the input
except the bytes that fix the layout, when the layout is recognised. -/
def Obs.start (cfg : MemCfg) (s : VmState) : Obs :=
  let sh : Shadow := ⟨Bytes.zeros s.mem.stack.size, Bytes.zeros s.mem.heap.size,
    s.mem.input.map fun r => Bytes.zeros r.data.size⟩
  let cnt := Array.replicate nCounters 0
  let cnt := bump (bump cnt kRegions s.mem.input.size) kInputBytes (vend s.mem.input)
  let (sh, cnt) :=
    match (shapeAligned s.mem.input).orElse fun _ => shapeUnaligned s.mem.input with
    | none => (sh, cnt)
    | some ranges =>
      (ranges.foldl (fun sh (o, n) => sh.setVaddr cfg s.mem (inputRegionStart + o.toUInt64) n false) sh,
        bump cnt kShape)
  { regs := 0, frames := [], sh, cnt, cur := {}, segs := {}, sys := {}, steps := 0 }

/-- Enter a run: the depth it runs at, or `none` when statistics are off. -/
@[never_extract, noinline] unsafe def enter (s : VmState) : Option Nat :=
  unsafeBaseIO do
    if s.cu == 0 then return none
    state.modifyGet fun st =>
      if !st.on then (none, st)
      else
        (some st.depth,
          { st with depth := st.depth + 1, tx := if st.auto && st.depth == 0 then st.tx + 1 else st.tx })

/-- Leave a run, recording it, and return `out`. -/
@[never_extract, noinline] unsafe def leave {α : Type} (prog : UInt64) (depth status : Nat) (o : Obs)
    (fp : FP) (out : α) : α :=
  unsafeBaseIO do
    let (cnt, segMap) := closeSeg o.cnt o.cur o.segs
    let done := fp.stack.foldl FP.finish fp.done
    state.modify fun st =>
      let run : Run :=
        { tx := st.tx, depth, prog, steps := o.steps, cnt
          sys := o.sys.toArray.map fun (k, c, u) => (k, c, u), segs := segMap.size, status
          path := fp.path }
      let blk := st.tx / 1000000
      let (paths, pathFirst, pathOld) :=
        done.fold (init := (st.paths, st.pathFirst, 0)) fun (acc, first, old) (entry, h) (c, n) =>
          let key := (prog, entry, h)
          let acc := acc.alter key fun
            | none => some (c, n, 1, st.tx)
            | some (c', n', txs, last) => some (c' + c, n', if last == st.tx then txs else txs + 1, st.tx)
          match first[key]? with
          | none => (acc, first.insert key blk, old)
          | some f => (acc, first, if f < blk then old + c * n else old)
      let (segs, segOld, total) :=
        segMap.fold (init := (st.segs, 0, 0)) fun (acc, old, total) pc g =>
          let ins := g.count * g.len
          match acc[(prog, pc)]? with
          | none => (acc.insert (prog, pc) { g with txs := 1, lastTx := st.tx, first := blk }, old, total + ins)
          | some h =>
            (acc.insert (prog, pc)
              { h with count := h.count + g.count, len := max h.len g.len
                       txs := if h.lastTx == st.tx then h.txs else h.txs + 1, lastTx := st.tx },
              if h.first < blk then old + ins else old, total + ins)
      let reuse := st.reuse.alter blk fun
        | none => some (total, segOld, pathOld)
        | some (t, sg, pa) => some (t + total, sg + segOld, pa + pathOld)
      { st with depth := st.depth - 1, runs := st.runs.push run, segs, paths, pathFirst, reuse }
    return out


/-! ## Run dumps

`svm-test dump-tx` turns `dumpRef.on` on for one transaction. Every run of the
interpreter it makes is then taken by `Svm.Exec.runPreparedFuelDumped` instead
of the statistics loop: the run's entry machine, each syscall with the bytes of
VM memory the handler changed, and its exit are kept here and written by
`Svm.Harness.TraceStatsRun.dumpTx`. -/

/-- A byte range of VM memory a syscall handler left changed: its virtual
address and its new bytes. -/
abbrev Change := UInt64 × ByteArray

structure SysEvent where
  key : UInt32
  pc : Nat
  /-- r1 to r5 when the handler was called. -/
  args : Array UInt64
  cuBefore : Nat
  cuAfter : Nat
  r0 : UInt64
  /-- 0 the handler returned, 1 it stopped the run with an error. -/
  status : Nat
  changes : Array Change
  /-- Sizes of the input regions after the handler (a CPI may resize them). -/
  regionSizes : Array Nat

structure DumpRun where
  depth : Nat
  /-- Index of the run that invoked this one, if any, and how many syscalls
  that run had completed when it did (this run is the callee of its next). -/
  parent : Option (Nat × Nat)
  version : Nat
  entryPc : Nat
  textOff : Nat
  /-- Hash of the program's text words, to find its ELF afterwards. -/
  textHash : UInt64
  textWords : Nat
  /-- Feature `virtual_address_space_adjustments` as the program runs (no stack frame gaps). -/
  vasAdjust : Bool
  regs : Array UInt64
  cu : Nat
  heapSize : Nat
  stackSize : Nat
  input : Array InputRegion
  sys : Array SysEvent := #[]
  /-- 0 exit, 1 fault, 2 syscall error, 3 out of fuel; `none` while running. -/
  status : Option Nat := none
  steps : Nat := 0
  r0 : UInt64 := 0
  cuLeft : Nat := 0
  /-- The input regions when the run ended (the writer keeps the writable ones). -/
  final : Array InputRegion := #[]

instance : Inhabited DumpRun :=
  ⟨{ depth := 0, parent := none, version := 0, entryPc := 0, textOff := 0, textHash := 0,
     textWords := 0, vasAdjust := false, regs := #[], cu := 0, heapSize := 0, stackSize := 0, input := #[] }⟩

structure DumpState where
  on : Bool := false
  runs : Array DumpRun := #[]
  /-- Indices of the runs entered and not yet left, innermost first. -/
  open_ : List Nat := []

instance : Inhabited DumpState := ⟨{}⟩

initialize dumpRef : IO.Ref DumpState ← IO.mkRef {}

def textHash (p : Program) : UInt64 :=
  p.text.foldl (fun h w => mix h w) (mix 0xcbf29ce484222325 p.text.size.toUInt64)

/-- Ranges where `b` differs from `a` (bytes past the end of `a` count as
changed), at virtual address `base`. -/
def diffRanges (a b : ByteArray) (base : UInt64) : Array Change := Id.run do
  let mut out : Array Change := #[]
  let mut i := 0
  while i < b.size do
    if i < a.size && a.get! i == b.get! i then
      i := i + 1
    else
      let start := i
      while i < b.size && !(i < a.size && a.get! i == b.get! i) do
        i := i + 1
      out := out.push (base + start.toUInt64, b.extract start i)
  return out

def memChanges (a b : Memory) : Array Change := Id.run do
  let mut out := diffRanges a.stack b.stack stackRegionStart
  out := out ++ diffRanges a.heap b.heap 0x300000000
  for h : j in [0:b.input.size] do
    let r := b.input[j]
    let old := (a.input[j]?.map (·.data)).getD ByteArray.empty
    out := out ++ diffRanges old r.data (inputRegionStart + r.vaddrOffset.toUInt64)
  return out

/-- Enter a run while dumping: its index, or `none` when not dumping. -/
@[never_extract, noinline] unsafe def dumpEnter (p : Program) (s : VmState) : Option Nat :=
  unsafeBaseIO do
    if s.cu == 0 then return none
    dumpRef.modifyGet fun st =>
      if !st.on then (none, st)
      else
        let id := st.runs.size
        let parent := st.open_.head?.map fun q => (q, (st.runs[q]!).sys.size)
        let run : DumpRun :=
          { depth := st.open_.length, parent, version := p.version.toNat, entryPc := s.pc,
            textOff := p.textOff, textHash := textHash p, textWords := p.text.size, vasAdjust := p.vasAdjust,
            regs := s.reg.toArray, cu := s.cu, heapSize := s.mem.heap.size,
            stackSize := s.mem.stack.size, input := s.mem.input }
        (some id, { st with runs := st.runs.push run, open_ := id :: st.open_ })

/-- Record a syscall of run `id`: `before` as the handler got it, `after` as
the loop continues with it. Returns `after`. -/
@[never_extract, noinline] unsafe def dumpSyscall (id : Nat) (key : UInt32) (before after : VmState)
    (status : Nat) : VmState :=
  unsafeBaseIO do
    let ev : SysEvent :=
      { key, pc := before.pc, args := (List.range 5).toArray.map fun i => before.reg[i + 1]!
        cuBefore := before.cu, cuAfter := after.cu, r0 := after.reg[0]!, status
        changes := memChanges before.mem after.mem
        regionSizes := after.mem.input.map (·.data.size) }
    dumpRef.modify fun st => { st with runs := st.runs.modify id fun r => { r with sys := r.sys.push ev } }
    return after

/-- Leave run `id` with `status` and its last machine `s`; returns `out`. -/
@[never_extract, noinline] unsafe def dumpLeave {α : Type} (id status steps : Nat) (s : VmState)
    (out : α) : α :=
  unsafeBaseIO do
    dumpRef.modify fun st =>
      { st with
        runs := st.runs.modify id fun r =>
          { r with status := some status, steps, r0 := s.reg[0]!, cuLeft := s.cu,
                   final := s.mem.input }
        open_ := st.open_.drop 1 }
    return out

end Svm.TraceStats
