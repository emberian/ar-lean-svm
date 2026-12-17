# lean-svm

An executable Lean 4 model of the Solana runtime, written to capture its consensus-relevant semantics such that:

- properties of on-chain programs can be proven against it,
- two sBPF binaries can be proven equivalent (e.g., optimized vs. reference, before vs. after an upgrade),
- tooling (CU optimizers, debuggers, CU bounds, symbolic execution) can be built on the same definitions.

## Building and testing

This command builds everything, checks import layering and the no-`sorry` rule, runs `lake test`, and runs the conformance tests. The `svm-test` executable supports these subcommands:

    svm-test instr     <firedancer>/src/flamenco/vm/instr_test
    svm-test vmdiff    <cases> <expected>
    svm-test syscall   <test-vectors>/syscall/fixtures
    svm-test serialize <test-vectors>/vm_serialization/fixtures
    svm-test elf       <test-vectors>/elf_loader/fixtures
    svm-test instrfx   <test-vectors>/instr/fixtures/<dir>
    svm-test txn       <test-vectors>/txn/fixtures
    svm-test block     <test-vectors>/block/fixtures
    svm-test blockdump <src> <dst>

The fixture suites need a checkout of `firedancer-io/test-vectors` at the commit in Firedancer's `contrib/test/test-vectors-commit-sha.txt`. `blockdump` exports post-states from block fixtures in `<src>` to `<dst>` for `gen_chain.py`.

The mainnet and bench subcommands replay blocks dumped by Firedancer: `block-<slot>.blockctx`, `block-<slot>.footer` and the signed packets in `block-<slot>.wire` (see [bench/README.md](bench/README.md)). A block can also be captured without Firedancer, from a snapshot of its parent slot and the block's shreds (`solcap` in dregg-winter-workshop `consensus/solcap`); its `.footer` is a `SOLCAP01` sidecar (`Svm/Harness/MainnetBlock.lean`) holding the bank hash from the block footer. `mainnet-bankchange` and the optional `<bank-dir>` of `mainnet-chain` write each block whose replay matches as one bank's account changes (`SBNK`, `BlockTest.encodeBankChange`):

    svm-test mainnet [--execution-only] [--dup] <dump-dir | blockctx>
    svm-test mainnet-chain <dump-dir> [<bank-dir>]
    svm-test mainnet-bankchange <blockctx> <bank-dir>
    svm-test mainnet-trace <blockctx> <footer> <txn-fixture-dir>
    svm-test bench         <blockctx> <footer>

## Layout

    Svm/Spec          pure semantics; what theorems are about
    Svm/Exec          proved executable refinements used by replay
    Svm/Proof         lemmas and (later) the program logic
    Svm/Conformance   the observable-equivalence contract
    Svm/Harness       test drivers (IO)
    Svm/Test          self-contained tests and axiom audits (`lake test`)
    Main.lean         svm-test executable
    TestMain.lean     `lake test` driver

`import Svm.Spec` is sufficient for execution and proofs. `import Svm.Exec`
adds proved compiler replacements for the VM, memory operations, loading
and block replay. `Svm.Exec.executeBlock_eq` covers replay with *any*
`Exec.ProgramCache`, including an empty cache or one built under different
features. A bank does not supply a loader. Replay selects the cache after
block preparation: a change to either the active flags or their activation
slots invalidates cached images, and lookups still check the program's
owner and bytes.

LLM usage is fine, but please no one-shot-slop.
Instead be observant of critical of the models code, and fight bad code wherever you see it.
This is especially important for the Spec, vs. in the Exec, it is probably fine if it is faster, not fitted to the benchmark, and has a refinement proof.
The spec should over time develop into a well readable reference, almost like Literate Programming.
Changes in the spec which are 
For proofs be very careful about formulating the right statement, and repeat what you think it proves in natural language.
The proof itself can initially be fully LLM generated, if it proofs the statement and passes `scripts/check_layers.sh` (no sorry etc.) it is already worth something.
There can be additional value in later simplifying the proof or taking a more elegant approach if it allows insight into the structure of the problem.
