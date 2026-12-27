# What memory reveals about a rotating bit

John Tripodo · Lean 4.36.0 · Apache-2.0

A finite quantum memory receives a uniformly random axis and a fair sign. After any word in a dense rotation alphabet, a single binary detector must reproduce the signed projection onto a reference axis. How much information about the axis must the memory reveal? We reduce arbitrary finite Kraus devices to one measurement on the original memory and give matching unitary constructions. Below the Clifford threshold, the minimum accessible information and the minimum Holevo information coincide with a finite optimization over subset sizes. One level below the threshold, the exact-response minimum converges to 0.6761135 bits, whereas it vanishes at the threshold. For a fixed alphabet of adjacent rotations and a common average state, we also determine the exact memory dimension at every deadline. At any fixed error strictly between zero and one half, the logarithm of the required dimension has the same order as the distance a positive rotation word can reach at that deadline, capped by the number of axes.

[Paper (PDF)](https://github.com/jjtripodo-lgtm/rotating-bit-lean/blob/e79eb43f0464bf79211885f555b18b4107b1d2bc/RotatingBit.pdf) · [Challenge](Challenge.lean) · [Solution](Solution.lean) · [Proof report](audit.txt)

## Paper to Lean

Finite complex Kraus devices and finite measurements. The all-word results use detector pullback order. The deadline results require a common sign average. The separate real classification, alternate amplitude cutoff, sharper entropy horizon corollary and decimal evaluations are outside the nine comparison targets.

| Paper | Lean declaration | Scope |
|---|---|---|
| Theorem 1 (measurement) | [`RotationMemory.concreteMeasurement`](Information.lean#L3459) | One POVM from dense word tests and finite Kraus generators below threshold. |
| Theorem 1 (converse) | [`RotationMemory.theoremOneConverse`](MemoryCore.lean#L3256) | Realization of prescribed subset laws by a unitary machine. |
| Theorem 2 | [`RotationMemory.theoremTwo`](Information.lean#L4651) | Common minimum in nats, with empty sets for infeasible budgets. Divide by log 2 for bits. |
| Theorem 3 | [`RotationMemory.actualLimit`](Information.lean#L4244) | Limit in bits at an entropy-parametrized dimension rate. |
| Theorem 3 (one missing level) | [`RotationMemory.missingJump`](Information.lean#L4270) | Strictly positive limiting information at full visibility. The displayed decimal is numerical. |
| Section 7 (threshold) | [`RotationMemory.thresholdZero`](Information.lean#L4818) | Zero leakage at full visibility for arbitrary alphabets. |
| Theorem 4 (exact) | [`RotationMemory.theoremFourExact`](MemoryCore.lean#L6260) | Least dimension for a common average state at any deadline. |
| Theorem 4 (compression) | [`RotationMemory.deadlineCompression`](Information.lean#L5177) | Deletion of r levels and the resulting probability error bound. |
| Theorem 5 | [`Steering.theoremFive`](Noisy.lean#L2607) | Two-sided bounds with a common deadline and half-amplitude radius for fixed error. |

## Reading the proof

The challenge imports only Mathlib. Its nine placeholders specify the comparison targets. The solution imports the proofs without importing the challenge. Original module names in the manuscript appear as section comments in the consolidated files. For example, [RotationSteps](MemoryCore.lean#L29) opens MemoryCore. MemoryCore develops the subset laws, exact device and deadline machinery. Information handles the rotation action, the information minima and the smaller device. MatrixDPI supplies data processing. Noisy constructs positive words and proves the same-deadline bounds.

Probabilities are measured on sign-averaged loads. In the all-word model a signed detector expectation has tolerance 1 minus visibility. In the deadline model a probability tolerance e corresponds to expectation tolerance 2e. A positive three-site word can steer equal-length real vectors to error of order 1/s in order s letters. The proof uses compactness, cancellation of half-turn errors, and commutators. It does not assume an inverse gate.

## Reproduce

Use the pinned toolchain and Mathlib revision. Run from the repository root with Python 3.12 and NumPy installed.

~~~sh
sha256sum -c SHA256SUMS
lake exe cache get
lake build
lake env python3 -B verify.py
export OPENBLAS_NUM_THREADS=1
for t in check horizon_check transport_check pulse_check pooling_check score_check concrete_check
do
  python3 -B -W error "$t.py" || exit 1
done
~~~

The combined axiom inspection covers 819 project declarations. The nine endpoints in comparator.json have separate statements. The Challenge placeholders are intentional. To run the comparison with the required sandbox support, use `lake comparator` in the project root. The checks do not establish novelty or verify the written-only claims.

The paper was primarily AI-generated. AI systems contributed to research, proofs, writing and review under the author's direction. See formalization.yaml for provenance. The repository license applies to the code and supporting repository files. The paper is distributed separately.
