# Positive finite limits for Hanna's square-weight exponential series

For each real parameter `q ≥ 1`, let `a_n` be the unique coefficients of the
recurrence below. The normalized coefficients `a_n / (q^n (n!)²)` converge to
a number `L(q)` with

    1/(4q) ≤ L(q) ≤ 7/(4q),
    |L(q) - a_n/(q^n(n!)²)| ≤ 50/(qn)  (n ≥ 64).

The source recurrence, with `a_0 = a_1 = 1`, is

    a_n = q n a_(n−1) + n Σ_{j=2}^{n−1} (q j − 1/j) a_j a_(n−j),  n ≥ 2.

See [A397346](https://oeis.org/A397346) (q=2),
[A397348](https://oeis.org/A397348) (q=3) and
[A397345](https://oeis.org/A397345) (q=5), contributed by Paul D. Hanna.
These entries motivate the limit statement. The published congruence proofs
are distinct; for example, the
[modulo-eight formalization](https://www.trureturing.org/research/oeis-a397346-square-weight-mod-eight/)
does not claim the analytic limit. This repository does not assert priority
or identify the limit as a closed-form constant.

[PROOF.md](PROOF.md) gives a human-readable proof, including coefficient
comparison that relates the formal exponential to the published recurrence.
Lean verifies the recurrence-based statement, including existence and
uniqueness of the coefficient sequence, the finite integer starting
certificate, and the entire analytic tail proof. It does not formalize the
separate formal-power-series derivation of the recurrence. The entry point
is `Hanna.hanna_limit` in [HannaTheorem.lean](HannaTheorem.lean).
The theorem uses only Lean's standard `propext`, `Classical.choice` and
`Quot.sound`; the finite starting certificate needs none of these.
There are no admitted proof terms and no dependence on a native computation
oracle.

## Verify

Use Lean 4.19.0 and Mathlib v4.19.0. With Elan installed:

```sh
git clone --branch v4.19.0 --depth 1 https://github.com/leanprover-community/mathlib4.git /tmp/hanna-mathlib
(cd /tmp/hanna-mathlib && lake exe cache get \
  Mathlib.Data.Nat.Choose.Bounds Mathlib.Data.Nat.Choose.Basic \
  Mathlib.Analysis.SpecificLimits.Basic Mathlib.Topology.MetricSpace.Cauchy \
  Mathlib.Tactic.NormNum Mathlib.Tactic.Positivity Mathlib.Tactic.FieldSimp \
  Mathlib.Tactic.Ring Mathlib.Tactic.Linarith)
./verify.sh /tmp/hanna-mathlib
```

The script compiles the sources in order, treating warnings as errors, in a
fresh output directory. The final axiom report belongs to the full analytic
theorem, not just to a computational sublemma.

## 中文摘要

OEIS 给出了若干归一化数列的数值，并提出极限是否有限且非零。这里把这些
数列写成一个有参数的递推族，在 Lean 中证明极限存在、严格为正，并给出显式的
误差上界。q=2、3、5 是同一个定理的特例，不是三个独立结果。
