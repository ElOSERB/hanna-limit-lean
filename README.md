# Positive limits for Hanna’s square-weight exponential series

A Lean 4 proof that the coefficients of Paul D. Hanna’s formal power series, divided by $q^n(n!)^2$, converge to a strictly positive finite limit for every real $q\ge 1$. The proof gives an explicit error bound uniform in the parameter after scaling by $q$.

[English preprint (PDF)](paper/hanna-limits.pdf) · [LaTeX source](paper/hanna-limits.tex) · [中文数学审查报告](Hanna-Audit-Report.pdf) · [Full compilation log](Hanna-Full-Build.log) · [Download the verified project](Hanna-Reverification.zip)

## The theorem

Let $A(x)=\sum_{n\ge 0} a_n x^n$ be the unique real formal power series satisfying

$$
A(x)=\exp\!\left(x+\sum_{j\ge2}\frac{qj^2-1}{qj^2}\,a_jx^j\right).
$$

Writing $b_n=a_n/(q^n(n!)^2)$, there exists a real $L(q)$ such that

$$
b_n\to L(q),\qquad \frac1{4q}\le L(q)\le\frac7{4q},
\qquad |b_n-L(q)|\le\frac{50}{qn}\quad(n\ge64).
$$

Hanna recorded the finite, nonzero limit as a numerical observation. The five entries below are instances of this one parameterized theorem. The linked audit distinguishes the analytic result from earlier numerical estimates and proofs of congruences. Its literature search did not establish publication priority.

| $q$ | OEIS |
|---:|---|
| 1 | [A397242](https://oeis.org/A397242) |
| 2 | [A397346](https://oeis.org/A397346) |
| 3 | [A397348](https://oeis.org/A397348) |
| 4 | [A397245](https://oeis.org/A397245) |
| 5 | [A397345](https://oeis.org/A397345) |

## Read the formal proof

| Result | Lean source |
|---|---|
| Positive limit and error bound from the recurrence | [HannaTheorem.lean](input/hanna-limit-lean/HannaTheorem.lean) |
| Coefficientwise substitution in the formal exponential | [HannaFormalExp.lean](audit/extra/HannaFormalExp.lean) |
| Equivalence to the recurrence, existence, uniqueness and the limit from the generating function | [HannaGenerating.lean](audit/extra/HannaGenerating.lean) |
| Transitive axiom checks and the five OEIS specializations | [HannaAudit.lean](audit/extra/HannaAudit.lean) |

The [original proof outline](input/hanna-limit-lean/PROOF.md) explains the endpoint cancellation, finite integer certificate and telescoping tail bound. The [original submission](input/Hanna-limit-Lean.zip) is preserved byte for byte. The supplementary formalization and its audit are in [audit/extra](audit/extra).

## Reproduce the verification

The [GitHub Actions workflow](https://github.com/ElOSERB/hanna-limit-lean/actions/workflows/verify-lean.yml) starts a clean build when proof files, audit scripts or the workflow change. The run page has the build steps and downloadable logs. To start a run yourself, fork the repository, enable Actions in your fork, and choose **Verify Lean proofs → Run workflow** on its Actions tab. The workflow requires no user-supplied secrets.

On Linux x86-64, in a fresh checkout with Python 3.11+, Bash, curl, GNU tar and zstd installed, run

```sh
bash audit/reproduce.sh
```

The script installs the pinned Lean 4.19.0 distribution in the checkout, builds the 1,661 required Mathlib v4.19.0 and dependency modules from source, then compiles the original proof, the supplementary proof and the audit. It finishes by comparing all 2,225 published b-file entries using exact integer arithmetic. The checked theorem dependencies were confined to subsets of `propext`, `Classical.choice` and `Quot.sound`.

[Reproduction notes in Chinese](REPRODUCE.md) · [Version pins and hashes](audit/pins.json) · [Numerical checks](evidence/numerical-final.log)
