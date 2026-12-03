# A finite positive limit for Hanna’s square-weight exponential series

**Research draft; not a claim of first publication.** This treats one asymptotic problem for a parameterized family; two parameter values are not two independent discoveries. The proof below uses an independently reproducible finite integer calculation of 64 terms. Separate certificates must be read according to their stated scope.

## Source and theorem

Let q ≥ 1 be real. The formal series A(x) = Σ aₙxⁿ is defined by

    A(x) = exp(x + Σ_{j≥2} (1 − 1/(qj²)) aⱼ xʲ).

The constant coefficient is a₀ = 1 and the linear coefficient is a₁ = 1. Define bₙ = aₙ/(qⁿ (n!)²) for n ≥ 1. Then there is a finite positive limit L(q) with

    1/(4q) ≤ L(q) ≤ 7/(4q),
    |bₙ − L(q)| ≤ 50/(qn) for n ≥ 64.

The positive finite limit was posed as a numerical observation in Paul D. Hanna's OEIS entries [A397346 (q=2)](https://oeis.org/A397346), [A397348 (q=3)](https://oeis.org/A397348), and [A397345 (q=5)](https://oeis.org/A397345). No conjectured numerical value is used or identified as an exact limit. The related mod-8/oddness statements are *different* questions; see [published Lean project for q=2](https://www.trureturing.org/research/oeis-a397346-square-weight-mod-eight/) and [for q=3](https://www.trureturing.org/research/oeis-a397348-square-weight-parity/). Those project pages explicitly exclude the analytic limit from their claims. A search by these sequence IDs and asymptotic/limit keywords found the OEIS statements and the residue proofs, and no prior proof of this limit; this is not an exhaustive priority determination.

## 1. Source correspondence and endpoint cancellation

Write the formal logarithm on the right of the source equation as H. The formal identity A' = A H' gives, at degree n−1 for every n ≥ 2,

    n aₙ = aₙ₋₁ + Σ_{j=2}^n (j − 1/(qj)) aⱼ aₙ₋ⱼ.

Since a₀ = 1, moving j=n to the left leaves aₙ/(qn). This yields

    aₙ = qn aₙ₋₁ + n Σ_{j=2}^{n−1} (qj − 1/j) aⱼ aₙ₋ⱼ.                (1)

This is formula (7) in A397346/A397348 and formula (6) in A397345 after j=k+1. Equation (1) defines every coefficient uniquely from a₀=a₁=1; the reverse implication follows by the formal derivative identity and matching constants. In particular a₂=2q and all aₙ are positive.

Set uₙ = q bₙ. Then u₁=1 and u₂=1/2. The factorials in (1) give

    uₙ = uₙ₋₁/n + Σ_{j=2}^{n−1}
              n (j−1/(qj)) uⱼ uₙ₋ⱼ / C(n,j)².                          (2)

For n ≥ 3 isolate j=n−1, using C(n,n−1)=n and u₁=1. Thus

    uₙ = (1−1/(qn(n−1)))uₙ₋₁ + Rₙ,                                    (3)
    Rₙ = Σ_{j=2}^{n−2} n(j−1/(qj)) uⱼ uₙ₋ⱼ / C(n,j)² ≥ 0.

The potentially order-1/n endpoint contributions have cancelled. Replacing all correction terms by independent positive bounds *before* isolating this endpoint would give a misleading divergent bound.

## 2. A uniform finite starting interval

Define positive integers P₁=1 and, for n≥2,

    Pₙ = n Σ_{j=1}^{n−1} j Pⱼ Pₙ₋ⱼ,    Wₙ = Pₙ/(n!)².

After division by (n!)² the weights in this recurrence become nj/C(n,j)². In (2) the j=1 weight of this majorant is exactly 1/n, and all the other weights are at least those of (2). Since u₁=W₁=1, induction gives 0<uₙ≤Wₙ for all n≥1.

For 1≤n≤64, Pₙ≤(n!)². Here is the entire finite certificate algorithm, using exact integers:

```python
from math import factorial
P = [0, 1]
for n in range(2,65):
    P.append(n * sum(j * P[j] * P[n-j] for j in range(1,n)))
assert all(P[n] <= factorial(n)**2 for n in range(1,65))
```

The seed P₀=0 is only an unused array placeholder. There are no assumptions from the OEIS tables. Therefore uₙ≤1 for 1≤n≤64.

## 3. Tail bootstrap

For n≥65 set Sₙ = Σ_{j=2}^{n−2} nj/C(n,j)². At j=2 and n−2, use C(n,2). On 3≤j≤n−3, use C(n,j)≥C(n,3) by symmetry and monotonicity of binomial coefficients up to the middle. Bound nj by n² and the number of central terms by n. Then

    Sₙ ≤ 2n² / C(n,2)² + n³ / C(n,3)²
       = [8 + 36n/(n−2)²]/(n−1)²
       ≤ 9/(n−1)² ≤ 12/[n(n−1)].

Indeed 36n≤(n−2)² already at n≥65 since n−2≥(3/4)n and n≥64. The last inequality needs only n≥4. If all preceding u-values are at most 2, (3) implies

    0 ≤ Rₙ ≤ 4 Sₙ ≤ 48/[n(n−1)],
    uₙ ≤ uₙ₋₁ + 48/[n(n−1)].

Strong induction, starting at 64, now gives

    uₙ ≤ 1 + 48(1/64 − 1/n) < 7/4 < 2   (n≥64).

The inductive envelope telescopes, since 1/[n(n−1)]=1/(n−1)−1/n. Every argument uⱼ, uₙ₋ⱼ in Rₙ lies strictly before n and is already bounded, so this is not circular.

For a lower bound set ℓₙ=1/4+1/(2n) for n≥2. It equals u₂ at n=2. Since ℓₙ₋₁≤1/2 and q≥1, (3) gives

    uₙ ≥ (1−1/[qn(n−1)])ℓₙ₋₁
       ≥ ℓₙ₋₁ − 1/[2n(n−1)] = ℓₙ.

In particular all the terms from n=2 onwards are at least 1/4.

## 4. Convergence

For n≥65, subtract uₙ₋₁ from (3). The negative term has absolute value at most 2/[n(n−1)] and the remainder has absolute value at most 48/[n(n−1)]. Thus

    |uₙ−uₙ₋₁| ≤ 50/[n(n−1)].

Summing gives |uₘ−uₙ|≤50(1/n−1/m) whenever m≥n≥64. Thus u is Cauchy in the reals; let U be its limit. The bounds imply 1/4≤U≤7/4. Taking m→∞ and dividing by q proves the theorem and the tail estimate.

## Scope

This analysis does not certify an exact closed form for L(q), and 0.382102660872332… in the q=2 entry is explicitly the value at n=1000, not necessarily the limit. The Lean sources verify the recurrence-based analytic statement, not just the finite prefix; the formal-power-series derivation of the recurrence is given above as a human argument.
