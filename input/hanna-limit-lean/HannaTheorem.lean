import HannaPrefix
import HannaEndpoint
import HannaTail
import HannaUnscale
import HannaSource

namespace Hanna
open Filter

/-- The coefficients defined by Hanna's published recurrence, normalized by
`q^n(n!)²`, have a finite strictly positive limit for every real `q ≥ 1`.
The error bound is uniform in `q` after multiplying it by `q`. -/
theorem limit_of_source {q : ℝ} {a : ℕ → ℝ} (h : Source q a) :
    ∃ L : ℝ, Tendsto (fun n : ℕ => a n / (q^n * (n.factorial : ℝ)^2)) atTop (nhds L) ∧
      0 < L ∧ 1 / (4 * q) ≤ L ∧ L ≤ 7 / (4 * q) ∧
      ∀ n : ℕ, 64 ≤ n → |L - a n / (q^n * (n.factorial : ℝ)^2)| ≤ 50 / (q * (n : ℝ)) := by
  obtain ⟨hl, hu, hd⟩ := tail_from_endpoint q (u q a) (weight q) h.one_le_q (u_two h)
    (fun n _ => u_nonneg h n) (u_prefix h)
    (fun _ _ hj _ => w_bounds h.one_le_q (by omega)) (fun _ hn => u_endpoint h hn)
  obtain ⟨L, hL, hlL, huL, hdL⟩ := unscaled_from_tail h hl hu hd
  have hq : 0 < q := by linarith [h.one_le_q]
  refine ⟨L, hL, ?_, hlL, huL, hdL⟩
  exact (show (0 : ℝ) < 1 / (4 * q) by positivity).trans_le hlL

/-- Unconditional specialization to the uniquely defined coefficient sequence. -/
theorem hanna_limit (q : ℝ) (hq : 1 ≤ q) :
    ∃ L : ℝ, Tendsto (fun n : ℕ => coefficients q n / (q^n * (n.factorial : ℝ)^2))
      atTop (nhds L) ∧ 0 < L ∧ 1 / (4 * q) ≤ L ∧ L ≤ 7 / (4 * q) ∧
      ∀ n : ℕ, 64 ≤ n →
        |L - coefficients q n / (q^n * (n.factorial : ℝ)^2)| ≤ 50 / (q * (n : ℝ)) :=
  limit_of_source (coefficients_source hq)

#print axioms Hanna.hanna_limit

end Hanna
