import HannaRecurrence
import HannaConvergence

namespace Hanna
open Filter

/-- Convert convergence and an explicit error bound for the scaled sequence
back to the normalization posed in the OEIS entries. -/
theorem unscaled_from_tail {q : ℝ} {a : ℕ → ℝ} (h : Source q a)
    (hl : ∀ n : ℕ, 64 ≤ n → (1 / 4 : ℝ) ≤ u q a n)
    (hu : ∀ n : ℕ, 64 ≤ n → u q a n ≤ (7 / 4 : ℝ))
    (hd : ∀ n : ℕ, 64 ≤ n →
      |u q a (n + 1) - u q a n| ≤ 50 / ((n : ℝ) * (n + 1 : ℕ))) :
    ∃ L : ℝ, Tendsto (fun n : ℕ => a n / (q^n * (n.factorial : ℝ)^2)) atTop (nhds L) ∧
      1 / (4 * q) ≤ L ∧ L ≤ 7 / (4 * q) ∧
      ∀ n : ℕ, 64 ≤ n → |L - a n / (q^n * (n.factorial : ℝ)^2)| ≤ 50 / (q * (n : ℝ)) := by
  have hq : 0 < q := by linarith [h.one_le_q]
  obtain ⟨U, hT, hL, hH, hD⟩ := convergence_from_tail (u q a) hl hu hd
  have eq_u (n : ℕ) : u q a n / q = a n / (q^n * (n.factorial : ℝ)^2) := by
    unfold u
    have hd' : q^n * (n.factorial : ℝ)^2 ≠ 0 := by positivity
    field_simp [ne_of_gt hq, hd']
    ring
  refine ⟨U / q, ?_, ?_, ?_, ?_⟩
  · have hdT := hT.div_const q
    simpa only [eq_u] using hdT
  · rw [← div_div]; exact div_le_div_of_nonneg_right hL hq.le
  · rw [← div_div]; exact div_le_div_of_nonneg_right hH hq.le
  · intro n hn
    rw [← eq_u, ← sub_div, abs_div, abs_of_pos hq, mul_comm q, ← div_div]
    exact div_le_div_of_nonneg_right (hD n hn) hq.le

#print axioms Hanna.unscaled_from_tail
end Hanna
