import HannaRecurrence

open Finset
namespace Hanna

/-- Unique coefficients obtained by the source recurrence, as a function
rather than a hypothesis on a sequence. -/
noncomputable def coefficients (q : ℝ) (n : ℕ) : ℝ :=
  if _hn : 2 ≤ n then
    q*(n:ℝ)*coefficients q (n-1) + (n:ℝ) * ∑ j ∈ Icc 2 (n-1),
      if hj : 1 ≤ j ∧ j < n then
        (q*(j:ℝ) - 1/(j:ℝ))*coefficients q j*coefficients q (n-j)
      else 0
  else 1
termination_by n
decreasing_by all_goals omega

theorem coefficients_source {q : ℝ} (hq : 1 ≤ q) : Source q (coefficients q) := by
  constructor
  · exact hq
  · rw [coefficients]; simp
  · rw [coefficients]; simp
  · intro n hn
    rw [coefficients]
    simp only [dif_pos hn]
    congr 2
    apply Finset.sum_congr rfl
    intro j hj
    have h := Finset.mem_Icc.mp hj
    simp only [dif_pos (show 1 ≤ j ∧ j < n by omega)]

theorem source_unique {q a b} (ha : Source q a) (hb : Source q b) : a = b := by
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : 2 ≤ n
    · rw [ha.step n hn,hb.step n hn,ih (n-1) (by omega)]
      congr 2
      apply Finset.sum_congr rfl
      intro j hj
      have hj' := Finset.mem_Icc.mp hj
      rw [ih j (by omega),ih (n-j) (by omega)]
    · rcases (by omega : n=0 ∨ n=1) with rfl | rfl
      · rw [ha.zero,hb.zero]
      · rw [ha.one,hb.one]

#print axioms coefficients_source
#print axioms source_unique
end Hanna
