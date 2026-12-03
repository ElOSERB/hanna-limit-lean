import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open scoped BigOperators

private theorem hanna_choose_three_le {n j : ℕ} (hj : 3 ≤ j) (hj' : j ≤ n - 3) :
    n.choose 3 ≤ n.choose j := by
  have hmono : ∀ k : ℕ, 3 ≤ k → k ≤ n / 2 → n.choose 3 ≤ n.choose k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ k hk ih =>
      intro h
      have h' : k < n / 2 := by omega
      exact (ih h'.le).trans (Nat.choose_le_succ_of_lt_half_left h')
  by_cases h : j ≤ n / 2
  · exact hmono j hj h
  · rw [← Nat.choose_symm (show j ≤ n by omega)]
    exact hmono (n - j) (by omega) (by omega)

private theorem hanna_cast_choose_two {n : ℕ} (hn : 2 ≤ n) :
    (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  have h := congrArg (fun a : ℕ => (a : ℝ)) (Nat.descFactorial_eq_factorial_mul_choose n 2)
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.mul_one,
    Nat.cast_mul, Nat.cast_sub (show 1 ≤ n by omega)] at h
  norm_num [Nat.factorial_succ] at h
  linarith

private theorem hanna_cast_choose_three {n : ℕ} (hn : 3 ≤ n) :
    (n.choose 3 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) / 6 := by
  have h := congrArg (fun a : ℕ => (a : ℝ)) (Nat.descFactorial_eq_factorial_mul_choose n 3)
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.mul_one,
    Nat.cast_mul, Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_sub (show 2 ≤ n by omega)] at h
  norm_num [Nat.factorial_succ] at h
  nlinarith

/-- The total middle-binomial weight of the normalized Hanna recurrence is O(n⁻²). -/
theorem hanna_middle_weight (n : ℕ) (hn : 65 ≤ n) :
    (∑ j ∈ Finset.Icc 2 (n-2), (n:ℝ)*(j:ℝ)/(n.choose j:ℝ)^2) ≤
      12/((n:ℝ)*((n:ℝ)-1)) := by
  let x : ℝ := n
  have h65 : 65 ≤ x := by
    change (65 : ℝ) ≤ (n : ℝ)
    exact_mod_cast hn
  have hx : 0 < x := by linarith
  have h1 : 0 < x - 1 := by linarith
  have h2 : 0 < x - 2 := by linarith
  let w (j : ℕ) : ℝ := x * (j : ℝ) / (n.choose j : ℝ)^2
  have hnum {j : ℕ} (h : j ≤ n) : x * (j : ℝ) ≤ x ^ 2 := by
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left (by change (j : ℝ) ≤ (n : ℝ); exact_mod_cast h) hx.le
  have hchoose (k : ℕ) (hk : k ≤ n) : 0 < (n.choose k : ℝ) := by
    exact_mod_cast Nat.choose_pos hk
  have hsmall {j : ℕ} (hj : j ≤ n) (he : n.choose j = n.choose 2) :
      w j ≤ x^2/(n.choose 2 : ℝ)^2 := by
    unfold w
    rw [he]
    exact div_le_div_of_nonneg_right (hnum hj) (sq_nonneg _)
  have hcentral (j : ℕ) (hj : j ∈ Finset.Icc 3 (n-3)) :
      w j ≤ x^2/(n.choose 3 : ℝ)^2 := by
    obtain ⟨hla, hhi⟩ := Finset.mem_Icc.mp hj
    have hc : (n.choose 3 : ℝ) ≤ (n.choose j : ℝ) := by
      exact_mod_cast hanna_choose_three_le hla hhi
    exact div_le_div₀ (sq_nonneg _) (hnum (by omega))
      (sq_pos_of_pos (hchoose 3 (by omega)))
      (pow_le_pow_left₀ (hchoose 3 (by omega)).le hc 2)
  have hcnt : ((Finset.Icc 3 (n-3)).card : ℝ) ≤ x := by
    apply Nat.cast_le.mpr
    rw [Nat.card_Icc]
    omega
  have hcentral_sum :
      (∑ j ∈ Finset.Icc 3 (n-3), w j) ≤ x^3/(n.choose 3 : ℝ)^2 := by
    calc
      _ ≤ ∑ _ ∈ Finset.Icc 3 (n-3), x^2/(n.choose 3 : ℝ)^2 :=
        Finset.sum_le_sum hcentral
      _ = ((Finset.Icc 3 (n-3)).card : ℝ) * (x^2/(n.choose 3 : ℝ)^2) := by
        simp
      _ ≤ x * (x^2/(n.choose 3 : ℝ)^2) :=
        mul_le_mul_of_nonneg_right hcnt (by positivity)
      _ = _ := by ring
  have hsplit :
      Finset.Icc 2 (n-2) = insert 2 (insert (n-2) (Finset.Icc 3 (n-3))) := by
    ext j
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  have hend : n-2 ∉ Finset.Icc 3 (n-3) := by simp only [Finset.mem_Icc]; omega
  have hstart : 2 ∉ insert (n-2) (Finset.Icc 3 (n-3)) := by
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  change (∑ j ∈ Finset.Icc 2 (n-2), w j) ≤ 12/(x*(x-1))
  rw [hsplit, Finset.sum_insert hstart, Finset.sum_insert hend]
  have h8 : x^2/(n.choose 2 : ℝ)^2 = 4/(x-1)^2 := by
    rw [hanna_cast_choose_two (by omega)]
    change x^2/(x*(x-1)/2)^2 = 4/(x-1)^2
    field_simp [hx.ne', h1.ne']
    ring
  have h36 : x^3/(n.choose 3 : ℝ)^2 = (36*x/(x-2)^2)/(x-1)^2 := by
    rw [hanna_cast_choose_three (by omega)]
    change x^3/(x*(x-1)*(x-2)/6)^2 = (36*x/(x-2)^2)/(x-1)^2
    field_simp [hx.ne', h1.ne', h2.ne']
    ring
  have h36x : 36*x ≤ (x-2)^2 := by
    nlinarith [mul_nonneg (show 0 ≤ x-40 by linarith) hx.le]
  calc
    _ ≤ x^2/(n.choose 2 : ℝ)^2 +
          (x^2/(n.choose 2 : ℝ)^2 + x^3/(n.choose 3 : ℝ)^2) :=
      add_le_add (hsmall (by omega) rfl)
        (add_le_add (hsmall (by omega) (Nat.choose_symm (show 2 ≤ n by omega))) hcentral_sum)
    _ = (8 + 36*x/(x-2)^2)/(x-1)^2 := by rw [h8, h36]; ring
    _ ≤ 9/(x-1)^2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      have hh : 36*x/(x-2)^2 ≤ 1 :=
        (div_le_one (sq_pos_of_pos h2)).mpr h36x
      linarith
    _ = (9/(x-1))/(x-1) := by rw [pow_two, div_div]
    _ ≤ (12/x)/(x-1) := by
      apply div_le_div_of_nonneg_right _ h1.le
      apply (div_le_div_iff₀ h1 hx).mpr
      linarith
    _ = _ := by rw [div_div]

#print axioms hanna_middle_weight
