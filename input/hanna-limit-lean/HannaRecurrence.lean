import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open Finset

namespace Hanna

/-- Hanna's published coefficient recurrence (obtained by formal logarithmic
differentiation). The first two coefficients are both 1. -/
structure Source (q : ℝ) (a : ℕ → ℝ) : Prop where
  one_le_q : 1 ≤ q
  zero : a 0 = 1
  one : a 1 = 1
  step : ∀ n : ℕ, 2 ≤ n →
    a n = q*(n:ℝ)*a (n-1) + (n:ℝ) * ∑ j ∈ Icc 2 (n-1),
      (q*(j:ℝ) - 1/(j:ℝ))*a j*a (n-j)

noncomputable def u (q : ℝ) (a : ℕ → ℝ) (n : ℕ) : ℝ := q*a n/(q^n * (n.factorial:ℝ)^2)
noncomputable def weight (q : ℝ) (n j : ℕ) : ℝ := (n:ℝ)*((j:ℝ)-1/(q*(j:ℝ)))/(n.choose j:ℝ)^2
noncomputable def wmax (n j : ℕ) : ℝ := (n:ℝ)*(j:ℝ)/(n.choose j:ℝ)^2

theorem u_one {q a} (h : Source q a) : u q a 1 = 1 := by
  have hq : q ≠ 0 := by linarith [h.one_le_q]
  simp [u,h.one,hq]

theorem w_bounds {q : ℝ} (hq : 1 ≤ q) {n j : ℕ} (hj : 1 ≤ j) :
    0 ≤ weight q n j ∧ weight q n j ≤ wmax n j := by
  have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hp : 0 < q*j := by positivity
  have hmul : 1 ≤ q*j := one_le_mul_of_one_le_of_one_le hq hj'
  have hinv : 1/(q*(j:ℝ)) ≤ 1 := (div_le_iff₀ hp).2 (by linarith)
  constructor
  · unfold weight
    exact div_nonneg (mul_nonneg (by positivity) (by linarith)) (by positivity)
  · unfold weight wmax
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)

theorem u_step {q a} (h : Source q a) {n : ℕ} (hn : 2 ≤ n) :
    u q a n = u q a (n-1)/(n:ℝ) + ∑ j ∈ Icc 2 (n-1),
      weight q n j * u q a j * u q a (n-j) := by
  have hq : q ≠ 0 := by linarith [h.one_le_q]
  have hn0 : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hp : q^n ≠ 0 := pow_ne_zero _ hq
  have hf (k : ℕ) : (k.factorial:ℝ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  have hfac : (n.factorial:ℝ) = n*( (n-1).factorial:ℝ) := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    simp [Nat.factorial_succ]
  have hpow : q^n = q^(n-1)*q := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    simp [pow_succ]
  conv_lhs => unfold u; rw [h.step n hn]
  rw [mul_add,add_div]
  congr 1
  · unfold u
    rw [hfac,hpow]
    field_simp
    ring
  · simp only [div_eq_mul_inv,Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    obtain ⟨hj₁,hj₂⟩ := Finset.mem_Icc.mp hj
    have hjn : j ≤ n := by omega
    have hj0 : (j:ℝ) ≠ 0 := by exact_mod_cast (show j ≠ 0 by omega)
    have hc : (n.choose j:ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hjn).ne'
    have hb : (n.choose j:ℝ) * (j.factorial:ℝ) * ((n-j).factorial:ℝ) = (n.factorial:ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjn
    have hp' : q^n = q^j*q^(n-j) := by
      rw [←pow_add]; congr 1; omega
    unfold weight u
    rw [← hb,hp']
    field_simp
    ring

end Hanna
