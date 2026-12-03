import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace Hanna.Formal
open PowerSeries Finset
abbrev Series := PowerSeries ℝ
noncomputable abbrev seriesDeriv := PowerSeries.derivative ℝ

/-- Taylor term evaluated at H. -/
noncomputable def term (H : Series) (k : ℕ) : Series :=
  C ℝ (1 / (k.factorial : ℝ)) * H ^ k

/-- Taylor polynomial through degree N in the inner series. -/
noncomputable def taylor (H : Series) (N : ℕ) : Series :=
  ∑ k ∈ range (N+1), term H k

/-- Coefficientwise substitution of H (of constant term zero) into exp(X). -/
noncomputable def expAt (H : Series) : Series :=
  mk fun n => coeff ℝ n (taylor H n)

theorem expAt_coeff (H : Series) (n : ℕ) :
    coeff ℝ n (expAt H) = ∑ k ∈ range (n+1),
      coeff ℝ k (PowerSeries.exp ℝ) * coeff ℝ n (H^k) := by
  simp [expAt, taylor, term, coeff_exp]

private theorem stable (H : Series) (hz : constantCoeff ℝ H = 0)
    {i N : ℕ} (hi : i ≤ N) : coeff ℝ i (taylor H N) = coeff ℝ i (expAt H) := by
  induction N, hi using Nat.le_induction with
  | base => simp [expAt]
  | succ N hi ih =>
    have hv : coeff ℝ i (H^(N+1)) = 0 :=
      X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd (X_dvd_iff.mpr hz) (N+1)) i (by omega)
    rw [taylor, sum_range_succ, map_add, term, coeff_C_mul, hv, mul_zero, add_zero]
    exact ih

private theorem dterm (H : Series) (k : ℕ) :
    seriesDeriv (term H (k+1)) = seriesDeriv H * term H k := by
  have hr : (1 / ((k+1).factorial : ℝ)) * ((k:ℝ)+1) = 1 / (k.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    have h : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
    field_simp
  have hm := congrArg (C ℝ) hr
  simp only [map_mul, map_add, map_natCast, map_one] at hm
  unfold term
  rw [Derivation.leibniz, derivative_C, smul_zero, add_zero, Derivation.leibniz_pow]
  simp only [Nat.add_sub_cancel, nsmul_eq_mul, smul_eq_mul, Nat.cast_succ]
  rw [← hm]
  ring

private theorem dtaylor (H : Series) (n : ℕ) :
    seriesDeriv (taylor H (n+1)) = seriesDeriv H * taylor H n := by
  rw [taylor, map_sum, sum_range_succ', taylor, mul_sum]
  simp only [term, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, map_one, mul_one,
    Derivation.map_one_eq_zero, add_zero]
  exact sum_congr rfl fun i _ => dterm H i

theorem expAt_derivative (H : Series) (hz : constantCoeff ℝ H = 0) :
    seriesDeriv (expAt H) = seriesDeriv H * expAt H := by
  ext n
  rw [coeff_derivative, ← stable H hz (le_refl (n+1)), ← coeff_derivative, dtaylor,
    coeff_mul, coeff_mul]
  apply sum_congr rfl
  intro p hp
  rw [stable H hz (show p.2 ≤ n by have := Finset.mem_antidiagonal.mp hp; omega)]

private theorem ode_unique (B F G : Series) (hf : seriesDeriv F = B*F) (hg : seriesDeriv G = B*G)
    (h0 : coeff ℝ 0 F = coeff ℝ 0 G) : F = G := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact h0
    | succ n =>
      have he : coeff ℝ n (B * F) = coeff ℝ n (B * G) := by
        rw [coeff_mul, coeff_mul]
        apply sum_congr rfl
        intro p hp
        rw [ih p.2 (by have := Finset.mem_antidiagonal.mp hp; omega)]
      rw [← hf, ← hg, coeff_derivative, coeff_derivative] at he
      exact mul_right_cancel₀ (by positivity : (n:ℝ)+1 ≠ 0) he

theorem eq_expAt_iff (H F : Series) (hz : constantCoeff ℝ H = 0) :
    F = expAt H ↔ coeff ℝ 0 F = 1 ∧ seriesDeriv F = seriesDeriv H * F := by
  have h0 : coeff ℝ 0 (expAt H) = 1 := by simp [expAt, taylor, term]
  constructor
  · rintro rfl
    exact ⟨h0, expAt_derivative H hz⟩
  · rintro ⟨hc, hd⟩
    exact ode_unique (seriesDeriv H) F _ hd (expAt_derivative H hz) (hc.trans h0.symm)

end Hanna.Formal
