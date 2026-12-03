import HannaFormalExp
import HannaTheorem

namespace Hanna
open PowerSeries Finset Formal


/-- The exponent in the OEIS NAME, including its constant and linear coefficients. -/
noncomputable def exponent (q : ℝ) (a : ℕ → ℝ) : Series :=
  mk fun j => if j = 0 then 0 else if j = 1 then 1 else
    (q * (j:ℝ)^2 - 1) * a j / (q * (j:ℝ)^2)

private theorem scaled_derivative (q : ℝ) (hq : 1 ≤ q) (a : ℕ → ℝ) (i : ℕ) (hi : 1 ≤ i) :
    q * coeff ℝ i (seriesDeriv (exponent q a)) =
      (q * ((i+1:ℕ):ℝ) - 1/((i+1:ℕ):ℝ)) * a (i+1) := by
  have hq' : q ≠ 0 := by linarith
  rw [coeff_derivative, exponent, coeff_mk, if_neg (by omega), if_neg (by omega)]
  push_cast
  have hi' : (i:ℝ)+1 ≠ 0 := by positivity
  field_simp
  ring

private theorem middle_range (f : ℕ → ℝ) (m : ℕ) :
    (∑ i ∈ range m, f (i+2)) = ∑ j ∈ Icc 2 (m+1), f j := by
  apply sum_bij (fun i _ => i+2)
  · intro i hi; simp only [mem_range] at hi; simp only [mem_Icc]; omega
  · intro i _ j _ he; omega
  · intro j hj
    have := mem_Icc.mp hj
    exact ⟨j-2, mem_range.mpr (by omega), by omega⟩
  · intros; rfl

private theorem split_product (q : ℝ) (hq : 1 ≤ q) (a : ℕ → ℝ) (h0 : a 0 = 1) (m : ℕ) :
    q * coeff ℝ (m+1) (seriesDeriv (exponent q a) * mk a) =
      q * a (m+1) +
      (∑ j ∈ Icc 2 (m+1), (q*(j:ℝ)-1/(j:ℝ))*a j*a (m+2-j)) +
      (q*((m+2:ℕ):ℝ)-1/((m+2:ℕ):ℝ))*a (m+2) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, mul_sum]
  simp only [coeff_mk, ← mul_assoc]
  rw [sum_range_succ, sum_range_succ']
  have hd0 : coeff ℝ 0 (seriesDeriv (exponent q a)) = 1 := by
    simp [coeff_derivative, exponent]
  simp only [hd0, mul_one, Nat.sub_zero, Nat.sub_self, h0,
    scaled_derivative q hq a _ (Nat.succ_le_succ (Nat.zero_le _))]
  have hm : (∑ i ∈ range m, (q*((i+1+1:ℕ):ℝ)-1/((i+1+1:ℕ):ℝ))*a (i+1+1)*
        a (m+1-(i+1))) =
      ∑ j ∈ Icc 2 (m+1), (q*(j:ℝ)-1/(j:ℝ))*a j*a (m+2-j) := by
    rw [← middle_range]
    apply sum_congr rfl
    intro i _
    rw [show m+1-(i+1) = m+2-(i+2) by omega]
  rw [hm]
  ring

private theorem differential_row (q : ℝ) (hq : 1 ≤ q) (a : ℕ → ℝ) (h0 : a 0 = 1) (m : ℕ) :
    coeff ℝ (m+1) (seriesDeriv (mk a)) = coeff ℝ (m+1) (seriesDeriv (exponent q a) * mk a) ↔
      a (m+2) = q*((m+2:ℕ):ℝ)*a (m+1) + ((m+2:ℕ):ℝ) *
      ∑ j ∈ Icc 2 (m+1), (q*(j:ℝ)-1/(j:ℝ))*a j*a (m+2-j) := by
  have hq' : q ≠ 0 := by linarith
  rw [← mul_right_inj' hq', split_product q hq a h0, coeff_derivative, coeff_mk]
  set n : ℝ := ((m+2:ℕ):ℝ)
  have hcast : ((m+1:ℕ):ℝ)+1 = n := by dsimp [n]; push_cast; ring
  have hn : n ≠ 0 := by dsimp [n]; positivity
  rw [hcast]
  generalize a (m+2) = x
  generalize a (m+1) = y
  generalize (∑ j ∈ Icc 2 (m+1), (q*(j:ℝ)-1/(j:ℝ))*a j*a (m+2-j)) = s
  constructor <;> intro e
  · field_simp [hn] at e
    linarith only [e]
  · field_simp [hn]
    linarith only [e]

/-- On the full real parameter domain of the analytic theorem, the literal formal
exponential equation is equivalent to the submitted coefficient recurrence. -/
theorem generating_iff_source (q : ℝ) (hq : 1 ≤ q) (a : ℕ → ℝ) :
    PowerSeries.mk a = Formal.expAt (exponent q a) ↔ Source q a := by
  have hz : constantCoeff ℝ (exponent q a) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]; simp [exponent]
  rw [Formal.eq_expAt_iff _ _ hz, coeff_mk]
  have first : coeff ℝ 0 (seriesDeriv (mk a)) = coeff ℝ 0 (seriesDeriv (exponent q a) * mk a) ↔
      a 1 = a 0 := by simp [coeff_derivative, coeff_mul, exponent]
  constructor
  · rintro ⟨h0, hd⟩
    refine ⟨hq, h0, (first.mp (congrArg (coeff ℝ 0) hd)).trans h0, ?_⟩
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m+2 := ⟨n-2, by omega⟩
    exact (differential_row q hq a h0 m).mp (congrArg (coeff ℝ (m+1)) hd)
  · intro hs
    refine ⟨hs.zero, ?_⟩
    ext n
    cases n with
    | zero => exact first.mpr (hs.one.trans hs.zero.symm)
    | succ m =>
      apply (differential_row q hq a hs.zero m).mpr
      exact hs.step (m+2) (by omega)

theorem generating_iff_coefficients (q : ℝ) (hq : 1 ≤ q) (a : ℕ → ℝ) :
    PowerSeries.mk a = Formal.expAt (exponent q a) ↔ a = coefficients q := by
  rw [generating_iff_source q hq]
  exact ⟨fun h => source_unique h (coefficients_source hq), fun e => e ▸ coefficients_source hq⟩

theorem existsUnique_generating (q : ℝ) (hq : 1 ≤ q) :
    ∃! a : ℕ → ℝ, PowerSeries.mk a = Formal.expAt (exponent q a) := by
  refine ⟨coefficients q, (generating_iff_coefficients q hq _).mpr rfl, ?_⟩
  intro a ha
  exact (generating_iff_coefficients q hq a).mp ha

theorem limit_of_generating {q : ℝ} (hq : 1 ≤ q) {a : ℕ → ℝ}
    (h : PowerSeries.mk a = Formal.expAt (exponent q a)) :
    ∃ L : ℝ, Filter.Tendsto (fun n : ℕ => a n / (q^n * (n.factorial : ℝ)^2))
      Filter.atTop (nhds L) ∧ 0 < L ∧ 1/(4*q) ≤ L ∧ L ≤ 7/(4*q) ∧
      ∀ n : ℕ, 64 ≤ n → |L - a n/(q^n*(n.factorial:ℝ)^2)| ≤ 50/(q*(n:ℝ)) :=
  limit_of_source ((generating_iff_source q hq a).mp h)

end Hanna
