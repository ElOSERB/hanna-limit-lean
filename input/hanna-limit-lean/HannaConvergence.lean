import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Telescoping convergence bridge for the normalized Hanna sequence. -/
namespace Hanna

open Filter

theorem tail_distance (u : ℕ → ℝ)
    (hd : ∀ n : ℕ, 64 ≤ n →
      |u (n + 1) - u n| ≤ 50 / ((n : ℝ) * (n + 1 : ℕ)))
    {n m : ℕ} (hn : 64 ≤ n) (hm : n ≤ m) :
    |u m - u n| ≤ 50 / (n : ℝ) - 50 / (m : ℝ) := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
      have hm0 : 0 < (m : ℝ) := by
        have : 0 < m := by omega
        exact_mod_cast this
      have hid : (50 : ℝ) / ((m : ℝ) * (m + 1 : ℕ)) =
          50 / (m : ℝ) - 50 / (m + 1 : ℕ) := by
        push_cast
        have h1 : (m : ℝ) + 1 ≠ 0 := by positivity
        field_simp [ne_of_gt hm0, h1]; ring
      have hstep := hd m (Nat.le_trans hn hm)
      calc
        |u (m + 1) - u n| = |(u (m + 1) - u m) + (u m - u n)| := by
          congr 1; ring
        _ ≤ |u (m + 1) - u m| + |u m - u n| := abs_add_le _ _
        _ ≤ 50 / (n : ℝ) - 50 / (m + 1 : ℕ) := by linarith only [hstep, ih, hid]

theorem convergence_from_tail (u : ℕ → ℝ)
    (hl : ∀ n : ℕ, 64 ≤ n → (1 / 4 : ℝ) ≤ u n)
    (hu : ∀ n : ℕ, 64 ≤ n → u n ≤ (7 / 4 : ℝ))
    (hd : ∀ n : ℕ, 64 ≤ n →
      |u (n + 1) - u n| ≤ 50 / ((n : ℝ) * (n + 1 : ℕ))) :
    ∃ U : ℝ, Tendsto u atTop (nhds U) ∧ (1 / 4 : ℝ) ≤ U ∧ U ≤ (7 / 4 : ℝ) ∧
      ∀ n : ℕ, 64 ≤ n → |U - u n| ≤ 50 / (n : ℝ) := by
  have hc : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro e he
    obtain ⟨N, hN⟩ := exists_nat_gt (50 / e)
    refine ⟨max 64 N, ?_⟩
    intro m hm n hn
    have oneSide (i j : ℕ) (hi : max 64 N ≤ i) (hij : i ≤ j) :
        |u j - u i| < e := by
      have hi64 : 64 ≤ i := (le_max_left _ _).trans hi
      have hi0 : 0 < (i : ℝ) := by
        have : 0 < i := by omega
        exact_mod_cast this
      have hNi : (N : ℝ) ≤ i := by
        exact_mod_cast (le_max_right 64 N).trans hi
      have hj0 : 0 ≤ 50 / (j : ℝ) := by positivity
      have hs : (50 : ℝ) / (i : ℝ) < e := by
        apply (div_lt_iff₀ hi0).2
        rw [mul_comm e]
        exact (div_lt_iff₀ he).1 (hN.trans_le hNi)
      have hb := tail_distance u hd hi64 hij
      linarith only [hb, hs, hj0]
    rw [Real.dist_eq]
    rcases le_total m n with h | h
    · rw [abs_sub_comm]
      exact oneSide m n hm h
    · exact oneSide n m hn h
  obtain ⟨U, hU⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨U, hU, ge_of_tendsto hU ((eventually_ge_atTop 64).mono hl),
    le_of_tendsto hU ((eventually_ge_atTop 64).mono hu), ?_⟩
  intro n hn
  have ht : Tendsto (fun m : ℕ => |u m - u n|) atTop (nhds |U - u n|) :=
    (hU.sub tendsto_const_nhds).abs
  apply le_of_tendsto ht
  filter_upwards [eventually_ge_atTop n] with m hm
  have hb := tail_distance u hd hn hm
  have hm0 : 0 ≤ 50 / (m : ℝ) := by positivity
  linarith only [hb, hm0]

#print axioms Hanna.convergence_from_tail

end Hanna
