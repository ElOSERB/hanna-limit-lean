import HannaRecurrence

namespace Hanna
open Finset

/-- The two endpoint weights cancel their terms of order 1/n. -/
theorem u_endpoint {q : ℝ} {a : ℕ → ℝ} (h : Source q a) {n : ℕ}
    (hn : 3 ≤ n) :
    u q a n =
        (1 - 1 / (q * (n : ℝ) * ((n : ℝ) - 1))) * u q a (n - 1)
        + ∑ j ∈ Icc 2 (n - 2), weight q n j * u q a j * u q a (n - j) := by
  have hq : q ≠ 0 := by linarith [h.one_le_q]
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have hchoose : n.choose (n - 1) = n := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    simp
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 :=
    by simpa only [Nat.cast_one] using (Nat.cast_sub (R := ℝ) (show 1 ≤ n by omega))
  have hlast :
      weight q n (n - 1) = (1 - 1 / (q * (n : ℝ) * ((n : ℝ) - 1))) -
        1 / (n : ℝ) := by
    unfold weight
    rw [hchoose, hcast]
    field_simp [hq, hn0, hn1]
    ring
  have hs : Icc 2 (n - 1) = insert (n - 1) (Icc 2 (n - 2)) := by
    ext j
    simp only [mem_Icc, mem_insert]
    omega
  have hnot : n - 1 ∉ Icc 2 (n - 2) := by
    simp only [mem_Icc]; omega
  rw [u_step h (by omega), hs, sum_insert hnot, show n - (n - 1) = 1 by omega,
    u_one h, hlast]
  ring

#print axioms Hanna.u_endpoint
end Hanna
