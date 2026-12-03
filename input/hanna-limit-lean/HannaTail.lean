import HannaWeight

open scoped BigOperators

namespace Hanna

private theorem loss_bound {q : ℝ} (hq : 1 ≤ q) {x : ℝ} (hx : 2 ≤ x) :
    0 ≤ 1 / (q * x * (x - 1)) ∧
      1 / (q * x * (x - 1)) ≤ 1 / (x * (x - 1)) ∧
      1 / (x * (x - 1)) ≤ 1 := by
  have hp : 0 < x * (x - 1) := mul_pos (by linarith) (by linarith)
  have hden : x * (x - 1) ≤ q * (x * (x - 1)) := by
    simpa using mul_le_mul_of_nonneg_right hq hp.le
  have hbig : 1 ≤ x * (x - 1) :=
    one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  refine ⟨div_nonneg (by norm_num) ?_, ?_, (div_le_one hp).mpr hbig⟩
  · rw [mul_assoc]
    exact (hp.le.trans hden)
  · rw [mul_assoc]
    exact div_le_div_of_nonneg_left (by norm_num) hp hden

private theorem tl_rat (x c : ℝ) (hx : 1 < x) :
    c / (x * (x - 1)) = c / (x - 1) - c / x := by
  have hx0 : x ≠ 0 := by linarith
  have hx1 : x - 1 ≠ 0 := by linarith
  field_simp [hx0, hx1]
  ring

/-- Upper and lower envelopes and an absolute increment bound for the normalized
Hanna recurrence, after the (j=n-1) endpoint cancellation. -/
theorem tail_from_endpoint (q : ℝ) (v : ℕ → ℝ) (w : ℕ → ℕ → ℝ)
    (hq : 1 ≤ q) (hv2 : v 2 = 1/2)
    (hvnon : ∀ n : ℕ, 1 ≤ n → 0 ≤ v n)
    (hprefix : ∀ n : ℕ, 1 ≤ n → n ≤ 64 → v n ≤ 1)
    (hw : ∀ n j : ℕ, 2 ≤ j → j ≤ n-2 →
      0 ≤ w n j ∧ w n j ≤ (n:ℝ)*(j:ℝ)/(n.choose j:ℝ)^2)
    (hstep : ∀ n : ℕ, 3 ≤ n →
      v n = (1 - 1/(q*(n:ℝ)*((n:ℝ)-1))) * v (n-1) +
        ∑ j ∈ Finset.Icc 2 (n-2), w n j * v j * v (n-j)) :
    (∀ n : ℕ, 64 ≤ n → (1/4:ℝ) ≤ v n) ∧
    (∀ n : ℕ, 64 ≤ n → v n ≤ (7/4:ℝ)) ∧
    (∀ n : ℕ, 64 ≤ n → |v (n+1) - v n| ≤
      50 / ((n:ℝ) * (n+1 : ℕ))) := by
  let R (n : ℕ) : ℝ := ∑ j ∈ Finset.Icc 2 (n-2), w n j * v j * v (n-j)
  have hR0 (n : ℕ) : 0 ≤ R n := by
    unfold R
    apply Finset.sum_nonneg
    intro j hj
    obtain ⟨hla, hhi⟩ := Finset.mem_Icc.mp hj
    exact mul_nonneg (mul_nonneg (hw n j hla hhi).1 (hvnon j (by omega)))
      (hvnon (n-j) (by omega))
  have hRlarge (n : ℕ) (hn : 65 ≤ n) (hprev : ∀ k : ℕ, 1 ≤ k → k < n → v k ≤ 2) :
      R n ≤ 48 / ((n:ℝ)*((n:ℝ)-1)) := by
    have cterm (j : ℕ) (hj : j ∈ Finset.Icc 2 (n-2)) :
        w n j * v j * v (n-j) ≤ 4 * ((n:ℝ)*(j:ℝ)/(n.choose j:ℝ)^2) := by
      obtain ⟨hlo,hup⟩ := Finset.mem_Icc.mp hj
      have h0 := (hw n j hlo hup).1
      have h1 := (hw n j hlo hup).2
      have hwa : 0 ≤ (n:ℝ)*(j:ℝ)/(n.choose j:ℝ)^2 := h0.trans h1
      have hvj := hvnon j (by omega)
      have hvnj := hvnon (n-j) (by omega)
      have h₂ := hprev j (by omega) (by omega)
      have h₃ := hprev (n-j) (by omega) (by omega)
      calc
        _ = w n j * (v j * v (n-j)) := mul_assoc ..
        _ ≤ ((n:ℝ)*(j:ℝ)/(n.choose j:ℝ)^2) * ((2:ℝ)*2) :=
          mul_le_mul h1 (mul_le_mul h₂ h₃ hvnj (by norm_num))
            (mul_nonneg hvj hvnj) hwa
        _ = _ := by ring
    calc
      _ ≤ ∑ j ∈ Finset.Icc 2 (n-2), 4 * ((n:ℝ)*(j:ℝ)/(n.choose j:ℝ)^2) :=
        Finset.sum_le_sum cterm
      _ = 4 * (∑ j ∈ Finset.Icc 2 (n-2), (n:ℝ)*(j:ℝ)/(n.choose j:ℝ)^2) := by
        rw [Finset.mul_sum]
      _ ≤ 4 * (12 / ((n:ℝ)*((n:ℝ)-1))) := mul_le_mul_of_nonneg_left
        (hanna_middle_weight n hn) (by norm_num)
      _ = _ := by ring
  have hhi (n : ℕ) (hn : 1 ≤ n) :
      v n ≤ 2 ∧ (64 ≤ n → v n ≤ 1 + 48 * (1/64 - 1/(n:ℝ))) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases h : n ≤ 64
      · have hn₁ := hprefix n hn h
        refine ⟨hn₁.trans (by norm_num), fun hv => ?_⟩
        have he : n = 64 := le_antisymm h hv
        subst n
        norm_num
        exact hn₁
      · have hbig : 65 ≤ n := by omega
        have hn' : 64 ≤ n-1 := by omega
        have h65 : 65 ≤ (n:ℝ) := by exact_mod_cast hbig
        have ⟨hγ0,hγ1,hγ2⟩ := loss_bound hq (show 2 ≤ (n:ℝ) by linarith)
        have hRn := hRlarge n hbig fun j hj hjn => (ih j hjn hj).1
        have he : v n ≤ v (n-1) + 48/((n:ℝ)*((n:ℝ)-1)) := by
          rw [hstep n (by omega)]
          have ht : (1 - 1/(q*(n:ℝ)*((n:ℝ)-1))) * v (n-1) ≤ v (n-1) := by
            simpa only [one_mul] using mul_le_mul_of_nonneg_right
              (sub_le_self (1:ℝ) hγ0) (hvnon (n-1) (by omega))
          exact add_le_add ht hRn
        have hb := (ih (n-1) (by omega) (by omega)).2 hn'
        rw [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one] at hb
        have hid := tl_rat (n:ℝ) 48 (by linarith)
        have hfull : v n ≤ 1 + 48 * (1/64 - 1/(n:ℝ)) := by
          rw [hid] at he
          simp only [mul_sub, div_eq_mul_inv, mul_assoc, mul_one] at hb he ⊢
          linarith only [hb, he]
        refine ⟨?_, fun _ => hfull⟩
        have : 0 ≤ 1 / (n:ℝ) := by positivity
        linarith
  have hlo (n : ℕ) (hn : 2 ≤ n) : 1/4 + 1/(2*(n:ℝ)) ≤ v n := by
    induction n, hn using Nat.le_induction with
    | base => norm_num [hv2]
    | succ n hn ih =>
      have hx : 2 ≤ (n:ℝ) := by exact_mod_cast hn
      let g : ℝ := 1/(q*((n+1:ℕ):ℝ)*(((n+1:ℕ):ℝ)-1))
      let l : ℝ := 1/4 + 1/(2*(n:ℝ))
      have hx' : (2:ℝ) ≤ (n+1:ℕ) := by push_cast; linarith
      have ⟨hg0,hg1,hg2⟩ := loss_bound hq hx'
      have hgn : 0 ≤ 1 - g := sub_nonneg.mpr (hg1.trans hg2)
      have hl0 : 0 ≤ l := by unfold l; positivity
      have hll : l ≤ 1/2 := by
        have hInv : 1/(2*(n:ℝ)) ≤ 1/4 := by
          apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
          linarith
        unfold l
        linarith
      have hsub : g * l ≤ 1 / (2*((n+1:ℕ):ℝ)*n) := by
        calc
          _ ≤ (1/(((n+1:ℕ):ℝ)*(((n+1:ℕ):ℝ)-1))) * (1/2) :=
            mul_le_mul hg1 hll hl0 (div_nonneg (by norm_num)
              (mul_nonneg (by linarith) (by linarith)))
          _ = _ := by
            push_cast
            have hh : (n:ℝ)+1-1 = (n:ℝ) := by ring
            rw [hh]
            have hr : (n:ℝ) ≠ 0 := by linarith
            have hp : (n:ℝ)+1 ≠ 0 := by linarith
            field_simp [hr, hp]
            ring
      have htel : l - 1 / (2 * ((n+1:ℕ):ℝ) * n) = 1/4 + 1/(2*((n+1:ℕ):ℝ)) := by
        unfold l
        push_cast
        have hr : (n:ℝ) ≠ 0 := by linarith
        have hp : (n:ℝ)+1 ≠ 0 := by linarith
        field_simp [hr, hp]
        ring
      calc
        _ = l - 1/(2*((n+1:ℕ):ℝ)*n) := htel.symm
        _ ≤ (1-g)*l := by rw [sub_mul, one_mul]; linarith
        _ ≤ (1-g)*v n := mul_le_mul_of_nonneg_left ih hgn
        _ ≤ v (n+1) := by
          rw [hstep (n+1) (by omega), Nat.add_sub_cancel]
          change (1-g)*v n ≤ (1-g)*v n + R (n+1)
          exact le_add_of_nonneg_right (hR0 _)
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    have hl := hlo n (by omega)
    have : 0 ≤ 1/(2*(n:ℝ)) := by positivity
    linarith
  · intro n hn
    have hu := (hhi n (by omega)).2 hn
    have : 0 ≤ 1/(n:ℝ) := by positivity
    linarith
  · intro n hn
    have hx : 2 ≤ ((n+1:ℕ):ℝ) := by exact_mod_cast (show 2 ≤ n+1 by omega)
    have ⟨hg0,hg1,hg2⟩ := loss_bound hq hx
    let g : ℝ := 1/(q*((n+1:ℕ):ℝ)*(((n+1:ℕ):ℝ)-1))
    have hcast : (((n+1:ℕ):ℝ)-1) = (n:ℝ) := by push_cast; ring
    have ht : 0 ≤ g * v n := mul_nonneg hg0 (hvnon n (by omega))
    have hp : g * v n ≤ 2/((n:ℝ)*(n+1:ℕ)) := by
      calc
        _ ≤ (1/(((n+1:ℕ):ℝ)*(((n+1:ℕ):ℝ)-1)))*2 :=
          mul_le_mul hg1 (hhi n (by omega)).1 (hvnon n (by omega))
            (div_nonneg (by norm_num) (mul_nonneg (by linarith) (by linarith)))
        _ = _ := by rw [hcast]; ring
    have hr := hRlarge (n+1) (by omega) (fun j h1 _ => (hhi j h1).1)
    rw [hcast, mul_comm ((n+1:ℕ):ℝ)] at hr
    have hRnon := hR0 (n+1)
    rw [hstep (n+1) (by omega), Nat.add_sub_cancel]
    change |(1-g)*v n + R (n+1) - v n| ≤ _
    rw [abs_le, sub_mul, one_mul]
    have hh : (2:ℝ) / ((n:ℝ)*(n+1:ℕ)) ≤ 50 / ((n:ℝ)*(n+1:ℕ)) :=
      div_le_div_of_nonneg_right (by norm_num) (by positivity)
    have hh' : (48:ℝ) / ((n:ℝ)*(n+1:ℕ)) ≤ 50 / ((n:ℝ)*(n+1:ℕ)) :=
      div_le_div_of_nonneg_right (by norm_num) (by positivity)
    constructor <;> linarith only [hp, hr, ht, hRnon, hh, hh']

#print axioms tail_from_endpoint

end Hanna
