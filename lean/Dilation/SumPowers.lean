import Dilation.KernelForm

/-!
Integral comparison for finite sums of prime weights after dropping the primality
restriction.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

variable {l n : ℕ} {s x : ℝ} {S : Finset ℕ}

lemma discrete_integral (hs : 0 ≤ s) (hl : 0 < l) (h : l ≤ n)
    (hS : ∀ i ∈ S, l < i ∧ i ≤ n) :
    ∑ i ∈ S, decay s i ≤ ∫ t in (l : ℝ)..n, t^(-s) := by
  have ha : AntitoneOn (fun t : ℝ => t^(-s)) (Set.Icc (l:ℝ) n) := by
    intro u hu v _ huv
    have hp := (Nat.cast_pos.mpr hl).trans_le hu.1
    dsimp only
    rw [← decay_eq hp,← decay_eq (hp.trans_le huv)]
    exact decay_anti hs hp huv
  refine le_trans ?_ (ha.sum_le_integral_Ico h)
  let g := fun i : ℕ => ((i+1 : ℕ) : ℝ)^(-s)
  have hu : S.image (fun i => i-1) ⊆ Finset.Ico l n := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    rw [Finset.mem_Ico]
    have := hS j hj
    omega
  have he : ∑ i ∈ S, decay s i = ∑ j ∈ S.image (fun i => i-1), g j := by
    rw [sum_image]
    · refine sum_congr rfl fun i hi => ?_
      have hp := (hl.trans (hS i hi).1)
      unfold g
      rw [Nat.sub_add_cancel hp,decay_eq (Nat.cast_pos.mpr hp)]
    · intro i hi j hj he
      have := hS i hi
      have := hS j hj
      dsimp only at he
      omega
  rw [he]
  exact sum_le_sum_of_subset_of_nonneg hu fun i _ _ => by unfold g; positivity

lemma head_decay (hs : 0 < s) (hu : s < 1) (hx : 1 ≤ x)
    (h : ∀ n ∈ S, 1 < n ∧ (n:ℝ) ≤ x) :
    ∑ n ∈ S, decay s n ≤ exp ((1-s)*log x)/(1-s) := by
  have hp := zero_lt_one.trans_le hx
  have hl : 1 ≤ ⌊x⌋₊ := (Nat.le_floor_iff hp.le).mpr (by simpa using hx)
  have hg := sub_pos.mpr hu
  refine (discrete_integral hs.le (l := 1) (by decide) hl
    (fun n hn => ⟨(h n hn).1,(Nat.le_floor_iff hp.le).mpr (h n hn).2⟩)).trans ?_
  rw [integral_rpow (Or.inl (by linarith : -1 < -s)),neg_add_eq_sub,
    Nat.cast_one,Real.one_rpow, mul_comm (1-s),← Real.rpow_def_of_pos hp]
  exact div_le_div_of_nonneg_right (le_trans (sub_le_self _ zero_le_one)
    (Real.rpow_le_rpow (by positivity) (Nat.floor_le hp.le) hg.le)) hg.le

lemma tail_decay (hs : 1 < s) (hx : 1 ≤ x)
    (h : ∀ i ∈ S, x < (i:ℝ)) :
    ∑ i ∈ S, decay s i ≤ decay (s-1) (x/2)/(s-1) := by
  let l := ⌊x⌋₊
  have hp := zero_lt_one.trans_le hx
  have hl : 0 < l := (Nat.le_floor_iff hp.le (n := 1)).mpr (by simpa using hx)
  have hlt : (0:ℝ) < l := Nat.cast_pos.mpr hl
  let n := l + S.sup id
  have hn : l ≤ n := Nat.le_add_right _ _
  have hS : ∀ i ∈ S, l < i ∧ i ≤ n := by
    intro i hi
    exact ⟨Nat.floor_lt hp.le |>.mpr (h i hi),
      le_trans (le_sup (f := id) hi) (Nat.le_add_left _ _)⟩
  refine (discrete_integral (zero_lt_one.trans hs).le hl hn hS).trans ?_
  have ha : -s < -1 := by linarith
  rw [intervalIntegral.integral_of_le (Nat.cast_le.mpr hn)]
  calc
    _ ≤ ∫ t in Set.Ioi (l:ℝ), t^(-s) := by
      refine setIntegral_mono_set (integrableOn_Ioi_rpow_of_lt ha hlt) ?_
        (ae_of_all _ fun _ h => h.1)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact Real.rpow_nonneg (hlt.trans ht).le _
    _ ≤ _ := by
      rw [integral_Ioi_rpow_of_lt ha hlt,
        show -s+1 = -(s-1) by ring,neg_div_neg_eq,← decay_eq hlt]
      apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr hs.le)
      apply decay_anti (sub_nonneg.mpr hs.le) (by positivity)
      have h₁ : (1:ℝ) ≤ l := by exact_mod_cast hl
      have h₂ : x < (l:ℝ)+1 := Nat.lt_floor_add_one x
      linarith

end Dilation
