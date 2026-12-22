import Dilation.Convexity

/-!
Endpoint tests by inequalities alone give existence of the crossing independently of any
numerical enclosure.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

lemma half_in : (1/2:ℝ) ∈ Set.Ioo (0:ℝ) 1 := by constructor <;> norm_num

lemma Phi_left : ∃ x ∈ Set.Ioo (0:ℝ) (1/2), Phi x < 0 := by
  let M := |meanLog (1/2)| + |log (1/2)| + 5
  have hm : 2 < M := by unfold M; linarith [abs_nonneg (meanLog (1/2)), abs_nonneg (log (1/2))]
  have hp : 0 < M := by linarith
  let x := M⁻¹
  have hx : 0 < x := inv_pos.mpr hp
  have hu : x < 1/2 := by rw [show x = 1/M by simp [x]]; gcongr
  refine ⟨x,⟨hx,hu⟩,?_⟩
  have ha : x ∈ Set.Ioo (0:ℝ) 1 := ⟨hx,by linarith⟩
  have h := layer_increasing ha half_in hu.le
  change meanLog x + (M⁻¹)⁻¹ ≤ _ at h
  rw [inv_inv] at h
  norm_num at h
  have Hx : 1 / 2 ≤ x*(1+x)*H x := by
    have h₁ := (div_le_iff₀ hx).mp (H_left ha)
    nlinarith [mul_nonneg (sq_nonneg x) (H_pos ha).le]
  have hμ : meanLog x ≤ -|log (1/2)| - 3 := by
    unfold M at h
    linarith [le_abs_self (meanLog (1/2))]
  unfold Phi
  nlinarith [log_le_log (by norm_num) Hx, abs_nonneg (log (1/2)),neg_le_abs (log (1/2))]

lemma Phi_right : ∃ x ∈ Set.Ioo (1/2:ℝ) 1, 0 < Phi x := by
  let M := 2*|hLog (1/2)|+1
  let B := 2*exp M+3
  have hb : 2 < B := by unfold B; linarith [exp_pos M]
  have hp : 0 < B := by linarith
  let x := 1-B⁻¹
  have hx : 1/2 < x := by
    have : 1/B < 1/2 := by gcongr
    unfold x
    rw [← one_div]
    linarith
  have hu : x < 1 := sub_lt_self _ (inv_pos.mpr hp)
  have hx' : 0 < x := by linarith
  have ha : x ∈ Set.Ioo (0:ℝ) 1 := ⟨hx',hu⟩
  refine ⟨x,⟨hx,hu⟩,?_⟩
  have hz := H_right ha
  rw [show 1-x = B⁻¹ by unfold x;ring, one_div,inv_inv] at hz
  have hh : M < hLog x := by
    refine (lt_log_iff_exp_lt (H_pos ha)).mpr ?_
    unfold B at hz
    linarith
  have hc := hLog_convex.slope_le_of_hasDerivAt half_in ha hx (hLog_deriv ha)
  rw [slope_def_field,div_le_iff₀ (by linarith : 0 < x-1/2)] at hc
  unfold M at hh
  have hμ : 0 < meanLog x := pos_of_mul_pos_left
    ((show 0 < hLog x - hLog (1/2) by linarith [le_abs_self (hLog (1/2)), abs_nonneg (hLog (1/2))]).trans_le hc) (by linarith)
  have hl : log (x*(1+x)) ≤ 1 := (log_le_sub_one_of_pos (by positivity)).trans (by nlinarith)
  rw [Phi,log_mul (by positivity) (H_pos ha).ne']
  change 0 < 1+(1+x)*meanLog x - (log (x*(1+x)) + hLog x)
  nlinarith [le_abs_self (hLog (1/2))]

theorem unique_crossing :
    ∃! a : ℝ, a ∈ Set.Ioo (0:ℝ) 1 ∧ Phi a = 0 := by
  obtain ⟨x,hx,hx'⟩ := Phi_left
  obtain ⟨y,hy,hy'⟩ := Phi_right
  have hxy := (hx.2.trans hy.1).le
  have hs := (Set.Icc_subset_Ioo_iff hxy).mpr ⟨hx.1,hy.2⟩
  obtain ⟨a,h,h'⟩ := intermediate_value_Icc hxy (f := Phi)
    (fun _ h => (Phi_deriv (hs h)).continuousAt.continuousWithinAt)
    (show (0:ℝ) ∈ Set.Icc (Phi x) (Phi y) from ⟨hx'.le,hy'.le⟩)
  exact ⟨a,⟨hs h,h'⟩,fun b hb => Phi_strict.injOn hb.1 (hs h) (hb.2.trans h'.symm)⟩

def a₀ := unique_crossing.exists.choose
def s₀ := 1/(1+a₀)
def q (s : ℝ) := 1/s
def alpha (s : ℝ) := q s - 1

lemma a₀_mem : a₀ ∈ Set.Ioo (0:ℝ) 1 := unique_crossing.exists.choose_spec.1
lemma Phi_zero : Phi a₀ = 0 := unique_crossing.exists.choose_spec.2

lemma s₀_range : RangeOK s₀ := by
  obtain ⟨h₁,h₂⟩ := a₀_mem
  unfold s₀
  constructor
  · gcongr; linarith
  · rw [div_lt_one (by positivity)]
    linarith

variable {s : ℝ}

lemma RangeOK.q_pos (hs : RangeOK s) : 0 < q s := one_div_pos.mpr hs.pos
lemma RangeOK.q_lb (hs : RangeOK s) : 1 < q s :=
  (one_lt_div hs.pos).mpr hs.upper
lemma RangeOK.q_ub (hs : RangeOK s) : q s < 2 :=
  (div_lt_iff₀ hs.pos).mpr (by linarith [hs.lower])

lemma RangeOK.a_mem (hs : RangeOK s) : alpha s ∈ Set.Ioo (0:ℝ) 1 :=
  ⟨sub_pos.mpr hs.q_lb, sub_lt_iff_lt_add.mpr (by linarith [hs.q_ub])⟩

lemma RangeOK.a_pos (hs : RangeOK s) : 0 < alpha s := hs.a_mem.1

lemma RangeOK.sq_eq (hs : RangeOK s) : s * q s = 1 := by
  unfold q
  exact mul_one_div_cancel hs.pos.ne'

lemma RangeOK.sa_eq (hs : RangeOK s) : s * alpha s = 1-s := by
  rw [alpha,mul_sub,hs.sq_eq,mul_one]

lemma q_eq (s : ℝ) : 1 + alpha s = q s := by unfold alpha; ring

lemma alpha_anti : StrictAntiOn alpha (Set.Ioi (0:ℝ)) := by
  intro x hx y _ hxy
  exact sub_lt_sub_right (one_div_lt_one_div_of_lt hx hxy) _

lemma alpha_s₀ : alpha s₀ = a₀ := by
  unfold alpha q s₀
  rw [one_div_one_div]
  ring

lemma Phi_sign_lt (hs : RangeOK s) (h : s < s₀) : 0 < Phi (alpha s) := by
  rw [← Phi_zero]
  refine Phi_strict a₀_mem hs.a_mem ?_
  rwa [← alpha_s₀,alpha_anti.lt_iff_gt s₀_range.pos hs.pos]

lemma Phi_sign_gt (hs : RangeOK s) (h : s₀ < s) : Phi (alpha s) < 0 := by
  rw [← Phi_zero]
  refine Phi_strict hs.a_mem a₀_mem ?_
  rw [← alpha_s₀]
  exact alpha_anti s₀_range.pos hs.pos h

end Dilation
