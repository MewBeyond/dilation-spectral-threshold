import Dilation.Layers

/-!
The layer inequality gives convexity of the logarithm of a times H and a strictly
positive derivative for the sign test.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

def hLog (a : ℝ) := log (H a)

def Phi (a : ℝ) := 1 + (1+a)*meanLog a - log (a*(1+a)*H a)

variable {a : ℝ}

lemma hLog_deriv (ha : a ∈ Set.Ioo (0:ℝ) 1) :
    HasDerivAt hLog (meanLog a) a := (H_deriv ha).log (H_pos ha).ne'

lemma hLog_deriv₂ (ha : a ∈ Set.Ioo (0:ℝ) 1) :
    HasDerivAt (deriv hLog) (varLog a) a := by
  refine (meanLog_deriv ha).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ha] with x hx
  exact (hLog_deriv hx).deriv

lemma mulH_deriv (ha : a ∈ Set.Ioo (0:ℝ) 1) :
    HasDerivAt (fun x => log (x * H x)) (meanLog a + a⁻¹) a := by
  have ha0 := ha.1
  have hh := H_pos ha
  convert ((hasDerivAt_id' a).mul (H_deriv ha)).log (mul_pos ha0 hh).ne' using 1
  simp only [Pi.mul_apply, meanLog]
  field_simp
  ring

lemma layer_deriv (ha : a ∈ Set.Ioo (0:ℝ) 1) :
    HasDerivAt (fun x => meanLog x + x⁻¹) (varLog a - 1/a^2) a := by
  simpa only [neg_div,sub_eq_add_neg] using
    (meanLog_deriv ha).add ((hasDerivAt_id' a).fun_inv ha.1.ne')

lemma layer_increasing : MonotoneOn (fun x => meanLog x + x⁻¹) (Set.Ioo (0:ℝ) 1) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioo _ _)
    (fun _ h => (layer_deriv h).continuousAt.continuousWithinAt)
    (f' := fun x => varLog x - 1/x^2)
    (fun _ h => (layer_deriv (interior_subset h)).hasDerivWithinAt)
    (fun _ h => sub_nonneg.mpr (curvature (interior_subset h)))

theorem layer_convex : ConvexOn ℝ (Set.Ioo 0 1) (fun x => log (x * H x)) := by
  refine MonotoneOn.convexOn_of_deriv (convex_Ioo _ _)
    (fun _ h => (mulH_deriv h).continuousAt.continuousWithinAt)
    (fun _ h => (mulH_deriv (interior_subset h)).differentiableAt.differentiableWithinAt) ?_
  rw [interior_Ioo]
  intro x hx y hy h
  rw [(mulH_deriv hx).deriv,(mulH_deriv hy).deriv]
  exact layer_increasing hx hy h

lemma hLog_convex : ConvexOn ℝ (Set.Ioo 0 1) hLog := by
  refine convexOn_of_deriv2_nonneg (convex_Ioo _ _)
    (fun _ h => (hLog_deriv h).continuousAt.continuousWithinAt)
    (fun _ h => (hLog_deriv (interior_subset h)).differentiableAt.differentiableWithinAt)
    (fun _ h => (hLog_deriv₂ (interior_subset h)).differentiableAt.differentiableWithinAt) ?_
  intro x hx
  rw [Function.iterate_succ_apply',Function.iterate_one,(hLog_deriv₂ (interior_subset hx)).deriv]
  exact (by positivity : (0:ℝ) ≤ 1/x^2).trans (curvature (interior_subset hx))

lemma Phi_deriv (ha : a ∈ Set.Ioo (0:ℝ) 1) :
    HasDerivAt Phi ((1+a)*varLog a - a⁻¹ - (1+a)⁻¹) a := by
  have h := ha.1
  have hh := H_pos ha
  have hq := (hasDerivAt_id' a).const_add 1
  have he := ((hasDerivAt_id' a).mul hq).mul (H_deriv ha)
  convert ((hq.mul (meanLog_deriv ha)).const_add 1).sub
    (he.log (by dsimp; positivity)) using 1
  simp only [Pi.mul_apply, meanLog]
  field_simp
  ring

theorem Phi_strict : StrictMonoOn Phi (Set.Ioo (0:ℝ) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    (fun _ h => (Phi_deriv h).continuousAt.continuousWithinAt) ?_
  intro a ha
  apply interior_subset at ha
  rw [(Phi_deriv ha).deriv]
  have h := ha.1
  have h' := ha.2
  have hq : 0 < 1+a := by positivity
  have : 0 < (1+a)*(1/a^2) - a⁻¹ - (1+a)⁻¹ := by
    field_simp
    nlinarith
  linarith [mul_le_mul_of_nonneg_left (curvature ha) hq.le]

end Dilation
