import Dilation.CopyScales
import Dilation.Supply
import Dilation.Fee

/-!
Below the critical price the extra log-index cost of prime copies fits within the strict
gap.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

variable {s u K a η : ℝ}

lemma copy_room (h : K < C s) (hK : 0 ≤ K) :
    ∃ δ u, 0 < δ ∧ 0 < u ∧ K*(1+u) < C s - δ := by
  let δ := (C s-K)/2
  have hd : 0 < δ := by unfold δ;linarith
  let u := δ/(1+K)
  have hu : 0 < u := by unfold u;positivity
  have hr : u*(1+K) = δ := div_mul_cancel₀ _ (by positivity)
  refine ⟨δ,u,hd,hu,?_⟩
  have hh : C s = K + 2*δ := by unfold δ;ring
  nlinarith

lemma copy_price (hs : RangeOK s) (hK : 0 ≤ K) (hu : 0 < u)
    (ha : K*(1+u)<a) (hη : 0 < η) :
    ∀ᶠ b in atTop, exp (K*tau s (b+log (1+u))) ≤ η * (exp (tau s b*a)/4) := by
  have he : 0 < a-K*(1+u) := by linarith
  have h' : 0 < 1+u := by positivity
  filter_upwards [eventually_gt_atTop 0,
    ((exp_linear_top he).comp (tau_top hs)).eventually
      (eventually_ge_atTop (4/η))] with b hb h
  have ht := tau_pos s hb
  have hd : (1+u)^(1-s) ≤ 1+u :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ 1+u)
      (show 1-s ≤ 1 by linarith [hs.pos])).trans_eq (rpow_one _)
  have hf : b/(b+log (1+u)) ≤ 1 :=
    by
      have hl := log_nonneg (by linarith : 1 ≤ 1+u)
      exact (div_le_one (by linarith)).mpr (by linarith)
  have hm : tau s (b+log (1+u)) ≤ tau s b * (1+u) := by
    rw [tau_add s hb h']
    exact (mul_le_of_le_one_right (by positivity) hf).trans
      (mul_le_mul_of_nonneg_left hd ht.le)
  refine (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hm hK)).trans ?_
  change 4/η ≤ exp ((a-K*(1+u))*tau s b) at h
  rw [show (a-K*(1+u))*tau s b = tau s b*a - K*(tau s b*(1+u)) by ring,
    exp_sub,div_le_div_iff₀ hη (exp_pos _)] at h
  linarith

lemma copy_high (hs : RangeOK s) (ha : 0 < a) (R : Residue) (hη : 0 < η) :
    ∀ᶠ b in atTop, ∀ E : ℝ, exp (tau s b*a) ≤ E →
      4 ≤ E ∧ 2 ≤ R.size * (E/4) ∧ 1 ≤ tolerance R η * (E/4) := by
  have ht : Tendsto (fun b => exp (tau s b*a)) atTop atTop :=
    tendsto_exp_atTop.comp ((tau_top hs).atTop_mul_const ha)
  filter_upwards [ht.eventually (eventually_ge_atTop 4),
    ht.eventually (eventually_ge_atTop (8/R.size)),
    ht.eventually (eventually_ge_atTop (4/tolerance R η))] with b h₁ h₂ h₃ E hE
  exact ⟨h₁.trans hE,by linarith [(div_le_iff₀ R.size_pos).mp (h₂.trans hE)],
    by linarith [(div_le_iff₀ (tolerance_pos R hη)).mp (h₃.trans hE)]⟩

end Dilation
