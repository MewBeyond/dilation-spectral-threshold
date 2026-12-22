import Dilation.Tails

/-!
Pass through the nonlinear change of variable, integrate the uniform cubic error and
bound both tails.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

lemma transfer_error {f g g' h w : ℝ → ℝ} {p r D : ℝ} (hpr : p ≤ r)
    (hf : ContinuousOn f (Set.Icc p r)) (hh : Continuous h)
    (hw : Continuous w) (hj : Integrable w) (hn : ∀ x, 0 ≤ w x)
    (hg : ∀ x ∈ Set.Icc p r, HasDerivAt g (g' x) x)
    (hc : ContinuousOn g' (Set.Icc p r)) (hp : ∀ x ∈ Set.Icc p r, 0 ≤ g' x) (hd : 0 ≤ D)
    (he : ∀ x ∈ Set.Icc p r, |f x - h (g x) * g' x| ≤ D*w (g x)*g' x) :
    |(∫ x in p..r, f x) - ∫ u in g p..g r, h u| ≤ D*∫ u, w u := by
  have hy : g p ≤ g r := by
    have hm := monotoneOn_of_hasDerivWithinAt_nonneg (f' := g') (convex_Icc p r)
      (fun _ hx => (hg _ hx).continuousAt.continuousWithinAt)
      (fun _ hx => (hg _ (interior_subset hx)).hasDerivWithinAt) fun _ hx =>
        hp _ (interior_subset hx)
    exact hm ⟨le_rfl,hpr⟩ ⟨hpr,le_rfl⟩ hpr
  have ha : ContinuousOn g (Set.Icc p r) :=
    fun _ hx => (hg _ hx).continuousAt.continuousWithinAt
  have hs := Set.uIcc_of_le hpr
  rw [← hs] at hf hg ha hc
  rw [← intervalIntegral.integral_comp_mul_deriv hg hc hh,
    ← intervalIntegral.integral_sub hf.intervalIntegrable
      ((hh.comp_continuousOn ha).mul hc).intervalIntegrable]
  refine (intervalIntegral.abs_integral_le_integral_abs hpr).trans ?_
  calc
    _ ≤ ∫ x in p..r, ((fun u => D*w u) ∘ g) x * g' x :=
      intervalIntegral.integral_mono_on hpr
        (hf.intervalIntegrable.sub ((hh.comp_continuousOn ha).mul hc).intervalIntegrable).abs
        ((((continuous_const.mul hw).comp_continuousOn ha).mul hc).intervalIntegrable) he
    _ ≤ _ := by
      rw [intervalIntegral.integral_comp_mul_deriv hg hc (continuous_const.mul hw),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hy]
      exact mul_le_mul_of_nonneg_left (setIntegral_le_integral hj (ae_of_all _ hn)) hd

def logKernel (s b l z : ℝ) :=
  exp ((1-s)*z) * F (exp (l+s*z)*(1+z/b)) / (1+z/b)

variable {e s b l z : ℝ}

lemma shift_positive (hb : 0 < b) (hz : 0 < b+z) : 0 < 1+z/b := by
  rw [show 1+z/b=(b+z)/b by field_simp]
  exact div_pos hz hb

lemma logKernel_cont (he : Narrow e) (hb : 0 < b) (s l : ℝ) :
    ContinuousOn (logKernel s b l) (band e b) := by
  have hv : ∀ z ∈ band e b, 0 < 1+z/b := fun z h => shift_positive hb (he.band_pos hb h)
  have hf := F_cont.comp (f := fun z => exp (l+s*z)*(1+z/b))
    (by fun_prop : ContinuousOn _ (band e b))
    (show Set.MapsTo _ (band e b) (Set.Ioi (0:ℝ)) from fun z h => mul_pos (exp_pos _) (hv z h))
  exact (ContinuousOn.mul (by fun_prop : ContinuousOn (fun z => exp ((1-s)*z)) _) hf).div
    (by fun_prop : ContinuousOn (fun z => 1+z/b) _) (fun z h => (hv z h).ne')

lemma logKernel_eq (hs : RangeOK s) (hb : 0 < b) (hz : 0 < b+z) (l : ℝ) :
    logKernel s b l z = densityRatio s b z * density s l (U s b z) * jacobianU s b z := by
  have hp := shift_positive hb hz
  have hu : 0 < jacobianU s b z := zero_lt_one.trans_le (jacobianU_ge hs hz)
  have hx : l+s*U s b z = l+s*z + log (1+z/b) := by
    unfold U
    linear_combination log (1+z/b)*hs.sq_eq
  have hy : -q s*log (1+z/b) + (1-s)*U s b z = (1-s)*z - log (1+z/b) := by
    unfold U
    linear_combination -log (1+z/b)*hs.sq_eq
  rw [logKernel,densityRatio,density,hx,exp_add (l+s*z),exp_log hp]
  rw [div_mul_eq_mul_div,div_mul_cancel₀ _ hu.ne',← mul_assoc,← exp_add,hy,exp_sub,exp_log hp]
  ring

def mainIntegral (s e b l : ℝ) := ∫ z in -(e*b)..(e*b), logKernel s b l z
def intError (s e : ℝ) := (2*warpBound s + 20/e^3) * major s

lemma intError_nn (s : ℝ) (he : Narrow e) : 0 ≤ intError s e := by
  have := warpBound_nn s
  have := major_nn s
  have := he.pos
  unfold intError
  positivity

theorem integral_cubic (hs : RangeOK s) (he : Narrow e) (hb : 10 ≤ b)
    (hl : l ∈ prices s) :
    |mainIntegral s e b l - (model s (1/b) l - exp l)| ≤ intError s e/b^3 := by
  have hp : 0 < b := by linarith
  have hc : ContinuousOn (jacobianU s b) (band e b) :=
    continuousOn_const.add (continuousOn_const.div
      (by fun_prop : ContinuousOn (fun z => b+z) _) (fun _ h => (he.band_pos hp h).ne'))
  have hw : Continuous (fun u => weight s b u * density s l u) := by
    unfold weight pLin pQuad
    fun_prop
  have hn := warpBound_nn s
  have hd : 0 ≤ 2*warpBound s/b^3 := by positivity
  have h := transfer_error (he.endpoint hp) (logKernel_cont he hp s l) hw
    (envelope_cont s) (envelope_integrable hs) (envelope_nn s)
    (fun _ hz => U_deriv s hp (he.band_pos hp hz)) hc
    (fun _ hz => le_trans zero_le_one (jacobianU_ge hs (he.band_pos hp hz))) hd
  have h₁ : |mainIntegral s e b l -
      ∫ u in U s b (-(e*b))..U s b (e*b), weight s b u * density s l u| ≤
      2*warpBound s/b^3*major s := by
    apply h
    intro z hz
    have hz' := he.band_pos hp hz
    have hu := zero_le_one.trans (jacobianU_ge hs hz')
    have hi := (density_pos s l (U s b z)).le
    rw [logKernel_eq hs hp hz',← sub_mul,← sub_mul, abs_mul,abs_mul,
      abs_of_nonneg hu,abs_of_nonneg hi]
    refine mul_le_mul_of_nonneg_right ?_ hu
    have H := mul_le_mul_of_nonneg_right (densityRatio_bound hs hb (he.in_band hp hz)) hi
    rw [mul_assoc] at H
    exact H.trans (mul_le_mul_of_nonneg_left (density_envelope hl _) hd)
  exact (abs_sub_le _ _ _).trans ((add_le_add h₁
    (weight_tail_bound hs hl he (by linarith))).trans_eq (by unfold intError;ring))

end Dilation
