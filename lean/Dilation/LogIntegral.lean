import Dilation.Growth

/-!
Normalize the logarithmic integral at two. Derivative comparisons give its leading
asymptotic without prime input.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

def Li (x : ℝ) := ∫ t in (2:ℝ)..x, 1/log t

lemma continuous_li_density : ContinuousOn (fun t : ℝ => 1/log t) (Set.Ioi 1) := by
  exact continuousOn_const.div (fun _ ht =>
    (Real.continuousAt_log (zero_lt_one.trans ht).ne').continuousWithinAt)
      (fun _ ht => (log_pos ht).ne')

lemma interval_li {x y : ℝ} (hx : 1 < x) (hy : 1 < y) :
    IntervalIntegrable (fun t => 1/log t) volume x y :=
  ContinuousOn.intervalIntegrable (continuous_li_density.mono fun _ h => (lt_min hx hy).trans_le h.1)

lemma Li_pos {x : ℝ} (hx : 2 ≤ x) : 0 ≤ Li x :=
  intervalIntegral.integral_nonneg hx fun t ht => (one_div_pos.mpr
    (log_pos (lt_of_lt_of_le (by norm_num) ht.1))).le

lemma Li_deriv {x : ℝ} (hx : 1 < x) : HasDerivAt Li (1/log x) x :=
  intervalIntegral.integral_hasDerivAt_right (interval_li (by norm_num) hx)
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi continuous_li_density _ hx)
    (continuous_li_density.continuousAt (isOpen_Ioi.mem_nhds hx))

lemma div_log_deriv {x : ℝ} (hx : 1 < x) : HasDerivAt
    (fun t => t/log t) (1/log x - (1/log x)^2) x := by
  have h := (zero_lt_one.trans hx).ne'
  have hl := (log_pos hx).ne'
  convert (hasDerivAt_id' x).div (Real.hasDerivAt_log h) hl using 1
  field_simp

lemma eventual_deriv_lower {f g f' g' : ℝ → ℝ}
    (hd : ∀ᶠ x in atTop, HasDerivAt f (f' x) x ∧ HasDerivAt g (g' x) x ∧ g' x ≤ f' x) :
    ∃ B : ℝ, ∀ᶠ x in atTop, g x ≤ f x + B := by
  obtain ⟨c,hc⟩ := eventually_atTop.mp hd
  have h : ∀ x ∈ Set.Ici c, HasDerivAt (fun x => f x - g x) (f' x - g' x) x :=
    fun x hx => (hc x hx).1.sub (hc x hx).2.1
  have hm := monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x => f' x - g' x) (convex_Ici c)
    (fun _ hx => (h _ hx).continuousAt.continuousWithinAt)
    (fun _ hx => (h _ (interior_subset hx)).hasDerivWithinAt)
    (fun _ hx => sub_nonneg.mpr (hc _ (interior_subset hx)).2.2)
  refine ⟨g c-f c,?_⟩
  filter_upwards [eventually_ge_atTop c] with x hx
  have hz : f c - g c ≤ f x - g x := hm (Set.mem_Ici.mpr le_rfl) hx hx
  linarith

lemma Li_relative {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ x in atTop, |Li x - x/log x| ≤ δ*(x/log x) := by
  have hl : ∃ D, ∀ᶠ x in atTop, x/log x ≤ Li x + D := by
    apply eventual_deriv_lower (f' := fun x => 1/log x) (g' := fun x => 1/log x - (1/log x)^2)
    filter_upwards [eventually_gt_atTop 1] with x hx
    exact ⟨Li_deriv hx,div_log_deriv hx,sub_le_self _ (sq_nonneg _)⟩
  have hu : ∃ B, ∀ᶠ x in atTop, Li x ≤ (1+δ/2)*(x/log x) + B := by
    apply eventual_deriv_lower (g' := fun x => 1/log x)
      (f' := fun x => (1+δ/2)*(1/log x - (1/log x)^2))
    filter_upwards [eventually_gt_atTop 1,
      tendsto_log_atTop.eventually (eventually_ge_atTop ((1+δ/2)/(δ/2)))] with x hx ht
    refine ⟨(div_log_deriv hx).const_mul _,Li_deriv hx,?_⟩
    have hp := log_pos hx
    have hh := (div_le_iff₀ (by positivity : 0 < δ/2)).mp ht
    field_simp
    nlinarith
  obtain ⟨D,hD⟩ := hl
  obtain ⟨B,hB⟩ := hu
  filter_upwards [hD,hB,(div_log_top.const_mul_atTop hd).eventually
    (eventually_ge_atTop D),(div_log_top.const_mul_atTop hd).eventually
    (eventually_ge_atTop (2*B))] with x h₁ h₂ h₃ h₄
  rw [abs_le]
  constructor <;> linarith

end Dilation
