import Dilation.DualEstimate

/-!
Limits of the two finite objectives and the strict price gaps that keep their minimizers
away from the endpoints.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

lemma Precision.zero {n : ℕ} (h : Precision n) : Precision 0 := by
  intro δ hd
  filter_upwards [h δ hd,tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with x hx hl
  rw [pow_zero,mul_one]
  exact (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hl)).trans hx

lemma cube_vanish (c : ℝ) : Tendsto (fun b => c/b^3) atTop (𝓝 (0:ℝ)) :=
  (tendsto_pow_atTop (by decide : 3 ≠ 0)).const_div_atTop _

lemma inv_vanish : Tendsto (fun b : ℝ => 1/b) atTop (𝓝 0) :=
  one_over_top.mono_right nhdsWithin_le_nhds

lemma model_tends (s l : ℝ) :
    Tendsto (fun b : ℝ => model s (1/b) l) atTop (𝓝 (mainTerm s l)) := by
  have h : Continuous (fun t => model s t l) := by unfold model;fun_prop
  rw [← model_zero]
  exact (h.tendsto 0).comp inv_vanish

lemma optimum_tends (s : ℝ) :
    Tendsto (fun b : ℝ => optimum s (1/b)) atTop (𝓝 (C s)) := by
  rw [← optimum_zero]
  exact (optimum_cont s).continuousAt.tendsto.comp inv_vanish

variable {s e b l : ℝ}

lemma proxy_tends (hs : RangeOK s) (he : Narrow e) (h : Precision 0) (hl : l ∈ prices s) :
    Tendsto (fun b => proxy s e b l) atTop (𝓝 (mainTerm s l)) := by
  refine Metric.tendsto_nhds.mpr fun δ hd => ?_
  have hh : 0 < δ/3 := by positivity
  filter_upwards [proxy_estimate hs he h hh,
    (cube_vanish (intError s e)).eventually (gt_mem_nhds hh),
    Metric.tendsto_nhds.mp (model_tends s l) (δ/3) hh] with b hp hi hm
  have hv := hp l hl
  rw [pow_zero,div_one] at hv
  rw [Real.dist_eq] at hm ⊢
  exact lt_of_le_of_lt (abs_sub_le _ (model s (1/b) l) _) (by linarith)

lemma need_tends (hs : RangeOK s) (he : Narrow e) (h : Precision 0) (hl : l ∈ prices s) :
    Tendsto (fun b => need s e b l/tau s b) atTop (𝓝 (mainTerm s l)) := by
  have hu := proxy_tends hs he h hl
  have hv := hu.sub (cube_vanish 2)
  rw [sub_zero] at hv
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hv hu
  · filter_upwards [need_ge hs he, eventually_gt_atTop 0] with b H hb
    rw [le_div_iff₀ (tau_pos s hb),mul_comm]
    exact (H l hl).1
  · filter_upwards [need_ge hs he, eventually_gt_atTop 0] with b H hb
    rw [div_le_iff₀ (tau_pos s hb),mul_comm]
    exact (H l hl).2

lemma need_gap (hs : RangeOK s) (he : Narrow e) (h : Precision 0)
    (hl : l ∈ prices s) (hne : l ≠ ell s) :
    ∀ᶠ b in atTop, need s e b (ell s) < need s e b l := by
  have H := (need_tends hs he h (centre_price s)).eventually_lt
    (need_tends hs he h hl) (strict_main hs hne)
  filter_upwards [H,eventually_gt_atTop 0] with b hb hp
  exact (div_lt_div_iff_of_pos_right (tau_pos _ hp)).mp hb

lemma prices_interval (s b : ℝ) :
    Set.Icc (priceRate s b (ell s-1)) (priceRate s b (ell s+1)) ⊆ priceRate s b '' prices s :=
  intermediate_value_Icc (by linarith) (by unfold priceRate; fun_prop)

end Dilation
