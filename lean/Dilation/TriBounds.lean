import Dilation.Retreat

/-!
Compare the logarithm of the operator norm on both sides with the edge scale.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

variable {s : ℝ} {N : ℕ}

lemma D_log_upper (hs : RangeOK s) (hn : 0 < N) :
    2*log ‖D s N‖ ≤ log (edge s N) + log (zetaBound s) := by
  have hp := zero_lt_one.trans_le (D_one s hn)
  have h := log_le_log (sq_pos_of_pos hp) (D_upper hs hn)
  rwa [log_pow,Nat.cast_ofNat,log_mul (edge_pos hs.pos hn).ne'
    (zetaBound_pos hs).ne'] at h

lemma D_log_lower (hs : RangeOK s) (h : Precision 0) :
    ∀ᶠ N : ℕ in atTop, ∀ v : ℝ, Attain s (1/10) (retreat (loglog N)) v →
      tau s (retreat (loglog N)) * v ≤ log 2 + 2*log ‖D s N‖ := by
  let a := (1/2+s)/2
  have ha : RangeOK a := by
    unfold a
    constructor <;> linarith [hs.lower,hs.upper]
  have hh : a < s := by unfold a;linarith [hs.lower]
  filter_upwards [eventually_gt_atTop 1,retreat_budget ha hh h,
    loglog_top.eventually (eventually_ge_atTop 2)] with N hn hg hb v hv
  obtain ⟨V,hc,_,hV⟩ := hv
  have hN := Nat.zero_lt_of_lt hn
  have he : exp (retreat (loglog N)) ≤ log N :=
    (exp_le_exp.mpr (retreat_bounds hb).2).trans_eq (exp_loglog hn)
  have H := hV.trans (buffer_block ha.pos hh hN he hg V hc)
  have hd := D_one s hN
  have hp := zero_lt_one.trans_le hd
  have h' := log_le_log (exp_pos _)
    (H.trans (show ‖D s N‖^2+1 ≤ 2*‖D s N‖^2 by nlinarith))
  rwa [log_exp,log_mul (by norm_num) (sq_pos_of_pos hp).ne',
    log_pow,Nat.cast_ofNat] at h'

lemma D_lower_level (hs : RangeOK s) (h : PNT) {δ : ℝ} (hd : 0 < δ) (hd' : δ < C s) :
    ∀ᶠ N : ℕ in atTop, C s-2*δ ≤ 2*log ‖D s N‖/T s N := by
  have hv := leading_window hs tenth h hd
  have hh := ((cube_vanish (C s-δ)).comp loglog_top).add
    ((T_top hs).const_div_atTop (log 2))
  rw [add_zero] at hh
  filter_upwards [D_log_lower hs h.precision, (retreat_top.comp loglog_top).eventually hv,
    hh.eventually_lt_const hd,loglog_top.eventually (eventually_ge_atTop 2),
    eventually_ge_atTop 16] with N hx hv' he hb hn
  have h₁ := hx _ hv'.lower
  have h₂ := tau_retreat hs hb
  rw [← T_eq s hn] at h₂
  have ht := T_pos s N
  change (C s-δ)/(loglog N)^3+log 2/T s N < δ at he
  apply (le_div_iff₀ ht).mpr
  have hm := mul_le_mul_of_nonneg_right h₂ (sub_nonneg.mpr hd'.le)
  have h₃ := mul_lt_mul_of_pos_right he ht
  rw [add_mul,div_mul_cancel₀ _ ht.ne'] at h₃
  simp only [div_eq_mul_inv] at h₃ hm
  linarith

/-- The leading divisor norm requires just ordinary PNT. -/
theorem divisor_limit (hs : RangeOK s) (h : PNT) :
    Tendsto (fun N : ℕ => log ‖D s N‖ / T s N) atTop (𝓝 (C s/2)) := by
  have hu := (edge_limit hs h).add ((T_top hs).const_div_atTop (log (zetaBound s)))
  rw [add_zero] at hu
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := min (ε/2) (C s/2)
  have hc := C_pos hs
  have hp : 0 < δ := lt_min (by positivity) (by positivity)
  have hh : δ < C s := (min_le_right _ _).trans_lt (by linarith)
  filter_upwards [D_lower_level hs h hp hh,hu.eventually_lt_const
    (show C s < C s+ε by linarith),eventually_gt_atTop 0] with N hl hu hn
  have h₁ := div_le_div_of_nonneg_right (D_log_upper hs hn) (T_pos s N).le
  rw [add_div] at h₁
  rw [Real.dist_eq,abs_lt]
  rw [mul_div_assoc] at hl h₁
  have : δ ≤ ε/2 := min_le_left _ _
  constructor <;> linarith

end Dilation
