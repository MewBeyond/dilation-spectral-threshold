import Dilation.Stability

/-!
Transfer both correction terms to the triangular operator by matching lower and upper
estimates.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

variable {s : ℝ}

lemma D_lower_cubic (hs : RangeOK s) (h : QuantPNT) :
    ∃ M : ℝ, ∀ᶠ N : ℕ in atTop, optimum s (1/loglog N) - M/(loglog N)^3 ≤
      2*log ‖D s N‖ / T s N := by
  obtain ⟨R,hR,hv⟩ := sharp_window hs tenth h
  have hp := (cube_vanish R).eventually_lt (optimum_tends s) (C_pos hs)
  refine ⟨retreatCost s R+1,?_⟩
  have ht := retreat_top.comp loglog_top
  filter_upwards [ht.eventually hv,ht.eventually hp,D_log_lower hs (h.precision 0),
    loglog_top.eventually ((tau_grows hs 3).eventually (eventually_ge_atTop (log 2))),
    loglog_top.eventually (eventually_ge_atTop 2),eventually_ge_atTop 16]
      with N h₁ h₂ h₃ h₄ hb hn
  have hu := h₃ _ h₁.lower
  have hh := tau_retreat hs hb
  have hc := mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr h₂.le)
  have hg := mul_le_mul_of_nonneg_left (retreat_stable s hb hR) (tau_pos s (loglog_pos hn)).le
  have h₅ := (hg.trans (by rw [← mul_assoc];exact hc)).trans hu
  rw [T_eq _ hn,le_div_iff₀ (tau_pos _ (loglog_pos hn)),add_div]
  simp only [div_eq_mul_inv] at h₄ h₅ ⊢
  linarith

/-- The two corrections survive the triangular truncation, including the
motion of the scalar minimum. -/
theorem divisor_expansion (hs : RangeOK s) (h : QuantPNT) :
    (fun N : ℕ => log ‖D s N‖/T s N -
      (C s + firstTerm s/loglog N + secondTerm s/(loglog N)^2)/2)
      =O[atTop] fun N : ℕ => 1/(loglog N)^3 := by
  obtain ⟨M,hM⟩ := D_lower_cubic hs h
  obtain ⟨R,hR,hv⟩ := edge_precision hs h
  refine Asymptotics.IsBigO.of_bound (|M|+R+1) ?_
  filter_upwards [hM,hv,loglog_top.eventually ((tau_grows hs 3).eventually
    (eventually_ge_atTop (log (zetaBound s)))),eventually_ge_atTop 16] with N hl hx hz hn
  have h₀ := loglog_pos hn
  have hu := div_le_div_of_nonneg_right (D_log_upper hs (show 0 < N by omega)) (T_pos s N).le
  rw [add_div] at hu
  rw [← T_eq s hn] at hz
  have h₁ : log (zetaBound s)/T s N ≤ 1/(loglog N)^3 := by
    rw [div_le_iff₀ (T_pos s N),one_div,inv_mul_eq_div]
    exact hz
  have h₂ := mul_le_mul_of_nonneg_right (le_abs_self M) (show 0 ≤ ((loglog N)^3)⁻¹ by positivity)
  have h₃ : 0 ≤ R*((loglog N)^3)⁻¹ := by positivity
  rw [Real.norm_eq_abs,Real.norm_of_nonneg (by positivity),
    show C s+firstTerm s/loglog N+secondTerm s/(loglog N)^2 =
      optimum s (1/loglog N) by unfold optimum;ring,abs_le]
  rw [abs_le] at hx
  simp only [div_eq_mul_inv] at hl hu hx h₁ ⊢
  constructor <;> linarith [abs_nonneg M,
    show 0 ≤ |M| * ((loglog N)^3)⁻¹ by positivity,
    show 0 < ((loglog N)^3)⁻¹ by positivity]

end Dilation
