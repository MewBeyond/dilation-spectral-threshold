import Dilation.Sandwich

/-!
Return to integer segment length. The expansion is a big-O assertion for the normalized
logarithm.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

def loglog (N : ℕ) := log (log N)
def T (s : ℝ) (N : ℕ) := if 16 ≤ N then (log N)^(1-s)/loglog N else 1

variable {N : ℕ} {s : ℝ}

lemma loglog_pos (h : 16 ≤ N) : 0 < loglog N := by
  have ht := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le
    (by norm_num : |(1:ℝ)| ≤ 1))).2
  have hu : (16:ℝ) ≤ N := by exact_mod_cast h
  exact log_pos ((lt_log_iff_exp_lt (by linarith : (0:ℝ) < N)).mpr (by linarith))

lemma exp_loglog (h : 1 < N) : exp (loglog N) = log N :=
  exp_log (log_pos (by exact_mod_cast h))

lemma T_eq (s : ℝ) (h : 16 ≤ N) : T s N = tau s (loglog N) := by
  have hp : (1:ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  rw [T,if_pos h,tau,rpow_def_of_pos (log_pos hp),mul_comm _ (1-s)]
  rfl

lemma T_pos (s : ℝ) (N : ℕ) : 0 < T s N := by
  by_cases h : 16 ≤ N
  · rw [T_eq s h]
    exact tau_pos _ (loglog_pos h)
  · simp [T,h]

lemma log_nat_top : Tendsto (fun n : ℕ => log n) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

lemma loglog_top : Tendsto loglog atTop atTop := tendsto_log_atTop.comp log_nat_top

lemma T_top (hs : RangeOK s) : Tendsto (T s) atTop atTop :=
  ((tau_top hs).comp loglog_top).congr' ((eventually_ge_atTop 16).mono fun _ h => (T_eq s h).symm)

lemma tenth : Narrow (1/10) := ⟨by norm_num,le_rfl⟩

/-- Exact leading constant. -/
theorem edge_limit (hs : RangeOK s) (h : PNT) :
    Tendsto (fun N : ℕ => log (edge s N) / T s N) atTop (𝓝 (C s)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [loglog_top.eventually (leading_window hs tenth h
    (show 0 < ε/2 by positivity)),eventually_ge_atTop 16] with N H hn
  rw [Real.dist_eq,T_eq _ hn]
  exact (H.edge_error (loglog_pos hn) (by omega) (exp_loglog (by omega)).symm).trans_lt
    (by linarith)

lemma edge_precision (hs : RangeOK s) (h : QuantPNT) :
    ∃ R > 0, ∀ᶠ N : ℕ in atTop,
      |log (edge s N)/T s N - optimum s (1/loglog N)| ≤ R/(loglog N)^3 := by
  obtain ⟨R,hR,h⟩ := sharp_window hs tenth h
  refine ⟨R,hR,?_⟩
  filter_upwards [loglog_top.eventually h,eventually_ge_atTop 16] with N H hn
  rw [T_eq _ hn]
  exact H.edge_error (loglog_pos hn) (by omega) (exp_loglog (by omega)).symm

/-- The two corrections, with a remainder of order b⁻³. -/
theorem edge_expansion (hs : RangeOK s) (h : QuantPNT) :
    (fun N : ℕ => log (edge s N)/T s N - (C s + firstTerm s/loglog N +
      secondTerm s/(loglog N)^2)) =O[atTop] fun N : ℕ => 1/(loglog N)^3 := by
  obtain ⟨R,_,he⟩ := edge_precision hs h
  refine Asymptotics.IsBigO.of_bound R ?_
  filter_upwards [he,eventually_ge_atTop 16] with N hn hN
  have hp := loglog_pos hN
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity),
    show C s+firstTerm s/loglog N+secondTerm s/(loglog N)^2 =
      optimum s (1/loglog N) by unfold optimum;ring,← mul_div_assoc,mul_one]
  exact hn

end Dilation
