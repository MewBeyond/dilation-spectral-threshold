import Dilation.CountUpper
import Dilation.CountLower

/-!
Let the two perturbed budget fractions approach the inverse power of the level.
Positivity precedes taking logarithms.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

variable {s u : ℝ}

/-- Exponential sandwiches at every fixed distance from the two open
endpoints. In particular the count is eventually nonzero. -/
theorem count_bounds (hs : RangeOK s) (h : PNT) (hu : 0 < u) (hu' : u < C s)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, exp ((1-depth s u-ε)*log N) ≤ (countAt s N (u*T s N) : ℝ) ∧
      (countAt s N (u*T s N) : ℝ) ≤ exp ((1-depth s u+ε)*log N) := by
  have ha := depth_pos hs hu
  have hb := depth_lt hs hu hu'
  have hx := sub_pos.mpr hs.upper
  obtain ⟨x,hx₁,hx₂⟩ := exists_between (max_lt ha (show depth s u-ε/2 < depth s u by linarith))
  obtain ⟨hx',hx''⟩ := max_lt_iff.mp hx₁
  obtain ⟨y,hy₁,hy₂⟩ := exists_between (lt_min hb (show depth s u < depth s u+ε by linarith))
  obtain ⟨hy',hy''⟩ := lt_min_iff.mp hy₂
  have h₁ : x^(1-s)*C s < u := (mul_lt_mul_of_pos_right
    (Real.rpow_lt_rpow hx'.le hx₂ hx) (C_pos hs)).trans_eq (depth_eq hs hu)
  have h₂ : u < y^(1-s)*C s := (depth_eq hs hu).symm.trans_lt
    (mul_lt_mul_of_pos_right (Real.rpow_lt_rpow ha.le hy₁ hx) (C_pos hs))
  obtain ⟨e,he,he'⟩ := choose_narrow (show 0 < ε/2 by positivity)
  filter_upwards [count_lower hs h (ha.trans hy₁) hy' h₂
    (show 1-depth s u-ε < 1-y by linarith),
    count_upper hs he h hx' (hx₂.trans hb) h₁] with N hl hr
  exact ⟨hl,hr.trans (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (by linarith) (log_natCast_nonneg _)))⟩

lemma count_positive (hs : RangeOK s) (h : PNT) (hu : 0 < u) (hu' : u < C s) :
    ∀ᶠ N : ℕ in atTop, 0 < countAt s N (u*T s N) := by
  filter_upwards [count_bounds hs h hu hu' zero_lt_one] with N hN
  exact Nat.cast_pos.mp ((exp_pos _).trans_le hN.1)

/-- Multiplicity is counted by Hermitian eigenvalue indices. -/
theorem count_limit (hs : RangeOK s) (h : PNT) (hu : 0 < u) (hu' : u < C s) :
    Tendsto (fun N : ℕ => log (countAt s N (u*T s N))/log N)
      atTop (𝓝 (1-depth s u)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [count_bounds hs h hu hu' (show 0 < ε/2 by positivity),
    eventually_gt_atTop 1] with N hh hn
  have ht := log_pos (show (1:ℝ) < N by exact_mod_cast hn)
  have hp := (exp_pos _).trans_le hh.1
  have hl := (le_div_iff₀ ht).mpr ((le_log_iff_exp_le hp).mpr hh.1)
  have hr := (div_le_iff₀ ht).mpr ((log_le_iff_le_exp hp).mpr hh.2)
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

end Dilation
