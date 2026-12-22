import Dilation.Buffer

/-!
Shorten the log-log budget by its inverse cube. This leaves enough room to absorb the
cost at the smaller exponent.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

/-- Slightly smaller log-log size for the lower test. -/
def retreat (b : ℝ) := b - 1/b^3

variable {a s b : ℝ}

lemma retreat_top : Tendsto retreat atTop atTop :=
  tendsto_id.atTop_add (cube_vanish 1).neg

lemma retreat_bounds (hb : 2 ≤ b) : b/2 ≤ retreat b ∧ retreat b ≤ b := by
  have hp : 0 < b := by linarith
  have hv : 1/b^3 ≤ 1 := one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ (by linarith : 1 ≤ b)) |>.trans_eq (by ring)
  unfold retreat
  exact ⟨by linarith,sub_le_self _ (by positivity)⟩

lemma retreat_gap (hb : 2 ≤ b) : exp b/(2*b^3) ≤ exp b - exp (retreat b) := by
  have hp : 0 < b := by linarith
  have hx : 0 < 1/b^3 := by positivity
  have hu : 1/b^3 ≤ 1 := (one_div_le_one_div_of_le zero_lt_one
    (one_le_pow₀ (by linarith : 1 ≤ b))).trans_eq (by ring)
  have hw : exp b / exp (1/b^3) ≤ exp b/(1/b^3+1) :=
    div_le_div_of_nonneg_left (exp_pos _).le (by positivity) (add_one_le_exp _)
  rw [retreat, exp_sub]
  refine le_trans ?_ (sub_le_sub_left hw _)
  rw [show exp b/(2*b^3) = exp b*(1/b^3/2) by ring]
  generalize 1/b^3 = v at *
  field_simp
  nlinarith

lemma tau_retreat (hs : RangeOK s) (hb : 2 ≤ b) :
    tau s b*(1-1/b^3) ≤ tau s (retreat b) := by
  have hp : 0 < b := by linarith
  obtain ⟨hl,hu⟩ := retreat_bounds hb
  have hv : 0 < retreat b := by linarith
  refine le_trans ?_ (div_le_div_of_nonneg_left (exp_pos ((1-s)*retreat b)).le hv hu)
  rw [tau,div_mul_eq_mul_div,div_le_div_iff_of_pos_right hp,retreat,mul_sub (1-s),exp_sub,
    div_eq_mul_inv (exp _),← exp_neg]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  apply le_trans _ (add_one_le_exp _)
  nlinarith [mul_nonneg hs.pos.le (show 0 ≤ 1/b^3 by positivity)]

lemma coarse_edge (ha : RangeOK a) (h : Precision 0) :
    ∀ᶠ N : ℕ in atTop, log (edge a N) ≤ (C a + 1)*tau a (loglog N) := by
  have ht := (proxy_tends ha tenth h (centre_price a)).add (cube_vanish 3)
  rw [add_zero] at ht
  filter_upwards [loglog_top.eventually (finite_upper ha tenth),eventually_ge_atTop 16,
    loglog_top.eventually (ht.eventually_lt_const (lt_add_one (C a)))] with N hc hn hv
  rw [mul_comm]
  exact (hc _ (centre_price a) _ (by omega) (exp_loglog (by omega)).ge).trans
    (mul_le_mul_of_nonneg_left hv.le (tau_pos _ (loglog_pos hn)).le)

lemma retreat_budget (ha : RangeOK a) (has : a < s) (h : Precision 0) :
    ∀ᶠ N : ℕ in atTop, log (edge a N) ≤ 2*(s-a)*(log N - exp (retreat (loglog N))) := by
  have hg : 1-a < 1 := by linarith [ha.pos]
  filter_upwards [coarse_edge ha h,loglog_top.eventually
    (exp_compare hg ((C a + 1)/(s-a)) 2 0),
    loglog_top.eventually (eventually_ge_atTop 2),eventually_gt_atTop 1] with N hv he hb hn
  refine hv.trans ?_
  rw [← exp_loglog hn]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (retreat_gap hb) (by linarith : 0 ≤ 2*(s-a)))
  rw [pow_zero,div_one,one_mul] at he
  unfold tau
  have hp : 0 < loglog N := by linarith
  have ht := sub_pos.mpr has
  field_simp at he ⊢
  linarith

end Dilation
