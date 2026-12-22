import Dilation.Base

/-!
Growth comparisons used throughout. The variable b is the logarithm of the available
log-index budget.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

lemma exp_linear_top {c : ℝ} (h : 0 < c) :
    Tendsto (fun b : ℝ => exp (c*b)) atTop atTop :=
  tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop h)

lemma exp_pow_top {c : ℝ} (h : 0 < c) (n : ℕ) :
    Tendsto (fun b : ℝ => exp (c*b)/b^n) atTop atTop := by
  have ht := ((Real.tendsto_exp_div_pow_atTop n).comp
    (tendsto_id.const_mul_atTop h)).atTop_mul_const (pow_pos h n)
  refine ht.congr (fun b => ?_)
  simp only [Function.comp_apply,id_eq,mul_pow]
  field_simp

lemma exp_wins {c : ℝ} (h : 0 < c) (n : ℕ) (M : ℝ) :
    ∀ᶠ b : ℝ in atTop, M*b^n ≤ exp (c*b) := by
  filter_upwards [(exp_pow_top h n).eventually (eventually_ge_atTop M),
    eventually_gt_atTop 0] with b he hb
  exact (le_div_iff₀ (pow_pos hb n)).mp he

lemma sqrt_top : Tendsto Real.sqrt atTop atTop := by
  refine tendsto_atTop.2 fun v => ?_
  filter_upwards [eventually_ge_atTop (v^2)] with b hb
  exact le_of_sq_le_sq (hb.trans_eq (sq_sqrt (by nlinarith)).symm) (sqrt_nonneg _)

lemma exp_sqrt_wins {c : ℝ} (h : 0 < c) (n : ℕ) (M : ℝ) :
    ∀ᶠ b : ℝ in atTop, M*b^n ≤ exp (c*√b) := by
  filter_upwards [sqrt_top.eventually (exp_wins h (2*n) M),
    eventually_ge_atTop 0] with b he hb
  rw [pow_mul, sq_sqrt hb] at he
  exact he

lemma one_over_top : Tendsto (fun b : ℝ => 1/b) atTop (𝓝[>] 0) := by
  simpa only [one_div] using (tendsto_inv_atTop_nhdsGT_zero (𝕜 := ℝ))

lemma div_log_top : Tendsto (fun x : ℝ => x / log x) atTop atTop := by
  refine ((Real.tendsto_exp_div_pow_atTop 1).comp tendsto_log_atTop).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  simp [exp_log hx]

def tau (s b : ℝ) := exp ((1-s)*b)/b

lemma tau_pos (s : ℝ) {b : ℝ} (h : 0 < b) : 0 < tau s b := div_pos (exp_pos _) h

lemma tau_grows {s : ℝ} (hs : RangeOK s) (n : ℕ) :
    Tendsto (fun b => tau s b / b^n) atTop atTop := by
  simpa only [tau,pow_succ',div_div_eq_mul_div,div_mul_eq_div_div] using
    exp_pow_top (sub_pos.mpr hs.upper) (n+1)

lemma tau_top {s : ℝ} (hs : RangeOK s) : Tendsto (tau s) atTop atTop := by
  simpa using tau_grows hs 0

def priceRate (s b l : ℝ) := exp l / (exp (s*b)*b)
lemma priceRate_pos (s l : ℝ) {b : ℝ} (hb : 0 < b) : 0 < priceRate s b l := by unfold priceRate; positivity
lemma priceRate_mono (s : ℝ) {b : ℝ} (hb : 0 < b) : StrictMono (priceRate s b) :=
  fun _ _ h => div_lt_div_of_pos_right (exp_lt_exp.mpr h) (by positivity)

lemma priceRate_scale (s b l : ℝ) : priceRate s b l * exp b = tau s b * exp l := by
  unfold priceRate tau
  rw [sub_mul,one_mul,exp_sub]
  ring

lemma exp_compare {u v : ℝ} (h : u < v) (M : ℝ) (n m : ℕ) :
    ∀ᶠ b : ℝ in atTop, M*b^n*exp (u*b) ≤ exp (v*b)/b^m := by
  filter_upwards [eventually_gt_atTop 0,exp_wins (sub_pos.mpr h) (n+m) M] with b hb he
  rw [sub_mul,exp_sub,pow_add,le_div_iff₀ (exp_pos _)] at he
  rw [le_div_iff₀ (by positivity)]
  linarith

lemma small_exp {u s : ℝ} (h : u < 1-s) (M : ℝ) (n : ℕ) :
    ∀ᶠ b : ℝ in atTop, M*b^n*exp (u*b) ≤ tau s b/b^3 := by
  simpa only [tau,div_div_eq_mul_div,div_mul_eq_div_div,
    show (4:ℕ) = 3+1 from rfl,pow_succ' _ 3] using exp_compare h M n 4

end Dilation
