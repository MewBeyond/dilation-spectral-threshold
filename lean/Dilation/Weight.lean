import Dilation.Edge

/-!
Compare the natural exponential prices across indices, including the finite range before
monotonicity starts.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

/-- Index zero has no role in the series. -/
def charge (s K : ℝ) (a : ℕ → ℝ) (n : ℕ) :=
  if n = 0 then 0 else a n ^ 2 * exp (K * T s n)

def Budget (s K : ℝ) (a : ℕ → ℝ) := Summable (charge s K a)

variable {s b c K : ℝ} {n N : ℕ}

lemma charge_nn (s K : ℝ) (a : ℕ → ℝ) (n : ℕ) : 0 ≤ charge s K a n := by
  unfold charge
  split <;> positivity

lemma charge_mono {K' : ℝ} (hK : K ≤ K') (s : ℝ) (a : ℕ → ℝ) (n : ℕ) :
    charge s K a n ≤ charge s K' a n := by
  unfold charge
  split
  · exact le_rfl
  · exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right hK (T_pos s n).le)) (sq_nonneg _)

lemma tau_mono (hs : RangeOK s) (hb : 1 / (1-s) ≤ b) (h : b ≤ c) : tau s b ≤ tau s c := by
  have h₀ : 0 < 1-s := by linarith [hs.upper]
  have h₁ : 0 < b := lt_of_lt_of_le (by positivity) hb
  have h₂ : 0 < c := h₁.trans_le h
  rw [tau,tau,div_le_div_iff₀ h₁ h₂,show exp ((1-s)*c) =
    exp ((1-s)*b) * exp ((1-s)*(c-b)) by rw [← exp_add]; ring_nf, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  have t := (div_le_iff₀ h₀).mp hb
  nlinarith [mul_le_mul_of_nonneg_right (add_one_le_exp ((1-s)*(c-b))) h₁.le,
    mul_le_mul_of_nonneg_left t (sub_nonneg.mpr h)]

lemma T_upper (hs : RangeOK s) :
    ∀ᶠ n : ℕ in atTop, ∀ b : ℝ, log n ≤ exp b → T s n ≤ tau s b := by
  filter_upwards [eventually_ge_atTop 16,
    loglog_top.eventually (eventually_ge_atTop (1/(1-s)))] with n hn h b hb
  rw [T_eq _ hn]
  exact tau_mono hs h (exp_le_exp.mp ((exp_loglog (by omega)).trans_le hb))

lemma T_fraction (hs : RangeOK s) (hn : 16 ≤ n) (h : n ≤ N) :
    (log n / log N) * T s N ≤ T s n := by
  have hn' : 0 < log n := log_pos (by exact_mod_cast (show 1 < n by omega))
  have hm : log n ≤ log N := log_le_log (by positivity) (Nat.cast_le.mpr h)
  have hN := hn'.trans_le hm
  have hb : loglog n ≤ loglog N := log_le_log hn' hm
  rw [T,T,if_pos (hn.trans h),if_pos hn,← mul_div_assoc]
  refine le_trans ?_ (div_le_div_of_nonneg_left (by positivity) (loglog_pos hn) hb)
  refine div_le_div_of_nonneg_right ?_ ((loglog_pos hn).trans_le hb).le
  have hl := Real.self_le_rpow_of_le_one (by positivity) ((div_le_one hN).mpr hm)
    (show 1-s ≤ 1 by linarith [hs.pos])
  refine (mul_le_mul_of_nonneg_right hl (show 0 ≤ log N ^ (1-s) by positivity)).trans_eq ?_
  rw [← Real.mul_rpow (by positivity) hN.le, div_mul_cancel₀ _ hN.ne']

end Dilation
