import Dilation.Weight

/-!
A strict price saving or a saving of second order pays for all dyadic maximal losses.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

def Saving (s K : ℝ) :=
  ∀ᶠ N : ℕ in atTop, log (edge s N) / T s N ≤ K - 2 / loglog N ^ 2

variable {s K : ℝ}

lemma strict_saving (hs : RangeOK s) (h : PNT) (hK : C s < K) : Saving s K := by
  have hm : Tendsto (fun N => log (edge s N) / T s N + 2 / loglog N ^ 2)
      atTop (𝓝 (C s)) := by
    simpa using (edge_limit hs h).add
      ((tendsto_const_nhds (x := (2:ℝ))).div_atTop ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp loglog_top))
  exact (hm.eventually (gt_mem_nhds hK)).mono fun _ hn => by linarith

lemma critical_saving (hs : RangeOK s) (h : QuantPNT) (hs₀ : s < s₀) : Saving s (C s) := by
  obtain ⟨R,hR,H⟩ := edge_precision hs h
  have ht : Tendsto (fun b : ℝ => firstTerm s * b) atTop atBot :=
    tendsto_id.const_mul_atTop_of_neg (firstTerm_neg hs hs₀)
  filter_upwards [H,loglog_top.eventually (eventually_ge_atTop 1),
    (ht.comp loglog_top).eventually (eventually_le_atBot (-2-secondTerm s-R))] with N he hN h'
  let b := loglog N
  have hb : 0 < b := lt_of_lt_of_le zero_lt_one hN
  have hh : firstTerm s * b + secondTerm s + R/b ≤ -2 := by
    have hr : R/b ≤ R := div_le_self hR.le hN
    change firstTerm s * b ≤ _ at h'
    linarith
  refine ((sub_le_iff_le_add.mp (abs_le.mp he).2)).trans ?_
  change R/b^3 + optimum s (1/b) ≤ C s - 2/b^2
  unfold optimum
  field_simp
  field_simp at hh
  linarith

lemma price_gap (hs : RangeOK s) (hK : 0 < K) (h : Saving s K) (U : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ n : ℕ, N ≤ 2*n → n ≤ N →
      log (edge s N) + 8*(loglog N+U) ≤ K * T s n := by
  filter_upwards [h,loglog_top.eventually (exp_wins zero_lt_one 2 (K*log 2)),
    loglog_top.eventually ((tau_grows hs 3).eventually (eventually_ge_atTop 16)),
    loglog_top.eventually (eventually_ge_atTop U),eventually_ge_atTop 32]
    with N hN h₁ h₂ h₃ h₄ n hn hn'
  have hi : 16 ≤ n := by omega
  have hj : 16 ≤ N := by omega
  have hl : 0 < log N := log_pos (by exact_mod_cast (show 1 < N by omega))
  have hb := loglog_pos hj
  have hd : log N ≤ log 2 + log n := by
    rw [← log_mul (by norm_num) (by positivity)]
    exact log_le_log (by positivity) (by exact_mod_cast hn)
  rw [one_mul,exp_loglog (by omega)] at h₁
  have hw : K * (log N-log n) / log N ≤ 1/loglog N^2 := by
    rw [div_le_div_iff₀ hl (by positivity),one_mul]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith : log N-log n ≤ log 2) hK.le) (sq_nonneg _)).trans h₁
  have hz : 8*(loglog N+U) ≤ T s N / loglog N^2 := by
    rw [T_eq _ hj,le_div_iff₀ (by positivity)]
    change 16 ≤ tau s (loglog N)/loglog N^3 at h₂
    refine le_trans ?_ ((le_div_iff₀ (by positivity)).mp h₂)
    nlinarith [mul_le_mul_of_nonneg_right (show U ≤ loglog N from h₃) (sq_nonneg (loglog N))]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (T_fraction hs hi hn') hK.le)
  have hk := (div_le_iff₀ (T_pos s N)).mp hN
  replace hw := mul_le_mul_of_nonneg_right hw (T_pos s N).le
  rw [mul_sub,sub_div,mul_div_cancel_right₀ _ hl.ne'] at hw
  simp only [div_eq_mul_inv] at hz hk hw ⊢
  linarith only [hz,hk,hw]

lemma two_power_top : Tendsto (fun j : ℕ => 2^(j+1) : ℕ → ℕ) atTop atTop :=
  StrictMono.tendsto_atTop (fun _ _ h => pow_lt_pow_right₀ (by decide) (Nat.succ_lt_succ h))

lemma dyadic_price (hs : RangeOK s) (hK : 0 < K) (h : Saving s K) :
    ∀ᶠ j : ℕ in atTop, ∀ n ∈ Ico (2^j) (2^(j+1)),
      edge s (2^(j+1)) * (j+1:ℝ)^8 ≤ exp (K * T s n) := by
  filter_upwards [two_power_top.eventually (price_gap hs hK h (-log (log 2)))] with j h₁ n hn
  obtain ⟨h₂,h₃⟩ := mem_Ico.mp hn
  have hu := h₁ n (by rw [pow_succ];omega) h₃.le
  have he : loglog (2^(j+1)) = log (j+1:ℝ) + log (log 2) := by
    unfold loglog
    rw [Nat.cast_pow,Nat.cast_ofNat,log_pow,Nat.cast_add,Nat.cast_one,
      log_mul (by positivity) (log_pos (by norm_num : (1:ℝ)<2)).ne']
  change log (edge s (2^(j+1))) + 8*(loglog (2^(j+1)) + -log (log 2)) ≤ _ at hu
  rw [he,add_neg_cancel_right] at hu
  have hp := edge_pos hs.pos (by positivity : 0 < 2^(j+1))
  rw [← log_le_iff_le_exp (by positivity),log_mul hp.ne' (by positivity),log_pow]
  norm_num
  exact hu

lemma Budget.dyadic {a : ℕ → ℝ} (ha : Budget s K a) (hs : RangeOK s) (hK : 0 < K)
    (h : Saving s K) :
    ∀ᶠ j : ℕ in atTop, (j+1:ℝ)^8 * edge s (2^(j+1)) *
      (∑ n ∈ Ico (2^j) (2^(j+1)), a n^2) ≤ ∑' n, charge s K a n := by
  filter_upwards [dyadic_price hs hK h] with j hj
  refine le_trans ?_ (Summable.sum_le_tsum (Ico (2^j) (2^(j+1)))
    (fun _ _ => charge_nn ..) ha)
  rw [mul_sum]
  refine sum_le_sum fun n hn => ?_
  rw [charge,if_neg (lt_of_lt_of_le (by positivity) (mem_Ico.mp hn).1).ne',mul_comm _ (a n^2),
    mul_comm _ (edge ..)]
  exact mul_le_mul_of_nonneg_left (hj n hn) (sq_nonneg _)

end Dilation
