import Dilation.Scale
import Dilation.Copies

/-!
The ordinary prime number theorem supplies large sets of fresh primes in a dyadic
interval.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

def supply (v L : ℝ) := primeBand (exp (v*L)/2) (exp (v*L))

variable {e b d v L w : ℝ} {p : ℕ}

lemma supply_ok (v L : ℝ) : Primes (supply v L) := band_ok _ _

lemma mem_supply (h : p ∈ supply v L) :
    exp (v*L)/2 < p ∧ (p:ℝ) ≤ exp (v*L) :=
  ((mem_band (by positivity) (exp_pos _).le).mp h).1

lemma supply_log (h : p ∈ supply v L) : v*L-log 2 < log p ∧ log p ≤ v*L := by
  have hp : (0:ℝ) < p := Nat.cast_pos.mpr (supply_ok _ _ p h).pos
  rw [lt_log_iff_exp_lt hp,exp_sub,exp_log (by norm_num : (0:ℝ)<2),log_le_iff_le_exp hp]
  exact mem_supply h

lemma many_primes (h : PNT) :
    ∀ᶠ x : ℝ in atTop, x/(5*log x) ≤ ((primeBand (x/2) x).card : ℝ) := by
  have ht : Tendsto (fun x : ℝ => x/2) atTop atTop := tendsto_id.atTop_div_const (by norm_num)
  have h₀ := h.relative (by norm_num : 0 < (1:ℝ)/10)
  filter_upwards [h₀,ht.eventually h₀,tendsto_log_atTop.eventually
    (eventually_ge_atTop (5*log 2)),ht.eventually (eventually_gt_atTop 1),
    eventually_gt_atTop 1] with x h₁ h₂ h₃ h₄ h₅
  have hx : 0 < x := by linarith
  have hl := log_pos h₅
  have hh := log_pos h₄
  have hv : x/2/log (x/2) ≤ 5/8*(x/log x) := by
    have he : 4*log x ≤ 5*log (x/2) := by
      rw [log_div hx.ne' (by norm_num : (2:ℝ) ≠ 0)]
      linarith
    field_simp
    linarith
  rw [primeBand_card (by positivity) (by linarith),
    show x/(5*log x) = 1/5*(x/log x) by ring]
  rw [abs_le] at h₁ h₂
  linarith [div_pos hx hl]

lemma supply_size (h : PNT) (hv : 0 < v) (hw : w < v) :
    ∀ᶠ L in atTop, exp (w*L) ≤ ((supply v L).card : ℝ) := by
  filter_upwards [eventually_gt_atTop 0, (exp_linear_top hv).eventually (many_primes h),
    exp_compare hw (5*v) 1 0] with L hL h₁ h₂
  rw [log_exp] at h₁
  refine le_trans ?_ h₁
  rw [le_div_iff₀ (by positivity)]
  rw [pow_one,pow_zero,div_one] at h₂
  linarith

lemma supply_far (e : ℝ) (hv : 0 < v) :
    ∀ᶠ b in atTop, xHi e b ≤ exp (v*exp b)/2 := by
  filter_upwards [exp_wins zero_lt_one 1 ((2+e)/v),
    eventually_ge_atTop (log 2)] with b h hb
  rw [one_mul,pow_one,div_mul_eq_mul_div,div_le_iff₀ hv] at h
  rw [xHi,← exp_log (by norm_num : (0:ℝ)<2),← exp_sub,exp_le_exp]
  linarith

end Dilation
