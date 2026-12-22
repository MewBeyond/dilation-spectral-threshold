import Dilation.Omitted
import Dilation.Duality

/-!
A fixed power window and a power cap make the marginal shift and variance negligible
compared with the slack.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

def height (e b : ℝ) := ⌈exp (e*b)⌉₊
def slack (b : ℝ) := exp b/b^4
def budget (b : ℝ) := exp b - 2*slack b

variable {e b s : ℝ} {p : ℕ}

lemma height_low (e b : ℝ) : exp (e*b) ≤ height e b := Nat.le_ceil _
lemma height_high (he : Narrow e) (hb : 0 < b) :
    (height e b : ℝ) ≤ 2*exp (e*b) := by
  have := Nat.ceil_lt_add_one (exp_pos (e*b)).le
  unfold height
  linarith [one_le_exp_iff.mpr (mul_pos he.pos hb).le]

lemma window_log (hp : p ∈ window e b) : (1-e)*b < log p ∧ log p ≤ (1+e)*b := by
  have h := (mem_window.mp hp).1
  have h₀ : 0 < (p : ℝ) := Nat.cast_pos.mpr (window_ok e b p hp).pos
  exact ⟨(lt_log_iff_exp_lt h₀).mpr h.1,(log_le_iff_le_exp h₀).mpr h.2⟩

lemma window_card (e b : ℝ) : ((window e b).card : ℝ) ≤ xHi e b := by
  have h : window e b ⊆ segment ⌊xHi e b⌋₊ := fun p hp =>
    mem_segment.mpr ⟨(window_ok e b p hp).pos,(Nat.le_floor_iff (xHi_pos e b).le).mpr
      (mem_window.mp hp).1.2⟩
  have hh := card_le_card h
  rw [card_segment] at hh
  exact (Nat.cast_le.mpr hh).trans (Nat.floor_le (xHi_pos e b).le)

lemma window_decay (hs : RangeOK s) (he : Narrow e) (hb : 0 < b) :
    ∑ p ∈ window e b, decay s p ≤ exp (((1-s)*(1+e))*b)/(1-s) := by
  have h : 1 ≤ xHi e b := one_le_exp_iff.mpr (mul_pos (add_pos zero_lt_one he.pos) hb).le
  refine (head_decay hs.pos hs.upper h (S := window e b)
    fun p hp => ⟨(window_ok _ _ p hp).one_lt,(mem_window.mp hp).1.2⟩).trans_eq ?_
  rw [xHi,log_exp,mul_assoc]

lemma shift_small (hs : RangeOK s) (he : Narrow e) :
    ∀ᶠ b in atTop, shiftBudget s (window e b) (height e b) ≤ slack b := by
  have hs' := sub_pos.mpr hs.upper
  have hv : e+(1-s)*(1+e) < 1 := by nlinarith [he.le,he.pos,hs.lower]
  filter_upwards [eventually_gt_atTop 0,exp_compare hv
    ((1+e)*2*rowCost s/(1-s)) 1 4] with b hb h
  have hr := rowCost_pos hs.pos
  have hE := add_pos zero_lt_one he.pos
  let A := ((1+e)*b)*(2*exp (e*b)*rowCost s)
  have ha : 0 ≤ A := by unfold A;positivity
  calc
    _ ≤ ∑ p ∈ window e b, A * decay s p := by
      refine sum_le_sum fun p hp => ?_
      have h₁ := prime_denom hs.pos (window_ok e b p hp)
      have hz := decay_pos s p
      have hw := (window_log hp).2
      have hh := height_high he hb
      have h₀ : 0 < 1-decay s p := sub_pos.mpr (decay_lt_one hs.pos
        (prime_one (window_ok e b p hp)))
      rw [mul_div_right_comm 2,← mul_assoc (height e b : ℝ),← mul_assoc]
      unfold A
      gcongr
    _ ≤ A * (exp (((1-s)*(1+e))*b)/(1-s)) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (window_decay hs he hb) ha
    _ ≤ _ := by
      unfold A slack
      rw [add_mul e _ b,exp_add,one_mul b] at h
      exact le_trans (le_of_eq (by ring)) h

lemma variance_rate (he : Narrow e) :
    ∀ᶠ b in atTop, 2*varBudget (window e b) (height e b) ≤ 1/b * slack b ^ 2 := by
  have hv : (1+e)+2*e < 2 := by linarith [he.le]
  filter_upwards [eventually_gt_atTop 0,exp_compare hv (8*(1+e)^2) 2 9] with b hb h
  have hE := add_pos zero_lt_one he.pos
  have hh := height_high he hb
  let v := ((1+e)*b*(2*exp (e*b)))^2
  have hV : varBudget (window e b) (height e b) ≤ xHi e b * v := by
    have hW := Finset.sum_le_card_nsmul (window e b)
      (fun p => (log p * height e b)^2) v (fun p hp => by
        dsimp only [v]
        have hd := log_natCast_nonneg p
        have hu := (window_log hp).2
        gcongr)
    rw [nsmul_eq_mul] at hW
    exact hW.trans (mul_le_mul_of_nonneg_right (window_card e b) (sq_nonneg _))
  refine (mul_le_mul_of_nonneg_left hV (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  unfold xHi v slack
  rw [add_mul,exp_add, mul_assoc (2:ℝ) e, two_mul (e*b), exp_add, two_mul b, exp_add b] at h
  convert h using 1 <;> ring

lemma variance_small (he : Narrow e) :
    ∀ᶠ b in atTop, 4*varBudget (window e b) (height e b) ≤ slack b ^ 2 := by
  filter_upwards [variance_rate he,eventually_ge_atTop 2] with b h hb
  have ht : 1/b ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hb
  linarith [mul_le_mul_of_nonneg_right ht (sq_nonneg (slack b))]

open scoped Classical in
/-- Uniform near-total retention of the pair-weighted quadratic form.
The admissible index 1 is discarded along with the upper tail. -/
theorem retention_rate (hs : RangeOK s) (he : Narrow e) :
    ∀ᶠ b in atTop, ∀ v : (window e b) → Vec (height e b), ∀ hv : ∀ p, Ray (v p),
      logMean v = budget b →
      (1-1/b) * jointPrice (fun p : window e b => decay s p.val) v ≤
        (makeBlock (window_ok e b) (exp b) hv).energy s := by
  filter_upwards [shift_small hs he,variance_rate he,eventually_ge_atTop 2]
    with b hc hσ hb v hv hm
  have hb' : 0 < b := by linarith
  refine block_retention (window_ok e b) hs.pos hv (r := slack b)
    (by unfold slack;positivity) ?_ hm hc hσ
  rw [slack,← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm 4]
  have h₄ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hb 4
  exact mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le

end Dilation
