import Dilation.CosineCut
import Dilation.Sparse

/-!
Choose the frequency cap and prime-copy interval so that both truncation and averaging
errors are small.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

def cutD (v L : ℝ) := ⌈exp (v*L)⌉₊

variable {v e s u L : ℝ}

lemma cutD_pos (v L : ℝ) : 0 < cutD v L := Nat.ceil_pos.mpr (exp_pos _)

lemma cutD_size (hv : 0 < v) : ∀ᶠ L in atTop,
    exp ((v/2)*L) ≤ (cutD v L : ℝ)/2 ∧ (cutD v L : ℝ) ≤ exp (2*v*L) := by
  filter_upwards [exp_compare (show v/2 < v by linarith) 2 0 0,
    exp_compare (show v < 2*v by linarith) 2 0 0,eventually_ge_atTop 0] with L h h' hL
  simp only [pow_zero,mul_one,div_one] at h h'
  have hh : 1 ≤ exp (v*L) := one_le_exp (by positivity)
  rw [cutD]
  exact ⟨by linarith [Nat.le_ceil (exp (v*L))],
    by linarith [Nat.ceil_lt_add_one (exp_pos (v*L)).le]⟩

lemma choose_scales (hs : RangeOK s) (hu : 0 < u) :
    ∃ v e, 0 < v ∧ Narrow e ∧ 3*e < (2*s-1)*(v/2) ∧ 6*e + 8*v < u/2 := by
  have hp : 0 < 2*s-1 := by linarith [hs.twice]
  obtain ⟨e,he,h⟩ := choose_narrow (by positivity : 0 < (2*s-1)*(u/128))
  exact ⟨u/32,e,by positivity,he,by nlinarith,by nlinarith [hs.upper]⟩

lemma copy_tail (hs : RangeOK s) (hv : 0 < v) (h : 3*e < (2*s-1)*(v/2)) :
    ∀ᶠ L in atTop, exp (3*e*L) * packetTail s 1 (cutD v L) ≤ 1 := by
  let d := 2*s-1
  have hp : 0 < d := by unfold d;linarith [hs.twice]
  filter_upwards [cutD_size hv,exp_compare h (2/d) 0 0] with L hL he
  have ha := decay_anti hp.le (exp_pos _) hL.1
  rw [packetTail,one_pow,mul_one]
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right ha hp.le) (by norm_num : (0:ℝ)≤2)) (exp_pos _).le) ?_
  rw [decay,log_exp, neg_mul,exp_neg,← mul_assoc d]
  simp only [pow_zero,mul_one,div_one] at he
  change _ ≤ exp (d * (v/2) * L) at he
  rw [div_mul_eq_mul_div,div_le_iff₀ hp] at he
  change exp (3*e*L) * (2 * ((exp (d*(v/2)*L))⁻¹ / d)) ≤ 1
  field_simp
  ring_nf at he ⊢
  exact he

lemma copy_card (hv : 0 < v) (h : 6*e + 8*v < u/2) :
    ∀ᶠ L in atTop, 16 * (exp (3*e*L))^2 * (cutD v L:ℝ)^4 ≤ exp (u/2*L) := by
  filter_upwards [cutD_size hv,exp_compare h 16 0 0] with L hL he
  simp only [pow_zero,mul_one,div_one] at he
  refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hL.2 4)
    (by positivity : 0 ≤ 16 * (exp (3*e*L))^2)) ?_
  rw [mul_assoc,← exp_nat_mul,← exp_nat_mul,← exp_add]
  norm_num
  convert he using 3
  ring

end Dilation
