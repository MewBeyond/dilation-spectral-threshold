import Dilation.Integrated
import Dilation.Optimum

/-!
Rational enclosures of the two constants. The only transcendental comparisons use
elementary exponential inequalities.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

lemma exp_for_left : exp (11/8) < 101/25 := by
  calc
    exp (11/8) = exp (11/512)^64 := by rw [←exp_nat_mul];norm_num
    _ ≤ (1/(1-11/512))^64 := pow_le_pow_left₀ (exp_pos _).le
      (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)) _
    _ < _ := by norm_num

lemma exp_for_right : 9/2 < exp (31/20) := by
  calc
    (9:ℝ)/2 < (31/640+1)^32 := by norm_num
    _ ≤ exp (31/640)^32 := pow_le_pow_left₀ (by norm_num) (add_one_le_exp _) _
    _ = _ := by rw [←exp_nat_mul];norm_num

lemma sign_at_left : Phi (7/12) < 0 := by
  have ha : (7/12:ℝ) ∈ Set.Ioo (0:ℝ) 1 := by constructor <;> norm_num
  have lo := (H_enclosure ha).1
  have hi := (moment_enclosure ha).2
  norm_num [leftVal,rightVal] at lo hi
  have hp := H_pos ha
  have hu : 1+(1+7/12)*meanLog (7/12) < 11/8 := by
    unfold meanLog
    field_simp
    linarith
  have hv : 11/8 < log (7/12*(1+7/12)*H (7/12)) :=
    (lt_log_iff_exp_lt (by positivity)).mpr (exp_for_left.trans_le (by linarith))
  exact sub_neg.mpr (hu.trans hv)

lemma sign_at_right : 0 < Phi (3/5) := by
  have ha : (3/5:ℝ) ∈ Set.Ioo (0:ℝ) 1 := by constructor <;> norm_num
  have hi := (H_enclosure ha).2
  have lo := (moment_enclosure ha).1
  norm_num [leftVal,rightVal] at lo hi
  have hp := H_pos ha
  have hu : 31/20 < 1+(1+3/5)*meanLog (3/5) := by
    unfold meanLog
    field_simp
    linarith
  have hv : log (3/5*(1+3/5)*H (3/5)) < 31/20 :=
    (log_lt_iff_lt_exp (by positivity)).mpr (lt_of_le_of_lt (by linarith) exp_for_right)
  exact sub_pos.mpr (hv.trans hu)

theorem crossing_bracket : 5/8 < s₀ ∧ s₀ < 12/19 := by
  have hl : 7/12 < a₀ := (Phi_strict.lt_iff_lt
    (by constructor <;> norm_num) a₀_mem).mp (Phi_zero.symm ▸ sign_at_left)
  have hu : a₀ < 3/5 := (Phi_strict.lt_iff_lt a₀_mem
    (by constructor <;> norm_num)).mp (Phi_zero.symm ▸ sign_at_right)
  unfold s₀
  have hp : 0 < 1 + a₀ := by linarith
  rw [lt_div_iff₀ hp,div_lt_iff₀ hp]
  constructor <;> linarith

lemma special_fourth : (C (3/4))^4 = 4^4 * (4/9 * H (1/3))^3 := by
  have hs : RangeOK (3/4) := by constructor <;> norm_num
  have ha : alpha (3/4) = 1/3 := by norm_num [alpha,q]
  have ht := stationarity hs
  rw [ha] at ht
  have hc : C (3/4) = 4 * exp (ell (3/4)) := by unfold C mainTerm;linarith
  have hj : J (3/4) 1 = 4/3 * H (1/3) := by
    simpa [leadJ,scaleJ,ha,q,show 1/(3/4:ℝ) = 4/3 by norm_num] using (J_eq hs 0).2
  have hp : 0 < H (1/3) := H_pos (by constructor <;> norm_num)
  rw [hc,cstar_formula hs,hj,ha,←mul_assoc (1/3:ℝ),show 1/3*(4/3:ℝ)=4/9 by norm_num,
    mul_pow,←rpow_mul_natCast (by positivity),show 3/4*(↑(4:ℕ):ℝ) = ↑(3:ℕ) by norm_num,
    rpow_natCast]

theorem edge_bracket : 8 < C (3/4) ∧ C (3/4) < 25/3 := by
  have ha : (1/3:ℝ) ∈ Set.Ioo (0:ℝ) 1 := by constructor <;> norm_num
  obtain ⟨hl,hu⟩ := H_enclosure ha
  have hp := H_pos ha
  have ht : 0 < C (3/4) := C_pos (by constructor <;> norm_num)
  rw [←pow_lt_pow_iff_left₀ (by norm_num) ht.le (by decide : 4 ≠ 0),
    ←pow_lt_pow_iff_left₀ ht.le (by norm_num) (by decide : 4 ≠ 0),special_fourth]
  norm_num [leftVal,rightVal] at hl hu
  constructor
  · have hm := pow_le_pow_left₀ (by norm_num) hl 3
    linarith
  · have hm := pow_le_pow_left₀ hp.le hu 3
    linarith

end Dilation
