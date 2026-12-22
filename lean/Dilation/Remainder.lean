import Dilation.Waves

/-!
A positive continuous remainder records where small normalized values persist. A bounded
hit function removes at most half at each step.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

/-- Weight of the points still to be hit. Its integral may be very small. -/
structure Residue where
  r : Torus → ℝ
  cont : Continuous r
  pos : ∀ x, 0 < r x
  small : ∀ x, r x ≤ 1
  live : 0 < ∫ x, r x ∂haar

def Residue.size (R : Residue) := ∫ x, R.r x ∂haar
def full : Residue where
  r _ := 1
  cont := continuous_const
  pos _ := one_pos
  small _ := le_rfl
  live := by simp

def hit (z : ℝ) := min (1/2) (max 0 (z^2 - 1/16))

lemma hit_cont : Continuous hit := by unfold hit; fun_prop

lemma hit_nn (z : ℝ) : 0 ≤ hit z := le_min (by norm_num) (le_max_left ..)
lemma hit_cap (z : ℝ) : hit z ≤ 1/2 := min_le_left ..
lemma hit_zero {z : ℝ} (hz : |z| ≤ 1/4) : hit z = 0 := by
  have h := (abs_le.mp hz)
  rw [hit,max_eq_left (by nlinarith [h.1,h.2]),min_eq_right (by norm_num)]

lemma hit_minor {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (z : ℝ) :
    t * (z^2-1/16) - t^2 * z^4 ≤ hit z := by
  refine le_min ?_ ?_
  · nlinarith [sq_nonneg (t*z^2 - 1/2)]
  · have h : t * (z^2-1/16) ≤ max 0 (z^2-1/16) :=
      (mul_le_mul_of_nonneg_left (le_max_right ..) ht).trans
        (mul_le_of_le_one_left (le_max_left ..) ht')
    exact (sub_le_self _ (by positivity)).trans h

namespace Residue

variable (R : Residue) {p : Torus → ℝ}

lemma size_pos : 0 < R.size := R.live

lemma size_le : R.size ≤ 1 := by
  simpa using integral_mono (int_cont R.cont) (integrable_const (1:ℝ)) R.small

def gain (p : Torus → ℝ) := ∫ x, R.r x * hit (p x) ∂haar

lemma gain_le (hp : Continuous p) : R.gain p ≤ R.size / 2 := by
  have hh := integral_mono (int_cont (R.cont.mul (hit_cont.comp hp)))
    (int_cont (R.cont.mul (continuous_const (y := (1/2:ℝ)))))
    (fun x => mul_le_mul_of_nonneg_left (hit_cap (p x)) (R.pos x).le)
  unfold gain size
  simpa [Function.comp_def,integral_mul_const,div_eq_mul_inv] using hh

def after (hp : Continuous p) : Residue where
  r x := R.r x - R.r x * hit (p x)
  cont := R.cont.sub (R.cont.mul (hit_cont.comp hp))
  pos x := sub_pos.mpr (mul_lt_of_lt_one_right (R.pos x) ((hit_cap _).trans_lt (by norm_num)))
  small x := (sub_le_self _ (mul_nonneg (R.pos x).le (hit_nn _))).trans (R.small x)
  live := by
    refine (integral_sub (int_cont R.cont) (int_cont (R.cont.mul (hit_cont.comp hp)))) ▸ ?_
    exact sub_pos.mpr ((R.gain_le hp).trans_lt (half_lt_self R.live))

lemma after_size (hp : Continuous p) : (R.after hp).size = R.size - R.gain p :=
  integral_sub (int_cont R.cont) (int_cont (R.cont.mul (hit_cont.comp hp)))

lemma gain_law (hp : Continuous p) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    t * ((∫ x, R.r x * (p x)^2 ∂haar) - R.size/16) -
      t^2 * (∫ x, (p x)^4 ∂haar) ≤ R.gain p := by
  have hc := R.cont
  rw [size,← integral_div,← integral_sub (int_cont (by fun_prop)) (int_cont (by fun_prop)),
    ← integral_const_mul,← integral_const_mul,
    ← integral_sub (int_cont (by fun_prop)) (int_cont (by fun_prop)),gain]
  apply integral_mono (int_cont (by fun_prop)) (int_cont (R.cont.mul (hit_cont.comp hp)))
  intro x
  have h := mul_le_mul_of_nonneg_left (hit_minor ht ht' (p x)) (R.pos x).le
  dsimp
  nlinarith only [h,mul_le_mul_of_nonneg_right (R.small x) (by positivity : 0 ≤ t^2 * p x ^ 4)]

end Residue

end Dilation
