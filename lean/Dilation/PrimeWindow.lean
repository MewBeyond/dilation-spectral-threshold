import Dilation.PrimeAbel
import Dilation.Substitution

/-!
The middle prime interval is open on the left and closed on the right. The counting
weight is nonnegative and decreasing.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

def xLo (e b : ℝ) := exp ((1-e)*b)
def xHi (e b : ℝ) := exp ((1+e)*b)
def window (e b : ℝ) := primeBand (xLo e b) (xHi e b)
def core (s t x : ℝ) := decay s x * F (t*log x/decay s x)
def primeMain (s e b l : ℝ) := ∑ p ∈ window e b, core s (priceRate s b l) p

variable {s e b t x : ℝ} {p : ℕ}

lemma xLo_pos (e b : ℝ) : 0 < xLo e b := exp_pos _
lemma xHi_pos (e b : ℝ) : 0 < xHi e b := exp_pos _
lemma Narrow.gap (he : Narrow e) : 0 < 1-e := by linarith [he.le]
lemma Narrow.xLo_top (he : Narrow e) : Tendsto (xLo e) atTop atTop := exp_linear_top he.gap
lemma Narrow.xHi_top (he : Narrow e) : Tendsto (xHi e) atTop atTop :=
  exp_linear_top (add_pos zero_lt_one he.pos)

lemma Narrow.loHi (he : Narrow e) (hb : 0 < b) : xLo e b ≤ xHi e b := by
  unfold xLo xHi
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith [he.pos]) hb.le)

lemma window_ok (e b : ℝ) : Primes (window e b) := band_ok _ _

lemma mem_window : p ∈ window e b ↔ (p:ℝ) ∈ Set.Ioc (xLo e b) (xHi e b) ∧ Nat.Prime p :=
  mem_band (xLo_pos _ _).le (xHi_pos _ _).le

lemma core_nn (s : ℝ) (ht : 0 ≤ t) (hx : 1 ≤ x) : 0 ≤ core s t x :=
  mul_nonneg (decay_pos _ _).le (F_nn
    (div_nonneg (mul_nonneg ht (log_nonneg hx)) (decay_pos _ _).le))

lemma core_le (s : ℝ) (ht : 0 ≤ t) (hx : 1 ≤ x) : core s t x ≤ 2*decay s x := by
  rw [mul_comm 2]
  exact mul_le_mul_of_nonneg_left
    (F_le_two (div_nonneg (mul_nonneg ht (log_nonneg hx)) (decay_pos _ _).le)) (decay_pos _ _).le

lemma core_tail (s : ℝ) (ht : 0 < t) (hx : 1 < x) :
    core s t x ≤ decay (2*s) x / (t*log x) := by
  have hw := mul_pos ht (log_pos hx)
  refine le_trans (mul_le_mul_of_nonneg_left (F_le_inv (div_pos hw (decay_pos s _)))
    (decay_pos _ _).le) ?_
  rw [inv_div,← mul_div_assoc,decay,← exp_add,decay]
  exact le_of_eq (by ring_nf)

lemma core_anti (hs : 0 < s) (ht : 0 ≤ t) : AntitoneOn (core s t) (Set.Ioi 1) := by
  intro x hx y _ hxy
  have hp : 0 < x := zero_lt_one.trans hx
  have h := decay_anti hs.le hp hxy
  have hn := mul_nonneg ht (log_pos hx).le
  have h₁ := div_nonneg hn (decay_pos s x).le
  have h₂ : t*log x/decay s x ≤ t*log y/decay s y :=
    div_le_div₀ (hn.trans (mul_le_mul_of_nonneg_left (log_le_log hp hxy) ht))
      (mul_le_mul_of_nonneg_left (log_le_log hp hxy) ht)
      (decay_pos s y) h
  exact mul_le_mul h (F_anti h₁ h₂) (F_nn (h₁.trans h₂)) (decay_pos _ _).le

lemma decay_cont (s : ℝ) (hx : 0 < x) : ContinuousAt (decay s) x := by
  unfold decay
  fun_prop (disch := positivity)

lemma core_cont (s : ℝ) (ht : 0 < t) : ContinuousOn (core s t) (Set.Ioi 1) := by
  intro x hx
  have hp : 0 < x := zero_lt_one.trans hx
  apply ContinuousAt.continuousWithinAt
  unfold core
  refine (decay_cont s hp).mul ((F_at (div_pos (mul_pos ht (log_pos hx))
    (decay_pos s x))).comp (f := fun y => t * log y / decay s y) ?_)
  exact (continuousAt_const.mul (continuousAt_log hp.ne')).div
    (decay_cont s hp) (decay_pos _ _).ne'

end Dilation
