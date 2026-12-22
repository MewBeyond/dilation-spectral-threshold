import Dilation.Quadratic

/-!
Elementary exponential and logarithm estimates with bounded errors for the change of
variables.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

variable {r x a b c M : ℝ}

lemma exp_cubic (hx : |x| ≤ 1) : |exp x - (1+x+x^2/2)| ≤ |x|^3 := by
  have h := Real.exp_bound hx (n := 3) (by norm_num)
  norm_num [sum_range_succ,Nat.factorial] at h
  exact h.trans (by nlinarith [pow_nonneg (abs_nonneg x) 3])

lemma log_quad (hx : |x| ≤ 1/2) :
    |log (1+x) - (x-x^2/2)| ≤ 2*|x|^3 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := -x) (by rw [abs_neg]; linarith) 2
  norm_num [sum_range_succ] at h
  rw [show log (1+x)-(x-x^2/2) = -x+x^2/2+log (1+x) by ring]
  refine h.trans ((div_le_iff₀ (by linarith : 0 < 1 - |x|)).mpr ?_)
  nlinarith [mul_le_mul_of_nonneg_left hx (pow_nonneg (abs_nonneg x) 3)]

lemma log_linear (hx : |x| ≤ 1/2) : |log (1+x)| ≤ 2*|x| := by
  have h := Real.abs_log_sub_add_sum_range_le (x := -x) (by rw [abs_neg]; linarith) 0
  norm_num at h
  refine h.trans ((div_le_iff₀ (by linarith : 0 < 1 - |x|)).mpr ?_)
  nlinarith [abs_nonneg x]

namespace Quad

lemma change (h : Quad r x a b c M) {y N : ℝ} (hr : Small r) (hn : 0 ≤ N)
    (hxy : |y-x| ≤ N*r^3) : Quad r y a b c (M+N) := by
  have hu : r^3 ≤ 1 := pow_le_one₀ hr.nn hr.le
  refine ⟨?_,by linarith [h.c₀],by linarith [h.c₁],by linarith [h.c₂],?_⟩
  · have hy := abs_pair hxy h.whole
    rw [sub_add_cancel] at hy
    nlinarith
  · rw [add_mul]
    linarith only [abs_sub_le y x (a+b*r+c*r^2),hxy,h.err]

lemma from_zero (h : Quad r x 0 b c M) (hr : Small r) : |x| ≤ 3*M*r := by
  have hu := (abs_of_nonneg hr.nn).le
  have h₁ := abs_pair (abs_prod h.c₁ hu) (abs_prod h.c₂ (abs_prod hu hu))
  rw [← sq] at h₁
  have h₂ := h.err
  rw [zero_add] at h₂
  have h₃ := abs_pair h₂ h₁
  rw [sub_add_cancel] at h₃
  have hr₂ := mul_le_of_le_one_right hr.nn hr.le
  have hr₃ : r^3 ≤ r := by nlinarith [mul_le_mul_of_nonneg_right hr₂ hr.nn]
  nlinarith only [h₃,mul_le_mul_of_nonneg_left hr₂ h.nn,mul_le_mul_of_nonneg_left hr₃ h.nn]

def expBound (M : ℝ) := |(1:ℝ)|+M+7*|(1:ℝ)/2| *(7*M*M)+(3*M)^3

lemma exponential (h : Quad r x 0 b c M) (hr : Small r) (hx : |x| ≤ 1) :
    Quad r (exp x) 1 b (c+b^2/2) (expBound M) := by
  have hm := h.nn
  have H := ((const r hr.nn 1).add h).add
    ((const r hr.nn (1/2)).mul (h.mul h hr) hr)
  have H' := H.change (y := exp x) (N := (3*M)^3) hr (by positivity) (by
    rw [show 1+x+1/2*(x*x) = 1+x+x^2/2 by ring,← mul_pow]
    exact (exp_cubic hx).trans (pow_le_pow_left₀ (abs_nonneg x) (h.from_zero hr) 3))
  exact H'.congr rfl (by ring) (by ring) (by ring)

lemma logarithm (hr : Small r) (hr' : r ≤ 1/2) (hx : |x| ≤ 1) :
    Quad r (log (1+r*x)) 0 x (-(x^2/2)) 2 := by
  have hw : |r*x| ≤ r := (abs_prod (abs_of_nonneg hr.nn).le hx).trans_eq (mul_one _)
  have hu := hw.trans hr'
  refine ⟨(log_linear hu).trans (by linarith), by norm_num, by linarith,?_,?_⟩
  · rw [abs_neg,abs_of_nonneg (by positivity : 0 ≤ x^2/2)]
    nlinarith [sq_abs x,abs_nonneg x]
  · rw [show 0+x*r+ -(x^2/2)*r^2 = r*x-(r*x)^2/2 by ring]
    exact (log_quad hu).trans (by gcongr)

end Quad

lemma Quad.scale (k : ℝ) (hr : Small r) (h : Quad r x a b c M) :
    Quad r (k*x) (k*a) (k*b) (k*c) (7*|k| * M) :=
  ((Quad.const r hr.nn k).mul h hr).congr rfl rfl (by ring) (by ring)

lemma Quad.diff {y N : ℝ} (h : Quad r x a b c M) (g : Quad r y a b c N) :
    |x-y| ≤ (M+N)*r^3 := by
  rw [add_mul]
  have := abs_sub_le x (a+b*r+c*r^2) y
  rw [abs_sub_comm (a+b*r+c*r^2) y] at this
  linarith only [this,h.err,g.err]

lemma Quad.motion (k : ℝ) (hr : Small r) (hx : |x| ≤ 1) (hk : |k| * r ≤ 1) :
    Quad r (exp (k*(r*x))) 1 (k*x) ((k*x)^2/2) (Quad.expBound (7*|k| * 1)) := by
  have ht : |k*(r*x)| ≤ 1 := (abs_prod le_rfl
    ((abs_prod (abs_of_nonneg hr.nn).le hx).trans_eq (mul_one _))).trans hk
  have H := (Quad.linear hr hx).scale k hr
  rw [mul_zero] at H
  simpa only [zero_add] using H.exponential hr ht

end Dilation
