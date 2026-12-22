import Dilation.Optimum

/-!
Differentiate in log price. Reoptimizing subtracts a square from the second correction,
whose remaining sign is certified at the crossing.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

def uMean (s l : ℝ) := q s * (meanLog (alpha s) - l)

def pLin (s u : ℝ) := -q s * (u+1)
def pQuad (s u : ℝ) := q s*(q s+1)*u^2/2 + q s*(2*q s+1)*u + q s^2

def A₁ (s l : ℝ) := leadJ s l * pLin s (uMean s l)
def A₂ (s l : ℝ) := leadJ s l *
  (pQuad s (uMean s l) + q s*(q s+1)*q s^2 * varLog (alpha s)/2)
def slope₁ (s l : ℝ) := -alpha s * A₁ s l + q s^2 * leadJ s l
def bend (s : ℝ) := alpha s * q s * leadJ s (ell s)
def firstTerm (s : ℝ) := A₁ s (ell s)
def secondTerm (s : ℝ) := A₂ s (ell s) - slope₁ s (ell s)^2 / (2 * bend s)
def shift (s : ℝ) := -slope₁ s (ell s) / bend s

variable {s : ℝ}

lemma leadJ_deriv (s l : ℝ) : HasDerivAt (leadJ s) (-alpha s * leadJ s l) l := by
  convert (((((hasDerivAt_id' l).const_mul (-alpha s)).exp).const_mul (q s)).mul_const
    (H (alpha s))) using 1
  unfold leadJ scaleJ
  ring

lemma A₁_deriv (s l : ℝ) : HasDerivAt (A₁ s) (slope₁ s l) l := by
  have he := (((((hasDerivAt_id' l).const_sub (meanLog (alpha s))).const_mul (q s)).add_const
    1).const_mul (-q s))
  convert (leadJ_deriv s l).mul he using 1
  unfold slope₁ A₁ pLin uMean
  ring

lemma bend_pos (hs : RangeOK s) : 0 < bend s :=
  mul_pos (mul_pos hs.a_pos hs.q_pos) (leadJ_pos hs _)

lemma bend_eq (hs : RangeOK s) :
    bend s = exp (ell s) + alpha s^2 * leadJ s (ell s) := by
  rw [stationarity hs,bend]
  linear_combination -alpha s * leadJ s (ell s) * q_eq s

lemma uMean_eq (hs : RangeOK s) :
    uMean s (ell s) + 1 = Phi (alpha s) := by
  rw [uMean, Phi, q_eq]
  linarith [q_ell hs]

lemma firstTerm_eq (hs : RangeOK s) : firstTerm s = -q s * leadJ s (ell s) * Phi (alpha s) := by
  rw [firstTerm, A₁,pLin,uMean_eq hs]
  ring

lemma firstTerm_neg (hs : RangeOK s) (h : s < s₀) : firstTerm s < 0 := by
  rw [firstTerm_eq hs]
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos hs.q_pos)
    (leadJ_pos hs _)) (Phi_sign_lt hs h)

lemma firstTerm_pos (hs : RangeOK s) (h : s₀ < s) : 0 < firstTerm s := by
  rw [firstTerm_eq hs]
  exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (neg_neg_of_pos hs.q_pos)
    (leadJ_pos hs _)) (Phi_sign_gt hs h)

lemma firstTerm_zero : firstTerm s₀ = 0 := by
  rw [firstTerm_eq s₀_range,alpha_s₀,Phi_zero,mul_zero]

lemma second_at_zero (hs : RangeOK s) (hz : Phi (alpha s) = 0) :
    secondTerm s = q s * leadJ s (ell s) / 2 *
      ((q s+1)*(q s^2 * varLog (alpha s)-1) - q s^2/alpha s) := by
  have he : uMean s (ell s) = -1 := by linarith [uMean_eq hs]
  have h₁ := hs.q_pos
  have h₂ := hs.a_pos
  have h₃ := leadJ_pos hs (ell s)
  unfold secondTerm slope₁ A₁ A₂ bend
  rw [he]
  unfold pLin pQuad
  field_simp
  ring

lemma secondTerm_pos : 0 < secondTerm s₀ := by
  have hz : Phi (alpha s₀) = 0 := by rw [alpha_s₀,Phi_zero]
  rw [second_at_zero s₀_range hz]
  have hs := s₀_range
  have hq := hs.q_pos
  have ha := hs.a_pos
  have hu := hs.a_mem.2
  have hv := curvature hs.a_mem
  refine mul_pos (div_pos (mul_pos hq (leadJ_pos hs _)) (by norm_num)) (lt_of_lt_of_le
    (b := (q s₀+1)*(q s₀^2*(1/alpha s₀^2)-1)-q s₀^2/alpha s₀) ?_ ?_)
  · rw [← q_eq]
    field_simp
    nlinarith [mul_nonneg (sq_nonneg (alpha s₀)) (sub_nonneg.mpr hu.le)]
  · gcongr

end Dilation
