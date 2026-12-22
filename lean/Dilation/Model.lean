import Dilation.Jets
import Dilation.Correction

/-!
Complete the square in the moving price. The quadratic loss includes the displacement of
the optimizer.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

/-- Scalar approximation, parametrized by the reciprocal of log log N. -/
def model (s t l : ℝ) := mainTerm s l + t*A₁ s l + (t*t)*A₂ s l
def optimum (s t : ℝ) := C s + t*firstTerm s + t^2*secondTerm s

variable {s : ℝ}

lemma leadJ_jet (hs : RangeOK s) (l : ℝ) :
    Jet l (leadJ s) (-alpha s * leadJ s l) (alpha s^2/2*leadJ s l) := by
  have ht := Jet.scaled_exp (show |-alpha s| ≤ 1 by
    rw [abs_neg,abs_of_pos hs.a_pos]; exact hs.a_mem.2.le) l
  have he : leadJ s = (fun y => q s * exp (-alpha s*y) * H (alpha s)) := rfl
  rw [he]
  exact ((ht.scale (q s)).mul (Jet.const l (H (alpha s)))).congr (by ring) (by ring)

lemma main_jet (hs : RangeOK s) : Jet (ell s) (mainTerm s) 0 (bend s/2) := by
  exact ((Jet.exponential _).add (leadJ_jet hs _)).congr
    (by rw [stationarity hs];ring) (by rw [bend_eq hs];ring)

lemma mean_jet (s l : ℝ) : Jet l (uMean s) (-q s) 0 := by
  have he : uMean s = (fun y => q s * (meanLog (alpha s) + -1*y)) := by
    funext x
    unfold uMean
    ring
  rw [he]
  exact (((Jet.const l _).add ((Jet.coord l).scale (-1))).scale (q s)).congr (by ring) (by ring)

lemma A₁_jet (hs : RangeOK s) (l : ℝ) :
    ∃ c, Jet l (A₁ s) (slope₁ s l) c := by
  have hg := (((mean_jet s l).add (Jet.const l 1)).scale (-q s))
  have h := (leadJ_jet hs l).mul hg
  exact ⟨_,h.congr (by unfold slope₁ A₁ pLin;ring) rfl⟩

lemma A₂_jet (hs : RangeOK s) (l : ℝ) :
    ∃ b c, Jet l (A₂ s) b c := by
  have hu := mean_jet s l
  let a := q s*(q s+1)/2
  let b := q s*(2*q s+1)
  let c := q s^2 + q s*(q s+1)*q s^2 * varLog (alpha s)/2
  have he : A₂ s = (fun y => leadJ s y * (a*(uMean s y*uMean s y)+b*uMean s y+c)) := by
    funext x
    unfold a b c A₂ pQuad
    ring
  rw [he]
  exact ⟨_,_,(leadJ_jet hs l).mul ((((hu.mul hu).scale a).add (hu.scale b)).add
    (Jet.const l c))⟩

lemma square_shift (hs : RangeOK s) (t y : ℝ) :
    C s + t*firstTerm s + bend s/2*y^2 + t*slope₁ s (ell s)*y + A₂ s (ell s)*t^2 =
      optimum s t + bend s/2*(y-shift s*t)^2 := by
  unfold optimum secondTerm shift
  have := bend_pos hs
  field_simp
  ring

lemma model_expansion (hs : RangeOK s) :
    ∃ M > 0, ∀ d t : ℝ, 0 < t → |d|+t ≤ 1 →
      |model s t (ell s+d) - (optimum s t + bend s/2*(d-shift s*t)^2)| ≤ M*(|d|+t)^3 := by
  obtain ⟨B,h⟩ := main_jet hs
  obtain ⟨c,D,h₁⟩ := A₁_jet hs (ell s)
  obtain ⟨e,f,E,h₂⟩ := A₂_jet hs (ell s)
  let W := B+7*1*D+7*(7*1*1)*E
  refine ⟨|W|+1,by positivity,fun d t ht hu => ?_⟩
  let r := |d|+t
  have hp : 0 < r := by unfold r;positivity
  have hr : Small r := ⟨hp.le,hu⟩
  let x := d/r
  let y := t/r
  have hx : |x| ≤ 1 := by
    rw [show x = d/r from rfl,abs_div,abs_of_pos hp,div_le_one hp];exact le_add_of_nonneg_right ht.le
  have hy : |y| ≤ 1 := by
    rw [show y = t/r from rfl,abs_div,abs_of_pos hp,div_le_one hp,abs_of_pos ht]
    exact le_add_of_nonneg_left (abs_nonneg _)
  have ht' := Quad.linear hr hy
  have hQ := ((h r x hr hx).add (ht'.mul (h₁ r x hr hx) hr)).add
    ((ht'.mul ht' hr).mul (h₂ r x hr hx) hr)
  have hv : Quad r (model s (r*y) (ell s+r*x)) (C s) (firstTerm s*y)
      (bend s/2*x^2 + y*slope₁ s (ell s)*x + A₂ s (ell s)*y^2) W :=
    hQ.congr rfl (by unfold C;ring) (by unfold firstTerm;ring) (by ring)
  have H := hv.err
  rw [show C s + firstTerm s*y*r +
      (bend s/2*x^2 + y*slope₁ s (ell s)*x + A₂ s (ell s)*y^2)*r^2 =
      C s + r*y*firstTerm s + bend s/2*(r*x)^2 + r*y*slope₁ s (ell s)*(r*x) +
        A₂ s (ell s)*(r*y)^2 by ring,square_shift hs,
    show r*x = d from mul_div_cancel₀ _ hp.ne', show r*y=t from mul_div_cancel₀ _ hp.ne'] at H
  exact H.trans (mul_le_mul_of_nonneg_right (by linarith [le_abs_self W]) (pow_nonneg hp.le _))

end Dilation
