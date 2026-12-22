import Dilation.UniformTaylor
import Dilation.Correction

/-!
Compare the second-degree density polynomial with the numerator after clearing the full
Jacobian denominator.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

/-- The denominator is cleared before comparing the density polynomials. -/
def warp (s w v : ℝ) := w + q s * (v * log (1+w))

def spread (s w v : ℝ) := (1+w) + q s*v

def transPoly (s u v : ℝ) := 1 + (-q s)*(u+v) +
  (q s*(q s+1)/2)*(u*u) + (q s*(2*q s+1))*(u*v) + q s^2*(v*v)

def warpCost (s : ℝ) := 1 + 7*|q s| * (7*1*2)
def polyCost (s : ℝ) :=
  let m := warpCost s
  |(1:ℝ)| + 7*|-q s| * (m+1) + 7*|q s*(q s+1)/2| * (7*m*m) +
    7*|q s*(2*q s+1)| * (7*m*1) + 7*|q s^2| * (7*1*1)

def denomCost (s : ℝ) := |(1:ℝ)| + 1 + 7*|q s| * 1
def numerCost (s : ℝ) := 7*Quad.expBound (7*|-q s| * 2)*(|(1:ℝ)| + 1)
def warpBound (s : ℝ) := numerCost s + 7*polyCost s*denomCost s

variable {r s x y : ℝ}

lemma warp_quad (hr : Small r) (hu : r ≤ 1/4) (hx : |x| ≤ 1) (hy : |y| ≤ 1) (s : ℝ) :
    Quad r (warp s (r*x) (r*y)) 0 x (q s*(x*y)) (warpCost s) := by
  have hw := Quad.logarithm hr (by linarith) hx
  exact ((Quad.linear hr hx).add (((Quad.linear hr hy).mul hw hr).scale (q s) hr)).congr
    rfl (by ring) (by ring) (by ring)

lemma trans_quad (hr : Small r) (hu : r ≤ 1/4) (hx : |x| ≤ 1) (hy : |y| ≤ 1) (s : ℝ) :
    Quad r (transPoly s (warp s (r*x) (r*y)) (r*y))
      1 (-q s*(x+y)) (q s*(q s+1)/2*x^2+q s*(q s+1)*(x*y)+q s^2*y^2) (polyCost s) := by
  have u := warp_quad hr hu hx hy s
  have v := Quad.linear hr hy
  have A := (u.add v).scale (-q s) hr
  have B := (u.mul u hr).scale (q s*(q s+1)/2) hr
  have D := (u.mul v hr).scale (q s*(2*q s+1)) hr
  have E := (v.mul v hr).scale (q s^2) hr
  exact (((((Quad.const r hr.nn 1).add A).add B).add D).add E).congr
    rfl (by ring) (by ring) (by ring)

lemma spread_quad (hr : Small r) (hx : |x| ≤ 1) (hy : |y| ≤ 1) (s : ℝ) :
    Quad r (spread s (r*x) (r*y)) 1 (x+q s*y) 0 (denomCost s) := by
  exact (((Quad.const r hr.nn 1).add (Quad.linear hr hx)).add
    ((Quad.linear hr hy).scale (q s) hr)).congr rfl (by ring) (by ring) (by ring)

lemma numer_quad (hr : Small r) (hu : r ≤ 1/4) (hx : |x| ≤ 1) (hs : RangeOK s) :
    Quad r (exp (-q s*log (1+r*x)) * (1+r*x))
      1 ((1-q s)*x) (q s*(q s-1)*x^2/2) (numerCost s) := by
  have hw : |r*x| ≤ r := (abs_prod (abs_of_nonneg hr.nn).le hx).trans_eq (mul_one _)
  have hl := log_linear (hw.trans (by linarith))
  have ht : |-q s*log (1+r*x)| ≤ 1 := (abs_prod
    (show |-q s| ≤ 2 by rw [abs_neg,abs_of_pos hs.q_pos];exact hs.q_ub.le) hl).trans
      (by linarith)
  have H := (Quad.logarithm hr (by linarith) hx).scale (-q s) hr
  rw [mul_zero] at H
  exact ((H.exponential hr ht).mul ((Quad.const r hr.nn 1).add
    (Quad.linear hr hx)) hr).congr rfl (by ring) (by ring) (by ring)

lemma warp_error (hr : Small r) (hu : r ≤ 1/4) (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (hs : RangeOK s) :
    |exp (-q s*log (1+r*x)) * (1+r*x) -
      transPoly s (warp s (r*x) (r*y)) (r*y) * spread s (r*x) (r*y)| ≤ warpBound s*r^3 :=
  (numer_quad hr hu hx hs).diff
    (((trans_quad hr hu hx hy s).mul (spread_quad hr hx hy s) hr).congr
      rfl (by ring) (by ring) (by ring))

end Dilation
