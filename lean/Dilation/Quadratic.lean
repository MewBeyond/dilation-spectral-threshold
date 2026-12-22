import Dilation.Base

/-!
Uniform algebra of quadratic approximations with explicit bounds for all products in the
cubic remainder.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

/-- A second-order expansion with a uniform cubic error. The bound includes
all three displayed coefficients and the original value. -/
structure Quad (r x a b c M : ℝ) : Prop where
  whole : |x| ≤ M
  c₀ : |a| ≤ M
  c₁ : |b| ≤ M
  c₂ : |c| ≤ M
  err : |x - (a + b*r + c*r^2)| ≤ M*r^3

structure Small (r : ℝ) : Prop where
  nn : 0 ≤ r
  le : r ≤ 1

variable {r x y a b c d e f M N : ℝ}

lemma abs_pair {u v : ℝ} (hx : |x| ≤ u) (hy : |y| ≤ v) : |x+y| ≤ u+v :=
  (abs_add_le _ _).trans (add_le_add hx hy)

lemma abs_prod {u v : ℝ} (hx : |x| ≤ u) (hy : |y| ≤ v) : |x*y| ≤ u*v := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

namespace Quad

lemma nn (h : Quad r x a b c M) : 0 ≤ M := (abs_nonneg _).trans h.whole

lemma congr (h : Quad r x a b c M) {x' a' b' c' : ℝ}
    (hw : x = x') (h₀ : a = a') (h₁ : b = b') (h₂ : c = c') :
    Quad r x' a' b' c' M := by subst x' a' b' c'; exact h

lemma const (r : ℝ) (hr : 0 ≤ r) (x : ℝ) : Quad r x x 0 0 |x| :=
  ⟨le_rfl,le_rfl,by simp,by simp,by simpa using (show 0 ≤ |x| * r^3 by positivity)⟩

lemma linear (hr : Small r) (hx : |x| ≤ 1) : Quad r (r*x) 0 x 0 1 := by
  have := hr.nn
  refine ⟨?_,by simp,hx,by simp,?_⟩
  · exact (abs_prod (by simpa [abs_of_nonneg hr.nn] using hr.le : |r| ≤ 1) hx).trans_eq (one_mul _)
  · rw [mul_comm r];simp [this]

lemma add (h : Quad r x a b c M) (k : Quad r y d e f N) :
    Quad r (x+y) (a+d) (b+e) (c+f) (M+N) := by
  refine ⟨abs_pair h.whole k.whole,abs_pair h.c₀ k.c₀,abs_pair h.c₁ k.c₁,
    abs_pair h.c₂ k.c₂,?_⟩
  convert abs_pair h.err k.err using 1
  · congr 1;ring
  · ring

lemma poly (h : Quad r x a b c M) (hr : Small r) :
    |a+b*r+c*r^2| ≤ 3*M := by
  have hb : |r| ≤ 1 := (abs_of_nonneg hr.nn).le.trans hr.le
  have hc : |r^2| ≤ 1 := by rw [sq];exact (abs_prod hb hb).trans_eq (one_mul _)
  exact (abs_pair (abs_pair h.c₀ (abs_prod h.c₁ hb)) (abs_prod h.c₂ hc)).trans_eq (by ring)

lemma mul (h : Quad r x a b c M) (k : Quad r y d e f N) (hr : Small r) :
    Quad r (x*y) (a*d) (a*e+b*d) (a*f+b*e+c*d) (7*M*N) := by
  have hn := mul_nonneg h.nn k.nn
  refine ⟨(abs_prod h.whole k.whole).trans (by linarith),
    (abs_prod h.c₀ k.c₀).trans (by linarith),
    (abs_pair (abs_prod h.c₀ k.c₁) (abs_prod h.c₁ k.c₀)).trans (by linarith),
    (abs_pair (abs_pair (abs_prod h.c₀ k.c₂) (abs_prod h.c₁ k.c₁))
      (abs_prod h.c₂ k.c₀)).trans (by linarith),?_⟩
  have hm := abs_pair (abs_pair (abs_prod h.c₁ k.c₂) (abs_prod h.c₂ k.c₁))
    (abs_prod (abs_prod h.c₂ k.c₂) ((abs_of_nonneg hr.nn).le.trans hr.le))
  have hr₃ : |r^3| ≤ r^3 := (abs_of_nonneg (pow_nonneg hr.nn _)).le
  convert abs_pair (abs_pair (abs_prod h.err k.whole) (abs_prod (h.poly hr) k.err))
    (abs_prod hm hr₃) using 1
  · congr 1;ring
  · ring

end Quad

end Dilation
