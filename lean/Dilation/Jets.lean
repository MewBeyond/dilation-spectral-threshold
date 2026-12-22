import Dilation.UniformTaylor

/-!
Scalar Taylor estimates at the stationary log price with cubic error and no smoothness
assumption on a minimized error term.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

/-- Quadratic Taylor data on a unit interval about a fixed point. -/
def Jet (l : ℝ) (f : ℝ → ℝ) (b c : ℝ) : Prop :=
  ∃ M, ∀ r x : ℝ, Small r → |x| ≤ 1 →
    Quad r (f (l+r*x)) (f l) (b*x) (c*x^2) M

namespace Jet

variable {l b c d e : ℝ} {f g : ℝ → ℝ}

lemma congr (h : Jet l f b c) {d e : ℝ} (hb : b = d) (hc : c = e) : Jet l f d e := hb ▸ hc ▸ h

lemma const (l a : ℝ) : Jet l (fun _ => a) 0 0 :=
  ⟨|a|,fun r _ hr _ => (Quad.const r hr.nn a).congr rfl rfl (by ring) (by ring)⟩

lemma coord (l : ℝ) : Jet l (fun y => y) 1 0 :=
  ⟨|l|+1,fun r _ hr hx => ((Quad.const r hr.nn l).add
    (Quad.linear hr hx)).congr rfl (by ring) (by ring) (by ring)⟩

lemma add (hf : Jet l f b c) (hg : Jet l g d e) :
    Jet l (fun y => f y + g y) (b+d) (c+e) := by
  obtain ⟨M,h⟩ := hf
  obtain ⟨N,k⟩ := hg
  exact ⟨M+N,fun r x hr hx => ((h r x hr hx).add (k r x hr hx)).congr
    rfl rfl (by ring) (by ring)⟩

lemma scale (a : ℝ) (hf : Jet l f b c) : Jet l (fun y => a*f y) (a*b) (a*c) := by
  obtain ⟨M,h⟩ := hf
  exact ⟨7*|a| * M,fun r x hr hx => ((h r x hr hx).scale a hr).congr
    rfl rfl (by ring) (by ring)⟩

lemma mul (hf : Jet l f b c) (hg : Jet l g d e) :
    Jet l (fun y => f y * g y) (f l*d+b*g l) (f l*e+b*d+c*g l) := by
  obtain ⟨M,h⟩ := hf
  obtain ⟨N,k⟩ := hg
  exact ⟨7*M*N,fun r x hr hx => ((h r x hr hx).mul (k r x hr hx) hr).congr
    rfl rfl (by ring) (by ring)⟩

lemma scaled_exp (hk : |b| ≤ 1) (l : ℝ) : Jet l (fun y => exp (b*y))
    (b*exp (b*l)) (b^2/2*exp (b*l)) := by
  refine ⟨7*|exp (b*l)| * Quad.expBound (7*|b| * 1),fun r x hr hx => ?_⟩
  have h := Quad.motion b hr hx ((mul_le_of_le_one_right (abs_nonneg b) hr.le).trans hk)
  exact (h.scale (exp (b*l)) hr).congr
    (by dsimp only;rw [mul_add,exp_add]) (by ring) (by ring) (by ring)

lemma exponential (l : ℝ) : Jet l exp (exp l) (exp l/2) := by
  simpa only [one_mul,mul_one,one_pow,one_div,div_eq_mul_inv,mul_comm] using
    scaled_exp (show |(1:ℝ)| ≤ 1 by norm_num) l

end Jet

end Dilation
