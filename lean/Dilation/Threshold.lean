import Dilation.LineUnbounded
import Dilation.Universal

/-!
Assemble the strict and critical theorems for periodic functions on the real line.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

variable {s K : ℝ} {f : ℝ → ℝ} {a : ℕ → ℝ}

/-- Strict universal sufficiency for the real periodic class. -/
theorem theoremTwoA (hs : RangeOK s) (h : PNT) (hk : C s < K)
    (hf : RealClass s f) (ha : Budget s K a) : Both f a := by
  obtain ⟨g,hg,rfl⟩ := hf.lift
  exact (universal_strict hs h hk hg ha).line hg.1

/-- A fixed cosine witness and coefficients working simultaneously at all
lower prices. The same coefficients work for every representative. -/
theorem theoremTwoB (hs : RangeOK s) (h : PNT) :
    ∃ f a, RealClass s f ∧ CosineLimit s f ∧
      (∀ K : ℝ, K < C s → Budget s K a) ∧
      LargeNorm f a ∧ LargePoint f a ∧
      ∀ g, RealClass s g → CosineLimit s g → LargeNorm g a ∧ LargePoint g a := by
  obtain ⟨g,b,hg,hg',hb,hu⟩ := simultaneous_cosine hs h
  obtain ⟨h₁,h₂⟩ := hu.line hg.1
  refine ⟨onLine g,b,(line_class ..).mpr hg',hg.line,hb,h₁,h₂,?_⟩
  intro f hf
  obtain ⟨u,hu',rfl⟩ := hf.lift
  intro he
  exact (same_cosine hg (cosine_lift hu'.1 he) hu).line hu'.1

theorem critical_positive (hs : RangeOK s) (h : QuantPNT) (h₀ : s < s₀)
    (hf : RealClass s f) (ha : Budget s (C s) a) : Both f a := by
  obtain ⟨g,hg,rfl⟩ := hf.lift
  exact (universal_critical hs h h₀ hg ha).line hg.1

theorem critical_negative (hs : RangeOK s) (h : QuantPNT) (h₀ : s₀ ≤ s) :
    (∃ f a, RealClass s f ∧ Budget s (C s) a ∧ LargeNorm f a ∧ LargePoint f a) ∧
    (∃ b, Budget s (C s) b ∧ (∀ n, 0 ≤ b n) ∧
      ∀ g, RealClass s g → CosineLimit s g → LargeNorm g b) := by
  obtain ⟨g,b,hg,hb,hu⟩ := adaptive_critical hs h h₀
  obtain ⟨a,ha,ha',hw⟩ := cosine_critical hs h h₀
  refine ⟨⟨onLine g,b,(line_class ..).mpr hg,hb,hu.line hg.1⟩,a,ha,ha',?_⟩
  intro f hf
  obtain ⟨u,hf',rfl⟩ := hf.lift
  intro he
  exact (hw u (cosine_lift hf'.1 he)).line hf'.1

theorem cosine_real (hs : RangeOK s) : ∃ f, RealClass s f ∧ CosineLimit s f := by
  obtain ⟨g,hg⟩ := cosine_exists hs
  exact ⟨onLine g,(line_class ..).mpr hg.admissible,hg.line⟩

end Dilation
