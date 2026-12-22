import Dilation.Threshold

/-!
Separate the pointwise and norm prices and identify their greatest lower bounds without
relying on behavior at equality.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

def L2Prices (s : ℝ) := {K | ∀ f a, RealClass s f → Budget s K a → ∃ z, L2Limit (natural f a) z}
def PointPrices (s : ℝ) := {K | ∀ f a, RealClass s f → Budget s K a → ∃ z, PointLimit (natural f a) z}

variable {s K : ℝ} {f : ℝ → ℝ} {a : ℕ → ℝ}

lemma LargeNorm.excludes (h : LargeNorm f a) : ¬ ∃ z, L2Limit (natural f a) z := by
  rintro ⟨z,hg,hz,ht⟩
  obtain ⟨B,hB⟩ := ht.bddAbove_range
  obtain ⟨N,hN⟩ := h (2*B + 2*∫ x, (z x)^2 ∂unitMeasure)
  have h₁ : ∫ x, (natural f a N x - z x)^2 ∂unitMeasure ≤ B := hB ⟨N,rfl⟩
  have h₂ : MemLp (fun x => natural f a N x-z x) 2 unitMeasure := (hg N).sub hz
  apply hN.not_ge
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left h₁ zero_le_two) le_rfl)
  rw [← integral_const_mul,← integral_const_mul,← integral_add
    (h₂.integrable_sq.const_mul _) (hz.integrable_sq.const_mul _)]
  refine integral_mono (hg N).integrable_sq ((h₂.integrable_sq.const_mul _).add
    (hz.integrable_sq.const_mul _)) fun x => ?_
  dsimp
  nlinarith [sq_nonneg (natural f a N x - 2*z x)]

instance unitProbability : IsProbabilityMeasure unitMeasure where
  measure_univ := by simp [unitMeasure]

lemma LargePoint.excludes (h : LargePoint f a) : ¬ ∃ z, PointLimit (natural f a) z := by
  rintro ⟨z,hz⟩
  obtain ⟨x,hx,hx'⟩ := (h.and hz).exists
  obtain ⟨M,hM⟩ := hx'.abs.bddAbove_range
  obtain ⟨N,hN⟩ := hx M
  exact hN.not_ge (hM ⟨N,rfl⟩)

lemma inf_criterion {S : Set ℝ} {c : ℝ}
    (h : ∀ a : ℝ, c < a → a ∈ S) (h' : ∀ a : ℝ, a < c → a ∉ S) : sInf S = c := by
  have he : IsGLB S c := by
    refine ⟨fun a ha => le_of_not_gt (fun hh => h' a hh ha),?_⟩
    intro b hb
    by_contra! hh
    obtain ⟨a,ha,hb'⟩ := exists_between hh
    exact hb'.not_ge (hb (h a ha))
  exact he.csInf_eq ⟨_,h (c+1) (by linarith)⟩

theorem critical_infima (hs : RangeOK s) (h : PNT) :
    sInf (L2Prices s) = C s ∧ sInf (PointPrices s) = C s := by
  obtain ⟨g,b,hg,_,hb,h₁,h₂,_⟩ := theoremTwoB hs h
  constructor
  · refine inf_criterion (fun _ hk f a hf ha => ?_)
      (fun _ hk hc => h₁.excludes (hc g b hg (hb _ hk)))
    obtain ⟨z,hz,_⟩ := theoremTwoA hs h hk hf ha
    exact ⟨z,hz⟩
  · refine inf_criterion (fun _ hk f a hf ha => ?_)
      (fun _ hk hc => h₂.excludes (hc g b hg (hb _ hk)))
    obtain ⟨z,_,hz⟩ := theoremTwoA hs h hk hf ha
    exact ⟨z,hz⟩

end Dilation
