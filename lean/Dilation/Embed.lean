import Dilation.Bilinear

/-!
Extend vectors by zero along an injection and transport mass, quadratic forms and
diagonal weights.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {e : ι → κ}

/-- Extend a coordinate vector by zero. -/
def pad (e : ι → κ) (v : ι → ℝ) : κ → ℝ := Function.extend e v 0

omit [Fintype ι] [Fintype κ] in
lemma pad_apply (he : Function.Injective e) (v : ι → ℝ) (i : ι) : pad e v (e i) = v i :=
  he.extend_apply _ _ _

omit [Fintype ι] [Fintype κ] in
lemma pad_out (e : ι → κ) (v : ι → ℝ) (j : κ) (hj : j ∉ Set.range e) :
    pad e v j = 0 := Function.extend_apply' _ _ _ hj

omit [Fintype ι] [Fintype κ] in
def padLinear (he : Function.Injective e) : (ι → ℝ) →ₗ[ℝ] (κ → ℝ) where
  toFun := pad e
  map_add' x y := by
    ext j
    by_cases h : j ∈ Set.range e
    · obtain ⟨i,rfl⟩ := h
      simp [pad_apply he]
    · simp [pad_out e _ j h]
  map_smul' c x := by
    ext j
    by_cases h : j ∈ Set.range e
    · obtain ⟨i,rfl⟩ := h
      simp [pad_apply he]
    · simp [pad_out e _ j h]

lemma pad_sum {E : Type*} [AddCommMonoid E] (he : Function.Injective e) (v : ι → ℝ)
    (f : κ → ℝ → E) (hf : ∀ j, f j 0 = 0) :
    ∑ j, f j (pad e v j) = ∑ i, f (e i) (v i) :=
  (Fintype.sum_of_injective e he _ _
    (fun j hj => by rw [pad_out e v j hj,hf])
    (fun i => by rw [pad_apply he])).symm

lemma pad_mass (he : Function.Injective e) (v : ι → ℝ) : mass (pad e v) = mass v :=
  pad_sum he v (fun _ x => x^2) (by simp)

lemma pad_form (he : Function.Injective e) (v : ι → ℝ) (A : κ → κ → ℝ) :
    form A (pad e v) = form (fun i j => A (e i) (e j)) v := by
  unfold form
  rw [pad_sum he v (fun i x => ∑ j, x * pad e v j * A i j) (by simp)]
  apply sum_congr rfl
  intro i _
  exact pad_sum he v (fun j y => v i * y * A (e i) j) (by simp)

theorem bound_pullback {A : κ → κ → ℝ} {b : ℝ} (he : Function.Injective e)
    (hb : bound A b) : bound (fun i j => A (e i) (e j)) b := by
  intro x
  rw [← pad_form he x A, ← pad_mass he x]
  exact hb _

lemma pad_tilt (he : Function.Injective e) (x : ι → ℝ) (w : κ → ℝ) :
    mass (fun i => w i * pad e x i) = mass (fun i => w (e i) * x i) :=
  pad_sum he x (fun i y => (w i * y)^2) (by simp)

end Dilation
