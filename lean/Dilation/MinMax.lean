import Dilation.Diagonalize

/-!
A kernel of a low-dimensional map contains a nonzero vector. Apply this in both
directions of eigenvalue counting.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

lemma vanish_some (U : (κ → ℝ) →ₗ[ℝ] ι → ℝ) (J : Finset ι)
    (h : J.card < Fintype.card κ) : ∃ x ≠ 0, ∀ i ∈ J, U x i = 0 := by
  let f := (LinearMap.funLeft ℝ ℝ (fun i : J => i.val)).comp U
  have hdim : Module.finrank ℝ (J → ℝ) < Module.finrank ℝ (κ → ℝ) := by
    simpa only [Module.finrank_pi,Fintype.card_coe]
  obtain ⟨x,hx,h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f:=f) hdim)
  exact ⟨x,h0,fun i hi => congrFun (LinearMap.mem_ker.mp hx) ⟨i,hi⟩⟩

variable [DecidableEq ι] {A : Matrix ι ι ℝ}

def high (h : A.IsHermitian) (r : ℝ) := univ.filter (fun i => r ≤ h.eigenvalues i)
def nHigh (h : A.IsHermitian) (r : ℝ) : ℕ := (high h r).card

lemma below_high (h : A.IsHermitian) (r : ℝ) {y : ι → ℝ} (hy : 0 < mass y)
    (hz : ∀ i ∈ high h r, (axes h).transpose.mulVec y i = 0) :
    form A y < r * mass y := by
  rw [diag_form h,mass_axes h,mass,mul_sum]
  rw [mass_axes h] at hy
  obtain ⟨k,hk⟩ := Function.ne_iff.mp (mt mass_eq_zero.mpr hy.ne')
  refine sum_lt_sum (fun i _ => ?_) ⟨k,mem_univ _,?_⟩
  · by_cases hi : r ≤ h.eigenvalues i
    · simp [hz _ (by simp [high,hi] : i ∈ high h r)]
    · exact mul_le_mul_of_nonneg_right (le_of_not_ge hi) (sq_nonneg _)
  · have ht : h.eigenvalues k < r :=
      lt_of_not_ge fun hh => hk (hz _ (by simp [high,hh]))
    exact mul_lt_mul_of_pos_right ht (sq_pos_of_ne_zero hk)

/-- Orthogonal coordinates projected to too few columns have nonzero kernel. -/
theorem minmax_lower (h : A.IsHermitian) (r : ℝ)
    (U : (κ → ℝ) →ₗ[ℝ] ι → ℝ)
    (hr : ∀ x ≠ 0, 0 < mass (U x) ∧ r * mass (U x) ≤ form A (U x)) :
    Fintype.card κ ≤ nHigh h r := by
  by_contra! bad
  obtain ⟨x,hx,hv⟩ := vanish_some ((axes h).transpose.mulVecLin.comp U) (high h r) bad
  exact (below_high h r (hr x hx).1 hv).not_ge (hr x hx).2

/-- Restrict the high eigenspace to the deleted coordinates. -/
theorem minmax_upper (h : A.IsHermitian) (r : ℝ) (J : Finset ι)
    (hr : ∀ y : ι → ℝ, 0 < mass y → (∀ i ∈ J, y i = 0) → form A y < r * mass y) :
    nHigh h r ≤ J.card := by
  let E := high h r
  let e : E → ι := Subtype.val
  have he : Function.Injective e := Subtype.val_injective
  by_contra! bad
  have bc : J.card < Fintype.card E := by rwa [Fintype.card_coe]
  obtain ⟨x,hx,hv⟩ := vanish_some ((axes h).mulVecLin.comp (padLinear he)) J bc
  have hp : 0 < mass ((axes h).mulVec (pad e x)) := by
    rw [mass_from h,pad_mass he]
    exact mass_pos hx
  have hlt := hr _ hp hv
  rw [form_from h,mass_from h,mass,mul_sum] at hlt
  apply hlt.not_ge
  apply sum_le_sum
  intro i _
  by_cases hi : i ∈ Set.range e
  · obtain ⟨j,rfl⟩ := hi
    exact mul_le_mul_of_nonneg_right (mem_filter.mp j.property).2 (sq_nonneg _)
  · simp [pad_out e x i hi]

end Dilation
