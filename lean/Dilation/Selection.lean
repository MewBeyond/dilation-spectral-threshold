import Dilation.Remainder

/-!
Finite averaging chooses one hit that also pays for the true approximation error. The
decrease is quadratic in the remaining mass.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

variable {ι : Type} [Fintype ι]

lemma mean_int {𝕜 : Type} [RCLike 𝕜] {F : ι → Torus → 𝕜}
    (h : ∀ i, Integrable (F i) haar) :
    (𝔼 i, ∫ x, F i x ∂haar) = ∫ x, (𝔼 i, F i x) ∂haar := by
  simp only [expect_eq_sum_div_card,integral_div,integral_finset_sum _ (fun i _ => h i)]

variable [Nonempty ι] (R : Residue) {F : ι → Torus → ℝ}

lemma mean_gain (hc : ∀ i, Continuous (F i))
    (h₂ : R.size/4 ≤ 𝔼 i, ∫ x, R.r x * (F i x)^2 ∂haar)
    (h₄ : (𝔼 i, ∫ x, (F i x)^4 ∂haar) ≤ 6) :
    R.size^2/1024 ≤ 𝔼 i, R.gain (F i) := by
  let t := R.size/64
  have ht : 0 ≤ t := by unfold t; linarith [R.size_pos]
  have ht' : t ≤ 1 := by unfold t; linarith [R.size_le]
  refine le_trans ?_ (expect_le_expect (s := univ) fun i _ => R.gain_law (hc i) ht ht')
  rw [expect_sub_distrib,← mul_expect,← mul_expect,expect_sub_distrib,expect_const univ_nonempty]
  have hb := sub_le_sub
    (mul_le_mul_of_nonneg_left (sub_le_sub h₂ (le_refl (R.size/16))) ht)
    (mul_le_mul_of_nonneg_left h₄ (sq_nonneg t))
  refine le_trans ?_ hb
  unfold t
  nlinarith [sq_nonneg R.size]

def tolerance (η : ℝ) := η * (R.size^2 / 2048)

lemma tolerance_pos {η : ℝ} (h : 0 < η) : 0 < tolerance R η := by
  have := R.size_pos
  unfold tolerance
  positivity

/-- A single deterministic choice secures both the current hit
and the error budget, uniformly over all later completions. -/
lemma select_choice {η : ℝ} (hη : 0 < η) (hc : ∀ i, Continuous (F i))
    (h₂ : R.size/4 ≤ 𝔼 i, ∫ x, R.r x * (F i x)^2 ∂haar)
    (h₄ : (𝔼 i, ∫ x, (F i x)^4 ∂haar) ≤ 6)
    {W : ι → ℝ} (hw : ∀ i, 0 ≤ W i) (he : (𝔼 i, W i) ≤ tolerance R η) :
    ∃ i, R.size^2/2048 ≤ R.gain (F i) ∧ W i ≤ η := by
  let y := fun i => R.gain (F i) - W i / η
  obtain ⟨i,_,hi⟩ := exists_max_image univ y univ_nonempty
  have hy : (𝔼 j, y j) ≤ y i := expect_le univ_nonempty hi
  dsimp [y] at hy
  rw [expect_sub_distrib,← expect_div] at hy
  have hh : (𝔼 j, W j)/η ≤ R.size^2 / 2048 := by
    rwa [div_le_iff₀ hη,mul_comm]
  have h : R.size^2/2048 ≤ R.gain (F i) - W i / η := by
    linarith [mean_gain R hc h₂ h₄]
  exact ⟨i,by linarith [div_nonneg (hw i) hη.le],(div_le_one hη).mp
    (by nlinarith [R.gain_le (hc i),R.size_le,sq_nonneg R.size])⟩

end Dilation
