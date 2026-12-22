import Dilation.SignedMeans

/-!
An integral square estimate for the average of the copies suffices against the current
remainder.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

variable {ι : Type} [Fintype ι] [Nonempty ι] {i : ι → ℕ}
  {f : Torus → ℝ} {E : ℝ}

lemma centered_power {u : Torus → ℝ} (hu : Continuous u)
    (hm : (∫ x, u x ∂haar) = E) (hs : power (fun x => u x-E) ≤ 1) :
    power u ≤ E^2 + 1 := by
  have he : (∫ x, (u x - E)^2 ∂haar) =
      ∫ x, u x^2 - u x * (2*E) + E^2 ∂haar := by
    congr 1; funext;ring
  rw [integral_add (int_cont (by fun_prop)) (integrable_const _),
    integral_sub (int_cont (by fun_prop)) (int_cont (by fun_prop)),
    integral_mul_const,hm,integral_const] at he
  simp at he
  unfold power at hs ⊢
  linarith

lemma weighted_scatter (R : Residue) {u : Torus → ℝ} (hu : Continuous u)
    (hs : power (fun x => u x-E) ≤ 1) :
    R.size * E - 1 ≤ ∫ x, R.r x * u x ∂haar := by
  have hc := R.cont
  have h : (∫ x, R.r x * E * 2 ∂haar) ≤
      ∫ x, R.r x * u x * 2 + (u x-E)^2 + 1 ∂haar := by
    apply integral_mono (int_cont (by fun_prop)) (int_cont (by fun_prop))
    intro x
    dsimp
    nlinarith [sq_nonneg (u x-E+R.r x),R.pos x,R.small x]
  rw [integral_mul_const,integral_mul_const,integral_add (int_cont (by fun_prop))
    (integrable_const _),integral_add (int_cont (by fun_prop)) (int_cont (by fun_prop)),
    integral_mul_const,integral_const] at h
  simp at h
  unfold power at hs
  unfold Residue.size
  linarith

variable [DecidableEq ι]

lemma toss_select (hi : ∀ j, 0 < i j) (R : Residue) {η : ℝ} (hη : 0 < η)
    (hf : Continuous f) (he : power f = E) (he₁ : 1 ≤ E) (he₂ : 2 ≤ R.size * E)
    (hs : power (fun x => roll i f x - E) ≤ 1)
    {g : Torus → ℝ} (hg : Square g) (hg' : power g ≤ tolerance R η * E) :
    ∃ ε, R.size^2 / 2048 ≤ R.gain (toss i f E ε) ∧ power (toss i g E ε) ≤ η := by
  have hE : 0 < E := by linarith
  have hu := roll_cont i hf
  refine select_choice R hη (fun ε => toss_cont i hf E ε) ?_ ?_
    (W := fun ε => power (toss i g E ε))
    (fun _ => integral_nonneg (fun _ => sq_nonneg _)) ?_
  · rw [toss_weighted i R hf hE,le_div_iff₀ hE]
    linarith [weighted_scatter R hu hs]
  · refine (toss_energy_fourth i hf hE).trans ((div_le_iff₀ (by positivity)).mpr ?_)
    nlinarith [centered_power hu ((roll_integral i hi (sq_cont hf)).trans he) hs]
  · rw [toss_energy i hi hg hE,div_le_iff₀ hE]
    exact hg'

end Dilation
