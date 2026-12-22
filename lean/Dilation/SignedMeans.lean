import Dilation.Signs

/-!
Averages over sign assignments reduce the selection problem to the mean square of prime
copies.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

variable {ι : Type} [Fintype ι] (i : ι → ℕ)

def roll (f : Torus → ℝ) (x : Torus) := 𝔼 j, f (i j • x)^2

def toss (f : Torus → ℝ) (E : ℝ) (ε : ι → Bool) (x : Torus) :=
  signed univ (fun j => f (i j • x)) ε / √(Fintype.card ι * E)

lemma roll_eq (f : Torus → ℝ) (x : Torus) :
    roll i f x = (∑ j, f (i j • x)^2) / (Fintype.card ι:ℝ) := by
  rw [roll,expect_eq_sum_div_card,card_univ]

lemma roll_cont {f : Torus → ℝ} (h : Continuous f) : Continuous (roll i f) := by
  unfold roll
  simp only [expect_eq_sum_div_card]
  fun_prop

lemma toss_cont {f : Torus → ℝ} (h : Continuous f) (E : ℝ) (ε : ι → Bool) :
    Continuous (toss i f E ε) := by unfold toss signed; fun_prop

variable [Nonempty ι] [DecidableEq ι] {E : ℝ}

lemma toss_second (f : Torus → ℝ) (hE : 0 < E) (x : Torus) :
    (𝔼 ε, (toss i f E ε x)^2) = roll i f x / E := by
  have hc : 0 < (Fintype.card ι:ℝ) := by exact_mod_cast Fintype.card_pos
  simp only [toss,div_pow,Real.sq_sqrt (by positivity : 0 ≤ (Fintype.card ι:ℝ)*E)]
  rw [← expect_div,(sign_moments _ univ).1,roll_eq,div_div]

lemma toss_fourth (f : Torus → ℝ) (hE : 0 < E) (x : Torus) :
    (𝔼 ε, (toss i f E ε x)^4) ≤ 3 * (roll i f x)^2 / E^2 := by
  have hc : 0 < (Fintype.card ι:ℝ) := by exact_mod_cast Fintype.card_pos
  simp only [toss,div_pow]
  rw [← expect_div,show (4:ℕ) = 2*2 by decide,pow_mul,
    Real.sq_sqrt (by positivity : 0 ≤ (Fintype.card ι:ℝ)*E), roll_eq, div_pow]
  refine le_trans (div_le_div_of_nonneg_right
    (sign_moments (fun j => f (i j • x)) univ).2 (by positivity : 0 ≤ ((Fintype.card ι:ℝ)*E)^2)) ?_
  rw [mul_pow,← div_div,← mul_div_assoc]

omit [DecidableEq ι] in
lemma roll_integral (hi : ∀ j, 0 < i j) {f : Torus → ℝ} (hf : Square f) :
    (∫ x, roll i f x ∂haar) = power f := by
  unfold roll
  rw [← mean_int (F := fun j x => f (i j • x)^2) (fun j => (hf.dilate (hi j)).integrable_sq)]
  change (𝔼 j, power (fun x => f (i j • x))) = power f
  simp_rw [power_dilate hf (hi _)]
  exact expect_const univ_nonempty _

omit [DecidableEq ι] [Nonempty ι] in
lemma toss_sq (hi : ∀ j, 0 < i j) {f : Torus → ℝ} (hf : Square f)
    (E : ℝ) (ε : ι → Bool) : Square (toss i f E ε) := by
  unfold toss signed
  simp only [div_eq_mul_inv]
  exact (memLp_finset_sum _ (fun j _ => (hf.dilate (hi j)).const_mul (signAt ε j))).mul_const _

lemma toss_energy (hi : ∀ j, 0 < i j) {f : Torus → ℝ} (hf : Square f) (hE : 0 < E) :
    (𝔼 ε, power (toss i f E ε)) = power f / E := by
  unfold power
  rw [mean_int (F := fun ε x => toss i f E ε x ^ 2)
    (fun ε => (toss_sq i hi hf E ε).integrable_sq)]
  simp_rw [toss_second i f hE]
  rw [integral_div,roll_integral i hi hf]
  rfl

lemma toss_energy_fourth {f : Torus → ℝ} (hf : Continuous f) (hE : 0 < E) :
    (𝔼 ε, ∫ x, toss i f E ε x ^ 4 ∂haar) ≤ 3 * power (roll i f) / E^2 := by
  have h (ε : ι → Bool) : Continuous (fun x => toss i f E ε x ^ 4) :=
    (toss_cont i hf E ε).pow _
  rw [mean_int (F := fun ε x => toss i f E ε x ^ 4) (fun ε => int_cont (h ε)),
    power,← integral_const_mul,← integral_div]
  refine integral_mono (int_cont ?_) (int_cont (by have := roll_cont i hf; fun_prop))
    (toss_fourth i f hE)
  simp only [expect_eq_sum_div_card]
  exact (continuous_finset_sum univ (fun e _ => h e)).div_const _

lemma toss_weighted (R : Residue) {f : Torus → ℝ} (hf : Continuous f) (hE : 0 < E) :
    (𝔼 ε, ∫ x, R.r x * (toss i f E ε x)^2 ∂haar) = (∫ x, R.r x * roll i f x ∂haar) / E := by
  rw [mean_int (F := fun ε x => R.r x * toss i f E ε x ^ 2) (fun ε =>
    int_cont (R.cont.mul ((toss_cont i hf E ε).pow 2)))]
  simp_rw [← mul_expect,toss_second i f hE,← mul_div_assoc,integral_div]

end Dilation
