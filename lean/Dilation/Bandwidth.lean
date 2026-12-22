import Dilation.Scatter
import Dilation.Characters

/-!
Subtract the constant term of a squared trigonometric polynomial and control its spread
over distinct copies.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

variable {ι κ : Type} [Fintype ι] [Fintype κ] {i : ι → ℕ}

lemma centered_sum (i : ι → ℕ) (w : κ → ℝ) (k : κ → ℤ) :
    vec (fun x => (𝔼 j, ∑ r, w r * cosine (k r) (i j • x)) -
      ∫ y, ∑ r, w r * cosine (k r) y ∂haar) =
      ∑ r, w r • vec (centeredMode i (k r)) := by
  have hh (r) : Square (fun x => w r * centeredMode i (k r) x) :=
    (sq_cont (mode_cont ..)).const_mul _
  have ht : ∀ r, Integrable (fun y => w r * cosine (k r) y) haar :=
    fun r => (int_cont (cosine_cont _)).const_mul _
  simp_rw [expect_sum_comm,integral_finset_sum _ (fun r _ => ht r),← sum_sub_distrib,
    integral_const_mul,← mul_expect,← mul_sub]
  change vec (fun x => ∑ r, w r * centeredMode i (k r) x) = _
  rw [vec_sum univ (F := fun r x => w r * centeredMode i (k r) x) (fun r _ => hh r)]
  exact sum_congr rfl fun _ _ => vec_mul (sq_cont (mode_cont ..)) _

variable [Nonempty ι]

lemma spectrum_scatter (hi : Function.Injective i) (hp : ∀ j, 0 < i j)
    (w : κ → ℝ) (k : κ → ℤ) {f : Torus → ℝ} (hf : Continuous f)
    (h : ∀ x, f x^2 = ∑ r, w r * cosine (k r) x) :
    power (fun x => roll i f x - power f) ≤
      (∑ r, |w r|)^2 / (Fintype.card ι:ℝ) := by
  have h₁ : Square (fun x => roll i f x - power f) :=
    sq_cont ((roll_cont i hf).sub continuous_const)
  rw [← vec_norm h₁]
  simp_rw [roll,power,h]
  rw [centered_sum i w k]
  have hh : ‖∑ r, w r • vec (centeredMode i (k r))‖ ≤
      (∑ r, |w r|) * (√(Fintype.card ι : ℝ))⁻¹ := by
    rw [sum_mul]
    exact norm_sum_le_of_le _ fun r _ => by
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (mode_bound hi hp _) (abs_nonneg _)
  refine (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans_eq ?_
  rw [mul_pow,inv_pow,Real.sq_sqrt (by positivity),div_eq_mul_inv]

def mixFreq (a b : ℤ) (t : Bool) := if t then a+b else a-b

lemma cosine_square (a : κ → ℝ) (k : κ → ℤ) (x : Torus) :
    (∑ r, a r * cosine (k r) x)^2 =
      ∑ p : κ × κ × Bool, a p.1 * a p.2.1 / 2 * cosine (mixFreq (k p.1) (k p.2.1) p.2.2) x := by
  rw [sq,sum_mul,Fintype.sum_prod_type]
  refine sum_congr rfl fun u _ => ?_
  rw [mul_sum,Fintype.sum_prod_type]
  refine sum_congr rfl fun v _ => ?_
  rw [mul_mul_mul_comm,cosine_product,Fintype.sum_bool]
  simp only [mixFreq,if_true,Bool.false_eq_true,if_false]
  ring

lemma cosine_cost (a : κ → ℝ) :
    (∑ p : κ × κ × Bool, |a p.1 * a p.2.1 / 2|) = (∑ r, |a r|)^2 := by
  rw [sq,sum_mul,Fintype.sum_prod_type]
  refine sum_congr rfl fun u _ => ?_
  rw [mul_sum,Fintype.sum_prod_type]
  refine sum_congr rfl fun v _ => ?_
  rw [Fintype.sum_bool,abs_div,abs_mul]
  norm_num

end Dilation
