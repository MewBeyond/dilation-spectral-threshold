import Dilation.Jacobi

/-!
Logarithmic coordinates turn the Mellin integral into a mass with exponentially
decreasing tails on both sides.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

/-- The Jacobi Mellin density in the logarithmic coordinate. -/
def rho (a t : ℝ) := exp (a*t) * F (exp t)

def moment (n : ℕ) (a : ℝ) := ∫ t : ℝ, t^n * rho a t

def H (a : ℝ) := ∫ t : ℝ, rho a t

lemma moment_zero (a : ℝ) : moment 0 a = H a := by simp [moment,H]

variable {a t u : ℝ}

lemma rho_pos (a t : ℝ) : 0 < rho a t := mul_pos (exp_pos _) (F_pos (exp_pos _))

@[fun_prop] lemma rho_cont (a : ℝ) : Continuous (rho a) := by
  refine Continuous.mul (by fun_prop : Continuous fun t : ℝ => exp (a*t)) ?_
  exact continuous_iff_continuousAt.mpr fun t => (F_at (exp_pos t)).comp continuous_exp.continuousAt

lemma rho_left (a t : ℝ) : rho a t ≤ 2 * exp (a*t) := by
  rw [mul_comm 2]
  exact mul_le_mul_of_nonneg_left (F_le_two (exp_pos _).le) (exp_pos _).le

lemma rho_right (a t : ℝ) : rho a t ≤ exp ((a-1)*t) := by
  rw [sub_mul,one_mul,exp_sub,div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (F_le_inv (exp_pos _)) (exp_pos _).le

lemma rho_integrable (ha : a ∈ Set.Ioo (0:ℝ) 1) : Integrable (rho a) := by
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0:ℝ))]
  refine IntegrableOn.union (Integrable.mono'
    ((integrableOn_exp_mul_Iic ha.1 0).const_mul 2)
      (rho_cont a).aestronglyMeasurable ?_) (Integrable.mono'
    (integrableOn_exp_mul_Ioi (sub_neg.mpr ha.2) 0)
      (rho_cont a).aestronglyMeasurable ?_)
  · exact ae_of_all _ fun t => by rw [Real.norm_of_nonneg (rho_pos a t).le]; exact rho_left _ _
  · exact ae_of_all _ fun t => by rw [Real.norm_of_nonneg (rho_pos a t).le]; exact rho_right _ _

lemma H_left (ha : a ∈ Set.Ioo (0:ℝ) 1) : 1 / a ≤ 2 * H a := by
  have hp := ha.1
  calc
    1 / a = ∫ t in Set.Iic 0, exp (a*t) := by simp [integral_exp_mul_Iic hp]
    _ ≤ ∫ t in Set.Iic 0, 2 * rho a t := by
      refine setIntegral_mono_on (integrableOn_exp_mul_Iic hp _)
        ((rho_integrable ha).const_mul _).integrableOn measurableSet_Iic fun t ht => ?_
      unfold rho
      nlinarith only [mul_le_mul_of_nonneg_left (F_small (exp_pos t).le
        (exp_le_one_iff.mpr ht)) (exp_pos (a*t)).le]
    _ ≤ 2 * H a := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (setIntegral_le_integral (rho_integrable ha)
        (ae_of_all _ fun t => (rho_pos a t).le)) (by norm_num)

lemma H_right (ha : a ∈ Set.Ioo (0:ℝ) 1) : 1 / (1-a) ≤ 2 * H a := by
  have hp := sub_neg.mpr ha.2
  calc
    1 / (1-a) = ∫ t in Set.Ioi 0, exp ((a-1)*t) := by
      rw [integral_exp_mul_Ioi hp,mul_zero,exp_zero,← neg_div_neg_eq]
      simp
    _ ≤ ∫ t in Set.Ioi 0, 2 * rho a t := by
      refine setIntegral_mono_on (integrableOn_exp_mul_Ioi hp _)
        ((rho_integrable ha).const_mul _).integrableOn measurableSet_Ioi fun t ht => ?_
      rw [sub_mul,one_mul,exp_sub,div_le_iff₀ (exp_pos t)]
      unfold rho
      nlinarith only [mul_le_mul_of_nonneg_left (F_large
        (one_le_exp_iff.mpr (Set.mem_Ioi.mp ht).le)) (exp_pos (a*t)).le]
    _ ≤ 2 * H a := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (setIntegral_le_integral (rho_integrable ha)
        (ae_of_all _ fun t => (rho_pos a t).le)) (by norm_num)

lemma H_pos (ha : a ∈ Set.Ioo (0:ℝ) 1) : 0 < H a := by
  have := ha.1
  have h := H_left ha
  linarith [show 0 < 1 / a by positivity]

end Dilation
