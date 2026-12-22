import Dilation.LogMoments

/-!
Use a finite difference of the decreasing Jacobi profile as a positive layer. Optimize
its second moment before taking the step to zero.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

def meanLog (a : ℝ) := moment 1 a / H a
def varLog (a : ℝ) := moment 2 a / H a - meanLog a ^ 2

variable {a u : ℝ}

lemma meanLog_deriv (ha : a ∈ Set.Ioo (0:ℝ) 1) :
    HasDerivAt meanLog (varLog a) a := by
  have hv := (H_pos ha).ne'
  convert (moment_deriv ha 1).div (H_deriv ha) hv using 1
  unfold varLog meanLog
  norm_num
  field_simp

def centered (a m t : ℝ) := (t-m)^2 * rho a t

lemma centered_identity (a m : ℝ) :
    centered a m = fun t => t^2*rho a t - (2*m)*(t^1*rho a t) + m^2*rho a t := by
  funext t
  unfold centered
  ring

lemma centered_int (ha : a ∈ Set.Ioo (0:ℝ) 1) (m : ℝ) : Integrable (centered a m) := by
  rw [centered_identity]
  exact ((moment_integrable ha 2).sub ((moment_integrable ha 1).const_mul _)).add
    ((rho_integrable ha).const_mul _)

lemma centered_value (ha : a ∈ Set.Ioo (0:ℝ) 1) (m : ℝ) :
    (∫ t, centered a m t) = H a * (varLog a + (meanLog a-m)^2) := by
  rw [centered_identity,integral_add (f := fun t => t^2*rho a t - (2*m)*(t^1*rho a t))
    ((moment_integrable ha 2).sub ((moment_integrable ha 1).const_mul _))
      ((rho_integrable ha).const_mul _),integral_sub
      (moment_integrable ha 2) ((moment_integrable ha 1).const_mul _),
    integral_const_mul,integral_const_mul]
  change moment 2 a - 2*m*moment 1 a + m^2 * H a = _
  unfold varLog meanLog
  have := (H_pos ha).ne'
  field_simp
  ring

/-- A moving layer of the decreasing profile has nonnegative second moment
about every centre. It has mass proportional to 1-exp(-a u). -/
lemma layer_comparison (ha : a ∈ Set.Ioo (0:ℝ) 1) (hu : 0 < u) (m : ℝ) :
    exp (-a*u) * (varLog a + (meanLog a-(m+u))^2) ≤
    varLog a + (meanLog a-m)^2 := by
  apply le_of_mul_le_mul_left _ (H_pos ha)
  rw [mul_left_comm,← centered_value ha,← centered_value ha,
    ← integral_add_right_eq_self (centered a (m+u)) u,← integral_const_mul]
  refine integral_mono (((centered_int ha _).comp_add_right _).const_mul _)
    (centered_int ha _) fun t => ?_
  simp only [centered,rho, show t+u-(m+u) = t-m by ring]
  rw [mul_left_comm (exp _),← mul_assoc (exp _),← exp_add,show -a*u + a*(t+u) = a*t by ring]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (F_anti (exp_pos _).le (exp_le_exp.mpr (by linarith))) (exp_pos _).le) (sq_nonneg _)

lemma layer_variance (ha : a ∈ Set.Ioo (0:ℝ) 1) (hu : 0 < u) :
    exp (-a*u) * u^2 ≤ (1-exp (-a*u))^2 * varLog a := by
  let x := exp (-a*u)
  have hx : 0 < 1-x := sub_pos.mpr (exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos ha.1) hu))
  have he := layer_comparison ha hu (meanLog a+x*u/(1-x))
  change x*_ ≤ _ at he
  change x*u^2 ≤ (1-x)^2*varLog a
  have h1 : meanLog a - (meanLog a + x*u/(1-x)) = -(x*u/(1-x)) := by ring
  have h2 : meanLog a - (meanLog a + x*u/(1-x) + u) = -(u/(1-x)) := by
    field_simp
    ring
  rw [h1,h2,neg_sq,neg_sq] at he
  field_simp at he
  apply le_of_mul_le_mul_left _ hx
  nlinarith only [he]

theorem curvature (ha : a ∈ Set.Ioo (0:ℝ) 1) : 1/a^2 ≤ varLog a := by
  have h : HasDerivAt (fun u => exp (-a*u)) (-a) (0:ℝ) := by
    simpa using ((hasDerivAt_id' (0:ℝ)).const_mul (-a)).exp
  have h₁ : Tendsto (fun u : ℝ => exp (-a*u)) (𝓝[>] 0) (𝓝 1) := by
    simpa [ContinuousWithinAt] using h.continuousAt.continuousWithinAt (s := Set.Ioi (0:ℝ))
  have h₂ : Tendsto (fun u : ℝ => u⁻¹ * (exp (-a*u) - 1)) (𝓝[>] 0) (𝓝 (-a)) := by
    simpa using h.tendsto_slope_zero_right
  rw [div_le_iff₀ (sq_pos_of_pos ha.1),mul_comm,← neg_sq a]
  refine le_of_tendsto_of_tendsto h₁ ((h₂.pow 2).mul_const (varLog a)) ?_
  filter_upwards [eventually_mem_nhdsWithin] with u hu
  change 0 < u at hu
  simp only [mul_pow,inv_pow]
  have h₃ := layer_variance ha hu
  rw [mul_assoc,← div_eq_inv_mul,le_div_iff₀ (sq_pos_of_pos hu),sub_sq_comm]
  exact h₃

end Dilation
