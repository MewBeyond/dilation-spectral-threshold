import Dilation.Mellin

/-!
A majorant on a neighborhood of each exponent justifies differentiation of every
logarithmic moment.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

variable {a b d : ℝ}

lemma power_exp (hd : 0 < d) (n : ℕ) (t : ℝ) :
    |t|^n ≤ (n.factorial / d^n) * exp (d*|t|) := by
  have hn : (0:ℝ) < n.factorial := by positivity
  have h := (div_le_iff₀ hn).mp (pow_div_factorial_le_exp _ (mul_nonneg hd.le (abs_nonneg t)) n)
  rw [mul_pow] at h
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith

lemma rho_power_le (hd : 0 < d) (n : ℕ) (h : |b-a| ≤ d) (t : ℝ) :
    ‖t^n * rho b t‖ ≤ (n.factorial / d^n) * (rho (a-2*d) t + rho (a+2*d) t) := by
  rw [Real.norm_eq_abs,abs_mul,abs_pow,abs_of_pos (rho_pos _ _)]
  refine (mul_le_mul_of_nonneg_right (power_exp hd n t) (rho_pos _ _).le).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  unfold rho
  rw [← mul_assoc,← exp_add,← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (F_pos (exp_pos _)).le
  rw [abs_le] at h
  rcases le_total 0 t with ht|ht
  · rw [abs_of_nonneg ht]
    exact le_add_of_nonneg_of_le (exp_pos _).le (exp_le_exp.mpr (by nlinarith))
  · rw [abs_of_nonpos ht]
    exact le_add_of_le_of_nonneg (exp_le_exp.mpr (by nlinarith)) (exp_pos _).le

lemma radius (h : a ∈ Set.Ioo (0:ℝ) 1) :
    ∃ d > 0, a-2*d ∈ Set.Ioo (0:ℝ) 1 ∧ a+2*d ∈ Set.Ioo (0:ℝ) 1 := by
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp (isOpen_Ioo.mem_nhds h)
  refine ⟨δ/3,by positivity,hsub ?_,hsub ?_⟩ <;>
    rw [Metric.mem_ball,Real.dist_eq,abs_lt] <;> constructor <;> linarith

lemma moment_majorant (ha : a ∈ Set.Ioo (0:ℝ) 1) (n : ℕ) :
    ∃ d > 0, ∃ g : ℝ → ℝ, Integrable g ∧
      ∀ t : ℝ, ∀ b ∈ Metric.ball a d, ‖t^n*rho b t‖ ≤ g t := by
  obtain ⟨d,hd,h₁,h₂⟩ := radius ha
  exact ⟨d,hd,_, ((rho_integrable h₁).add (rho_integrable h₂)).const_mul
    (n.factorial / d^n), fun t _ hb => rho_power_le hd n
      (by rw [Metric.mem_ball,Real.dist_eq] at hb; exact hb.le) t⟩

lemma moment_integrable (ha : a ∈ Set.Ioo (0:ℝ) 1) (n : ℕ) :
    Integrable fun t => t^n*rho a t := by
  obtain ⟨_,hd,_,hg,h⟩ := moment_majorant ha n
  exact hg.mono' (Continuous.aestronglyMeasurable (by fun_prop))
    (ae_of_all _ fun t => h t a (Metric.mem_ball_self hd))

lemma moment_deriv (ha : a ∈ Set.Ioo (0:ℝ) 1) (n : ℕ) :
    HasDerivAt (moment n) (moment (n+1) a) a := by
  obtain ⟨d,hd,g,hg,h⟩ := moment_majorant ha (n+1)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun b t : ℝ => t^n * rho b t) (F' := fun b t : ℝ => t^(n+1)*rho b t)
    hd (Eventually.of_forall fun _ => Continuous.aestronglyMeasurable (by fun_prop))
      (moment_integrable ha n) (moment_integrable ha (n+1)).aestronglyMeasurable
        (ae_of_all _ h) hg (ae_of_all _ fun t b _ => ?_)).2
  unfold rho
  convert (((hasDerivAt_id' b).mul_const t).exp.mul_const (F (exp t))).const_mul (t^n) using 1
  ring

lemma H_deriv (ha : a ∈ Set.Ioo (0:ℝ) 1) :
    HasDerivAt H (moment 1 a) a := by
  simpa only [show moment 0 = H from funext moment_zero] using moment_deriv ha 0

end Dilation
