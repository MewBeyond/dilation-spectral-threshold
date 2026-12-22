import Dilation.Warp
import Dilation.Model

/-!
Evaluate the first two correction integrals through logarithmic moments of the Mellin
density.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

variable {s : ℝ}

@[fun_prop] lemma density_cont (s l : ℝ) : Continuous (density s l) := by
  refine Continuous.mul (by fun_prop : Continuous (fun u : ℝ => exp ((1-s)*u))) ?_
  exact continuous_iff_continuousAt.mpr fun t =>
    (F_at (exp_pos (l+s*t))).comp (f := fun u => exp (l+s*u)) (by fun_prop)

lemma density_pos (s l u : ℝ) : 0 < density s l u := mul_pos (exp_pos _) (F_pos (exp_pos _))

lemma density_anti {l l' : ℝ} (s u : ℝ) (hl : l ≤ l') : density s l' u ≤ density s l u :=
  mul_le_mul_of_nonneg_left
    (F_anti (exp_pos _).le (exp_le_exp.mpr (by linarith))) (exp_pos _).le

lemma density_first (hs : RangeOK s) (l : ℝ) :
    Integrable (fun u => u * density s l u) ∧
    (∫ u, u * density s l u) = leadJ s l * uMean s l := by
  obtain ⟨hi,he⟩ := change_density hs l (fun u => u)
  have hf : (fun t => q s*(t-l)*rho (alpha s) t) =
      (fun t => q s*(t^1*rho (alpha s) t - l*rho (alpha s) t)) :=
    funext fun _ => by ring
  have h₁ := moment_integrable hs.a_mem 1
  have h₂ := (rho_integrable hs.a_mem).const_mul l
  simp only [congrFun hf] at hi he
  refine ⟨hi.mpr (((h₁.sub' h₂).const_mul _).const_mul _),?_⟩
  rw [he,integral_const_mul,integral_sub h₁ h₂,integral_const_mul]
  change scaleJ s l * (q s * (moment 1 (alpha s) - l*H (alpha s))) = _
  have := H_pos hs.a_mem
  unfold leadJ uMean meanLog
  field_simp

lemma density_second (hs : RangeOK s) (l : ℝ) :
    Integrable (fun u => u^2 * density s l u) ∧
    (∫ u, u^2 * density s l u) = leadJ s l *
      (q s^2 * varLog (alpha s) + uMean s l ^ 2) := by
  obtain ⟨hi,he⟩ := change_density hs l (fun u => u^2)
  have hf : (fun t => (q s*(t-l))^2*rho (alpha s) t) =
      (fun t => q s^2*centered (alpha s) l t) :=
    funext fun _ => by unfold centered;ring
  refine ⟨hi.mpr ?_,?_⟩
  · change Integrable (fun t => scaleJ s l * ((fun z => (q s*(z-l))^2*rho (alpha s) z) t))
    rw [hf]
    exact ((centered_int hs.a_mem l).const_mul _).const_mul _
  · rw [he,hf,integral_const_mul,centered_value hs.a_mem]
    unfold leadJ uMean
    ring

lemma density_polynomial (hs : RangeOK s) (l a b c : ℝ) :
    Integrable (fun u => (a+b*u+c*u^2)*density s l u) ∧
    (∫ u, (a+b*u+c*u^2)*density s l u) =
      leadJ s l * (a+b*uMean s l+c*(q s^2*varLog (alpha s)+uMean s l^2)) := by
  obtain ⟨hi₀,he₀⟩ := density_value hs l
  obtain ⟨hi₁,he₁⟩ := density_first hs l
  obtain ⟨hi₂,he₂⟩ := density_second hs l
  have h : Integrable (fun u => a * density s l u + b * (u * density s l u)) :=
    (hi₀.const_mul _).add (hi₁.const_mul _)
  simp_rw [add_mul,mul_assoc b,mul_assoc c]
  refine ⟨h.add (hi₂.const_mul _),?_⟩
  rw [integral_add h (hi₂.const_mul c),integral_add (hi₀.const_mul a) (hi₁.const_mul b),
    integral_const_mul,integral_const_mul,integral_const_mul,he₀,he₁,he₂]
  ring

lemma weight_value (hs : RangeOK s) (b l : ℝ) :
    Integrable (fun u => weight s b u * density s l u) ∧
    (∫ u, weight s b u * density s l u) = model s (1/b) l - exp l := by
  let a := 1-q s/b + q s^2/b^2
  let d := -q s/b + q s*(2*q s+1)/b^2
  let c := q s*(q s+1)/2/b^2
  have he : weight s b = fun u => a + d*u + c*u^2 := by
    funext u
    unfold weight pLin pQuad a d c
    ring
  rw [he]
  obtain ⟨hi,h⟩ := density_polynomial hs l a d c
  refine ⟨hi,h.trans ?_⟩
  unfold model mainTerm A₁ A₂ pLin pQuad a d c
  ring

end Dilation
