import Dilation.LogMoments

/-!
Exact integrals on each half-line for the certificate. Differentiating in the
exponential rate gives the first moment.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

/-- Mass and unnormalised logarithmic moment on a half-line in log coordinates. -/
structure TwoInt (S : Set ℝ) (f : ℝ → ℝ) (u v : ℝ) : Prop where
  int : Integrable f (volume.restrict S)
  tint : Integrable (fun t => t*f t) (volume.restrict S)
  fst : ∫ t in S, f t = u
  snd : ∫ t in S, t*f t = v

variable {a b d u v U V : ℝ} {S : Set ℝ} {f g : ℝ → ℝ}

lemma TwoInt.add (h : TwoInt S f u v) (g' : TwoInt S g U V) :
    TwoInt S (fun t => f t + g t) (u+U) (v+V) := by
  refine ⟨h.int.add g'.int, ?_, ?_, ?_⟩
  · simp only [mul_add]
    exact h.tint.add g'.tint
  · rw [integral_add h.int g'.int,h.fst,g'.fst]
  · simp only [mul_add]
    rw [integral_add h.tint g'.tint,h.snd,g'.snd]

lemma TwoInt.scale (c : ℝ) (h : TwoInt S f u v) :
    TwoInt S (fun t => c*f t) (c*u) (c*v) := by
  refine ⟨h.int.const_mul c, ?_, ?_, ?_⟩
  · simp only [mul_left_comm _ c]
    exact h.tint.const_mul c
  · rw [integral_const_mul,h.fst]
  · simp only [mul_left_comm _ c]
    rw [integral_const_mul,h.snd]

lemma half_integral (hd : 0 < d) (ha : a ≠ 0)
    (hte : IntegrableOn (fun t : ℝ => exp (a*t+2*d*|t|)) S)
    (hn : IntegrableOn (fun t : ℝ => exp (a*t)) S)
    (he : ∀ᶠ x : ℝ in 𝓝 a, ∫ t in S, exp (x*t) = b/x) :
    TwoInt S (fun t => exp (a*t)) (b/a) (-b/a^2) := by
  have B : ∀ t : ℝ, ∀ x ∈ Metric.ball a d, ‖t*exp (x*t)‖ ≤
      (1/d)*exp (a*t+2*d*|t|) := by
    intro t x hx
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _)]
    have ht : |t| ≤ 1/d * exp (d*|t|) := by simpa using power_exp hd 1 t
    refine (mul_le_mul_of_nonneg_right ht (exp_pos _).le).trans ?_
    rw [mul_assoc,←exp_add]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)
    rw [Metric.mem_ball,Real.dist_eq,abs_lt] at hx
    rcases le_total 0 t with H|H
    · rw [abs_of_nonneg H]; nlinarith
    · rw [abs_of_nonpos H]; nlinarith
  obtain ⟨ht,h⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x t : ℝ => exp (x*t)) (F' := fun x t : ℝ => t*exp (x*t))
    hd (Eventually.of_forall fun _ => Continuous.aestronglyMeasurable (by fun_prop))
    hn (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ B) (hte.const_mul _)
      (ae_of_all _ fun t x _ => by simpa [mul_comm] using ((hasDerivAt_id' x).mul_const t).exp)
  refine ⟨hn,ht,he.self_of_nhds,h.unique (HasDerivAt.congr_of_eventuallyEq ?_ he)⟩
  simpa using (hasDerivAt_const a b).div (hasDerivAt_id' a) ha

lemma exp_left (ha : 0 < a) :
    TwoInt (Set.Iic 0) (fun t => exp (a*t)) (1/a) (-1/a^2) := by
  refine half_integral (show 0 < a/4 by positivity) ha.ne' ?_
    (integrableOn_exp_mul_Iic ha 0) ?_
  · refine (integrableOn_exp_mul_Iic (show 0 < a/2 by positivity) 0).congr_fun ?_ measurableSet_Iic
    intro t ht
    dsimp only
    rw [abs_of_nonpos (Set.mem_Iic.mp ht)]
    congr 1;ring
  · filter_upwards [lt_mem_nhds ha] with x hx
    simp [integral_exp_mul_Iic hx]

lemma exp_right (ha : a < 0) :
    TwoInt (Set.Ioi 0) (fun t => exp (a*t)) (-1/a) (1/a^2) := by
  have h : - - (1:ℝ)/a^2 = 1/a^2 := by ring
  rw [← h]
  refine half_integral (show 0 < -a/4 by linarith) ha.ne ?_
    (integrableOn_exp_mul_Ioi ha 0) ?_
  · refine (integrableOn_exp_mul_Ioi (show a/2 < 0 by linarith) 0).congr_fun ?_ measurableSet_Ioi
    intro t ht
    dsimp only
    rw [abs_of_nonneg (Set.mem_Ioi.mp ht).le]
    congr 1;ring
  · filter_upwards [gt_mem_nhds ha] with x hx
    simp [integral_exp_mul_Ioi hx]

end Dilation
