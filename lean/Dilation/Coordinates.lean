import Dilation.Crossing

/-!
Change from the multiplicative variable to log coordinates, then translate and scale.
The Jacobian is included in the density.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

variable {s a : ℝ}

lemma transform {f f' g h : ℝ → ℝ} {T : Set ℝ} (hi : Function.Injective f)
    (hr : Set.range f = T) (hd : ∀ x, HasDerivAt f (f' x) x)
    (hp : ∀ x, 0 < f' x) (he : ∀ x, f' x * g (f x) = h x) :
    (IntegrableOn g T ↔ Integrable h) ∧ (∫ t in T, g t) = ∫ x, h x := by
  have hs : f '' Set.univ = T := Set.image_univ.trans hr
  have hw : ∀ x ∈ Set.univ, HasDerivWithinAt f (f' x) Set.univ x :=
    fun x _ => (hd x).hasDerivWithinAt
  rw [← hs,integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ hw hi.injOn,
    integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ hw hi.injOn,
    integrableOn_univ,Measure.restrict_univ]
  simp only [abs_of_pos (hp _),smul_eq_mul,he,and_self]

lemma H_integral (ha : a ∈ Set.Ioo (0:ℝ) 1) :
    IntegrableOn (fun r : ℝ => r^(a-1) * F r) (Set.Ioi 0) ∧
    H a = ∫ r in Set.Ioi (0:ℝ), r^(a-1) * F r := by
  obtain ⟨ht,hv⟩ := transform (g := fun r => r^(a-1)*F r) (h := rho a)
    exp_injective range_exp hasDerivAt_exp exp_pos (fun x => by
      dsimp only
      rw [rho,rpow_def_of_pos (exp_pos _),log_exp,← mul_assoc,← exp_add]
      ring_nf)
  exact ⟨ht.mpr (rho_integrable ha),hv.symm⟩

def J (s c : ℝ) := ∫ x in Set.Ioi (0:ℝ), x^(-s) * F (c * x^s)

def density (s l u : ℝ) := exp ((1-s)*u) * F (exp (l+s*u))

def scaleJ (s l : ℝ) := q s * exp (-alpha s * l)
def leadJ (s l : ℝ) := scaleJ s l * H (alpha s)

lemma density_scale (hs : RangeOK s) (l t : ℝ) :
    q s * density s l (q s*(t-l)) = scaleJ s l * rho (alpha s) t := by
  have he : l+s*(q s*(t-l)) = t := by rw [← mul_assoc,hs.sq_eq]; ring
  have he' : (1-s)*(q s*(t-l)) = -alpha s*l + alpha s*t := by
    unfold alpha
    linear_combination (l-t) * hs.sq_eq
  unfold density scaleJ rho
  rw [he,he',exp_add]
  ring

lemma change_density (hs : RangeOK s) (l : ℝ) (w : ℝ → ℝ) :
    (Integrable (fun u => w u * density s l u) ↔
      Integrable fun t => scaleJ s l * (w (q s*(t-l)) * rho (alpha s) t)) ∧
    (∫ u, w u * density s l u) = scaleJ s l *
      ∫ t, w (q s*(t-l)) * rho (alpha s) t := by
  let f := fun t => q s*(t-l)
  have hf : Function.Bijective f := by
    refine ⟨fun x y h => sub_left_inj.mp (mul_left_cancel₀ hs.q_pos.ne' h),fun u => ?_⟩
    exact ⟨s*u+l, by unfold f; rw [add_sub_cancel_right,← mul_assoc,mul_comm (q s),hs.sq_eq,one_mul]⟩
  have h := transform (g := fun u => w u * density s l u)
    (h := fun t => scaleJ s l * (w (f t) * rho (alpha s) t))
    hf.1 (Set.range_eq_univ.mpr hf.2) (f' := fun _ => q s)
    (fun x => by simpa using ((hasDerivAt_id' x).sub_const l).const_mul (q s))
    (fun _ => hs.q_pos) (fun t => by
      unfold f
      rw [mul_left_comm, density_scale hs]
      ring)
  simpa only [integrableOn_univ,Measure.restrict_univ,integral_const_mul] using h

lemma density_value (hs : RangeOK s) (l : ℝ) :
    Integrable (density s l) ∧ (∫ u, density s l u) = leadJ s l := by
  have h := change_density hs l (fun _ => 1)
  simp only [one_mul] at h
  exact ⟨h.1.mpr ((rho_integrable hs.a_mem).const_mul _),h.2⟩

lemma J_eq (hs : RangeOK s) (l : ℝ) :
    IntegrableOn (fun x : ℝ => x^(-s) * F (exp l * x^s)) (Set.Ioi 0) ∧
    J s (exp l) = leadJ s l := by
  obtain ⟨ht,hv⟩ := transform (g := fun x => x^(-s)*F (exp l*x^s)) (h := density s l)
    exp_injective range_exp hasDerivAt_exp exp_pos (fun x => by
      dsimp only
      rw [density,rpow_def_of_pos (exp_pos _),rpow_def_of_pos (exp_pos _),
        log_exp,← mul_assoc,← exp_add,← exp_add]
      ring_nf)
  exact ⟨ht.mpr (density_value hs l).1,hv.trans (density_value hs l).2⟩

end Dilation
