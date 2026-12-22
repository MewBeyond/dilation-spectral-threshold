import Dilation.Waves

/-!
Orthogonality of the nonconstant cosine modes at positive integral multiples.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

open scoped ComplexConjugate

def cosine (k : ℤ) (x : Torus) : ℝ := (eChar k x).re

lemma cosine_cont (k : ℤ) : Continuous (cosine k) := by
  unfold cosine eChar
  fun_prop

lemma cosine_int (k : ℤ) : ∫ x, cosine k x ∂haar = if k = 0 then 1 else 0 := by
  have h : Integrable (eChar k) haar := int_cont (fourier k).continuous
  calc
    _ = (∫ x, eChar k x ∂haar).re := integral_re h
    _ = _ := by rw [eChar_int];split <;> simp

lemma cosine_product (k l : ℤ) (x : Torus) :
    cosine k x * cosine l x = (cosine (k+l) x + cosine (k-l) x)/2 := by
  unfold cosine eChar
  rw [sub_eq_add_neg,fourier_add,fourier_add,fourier_neg]
  simp

lemma cosine_dot {k l : ℤ} (h : k + l ≠ 0) :
    inner ℝ (vec (cosine k)) (vec (cosine l)) = if k = l then 1/2 else 0 := by
  rw [vec_inner (sq_cont (cosine_cont _)) (sq_cont (cosine_cont _))]
  simp_rw [cosine_product]
  rw [integral_div,integral_add (int_cont (cosine_cont _)) (int_cont (cosine_cont _)),
    cosine_int,cosine_int,if_neg h]
  simp [sub_eq_zero]
  split <;> simp

variable {ι : Type} [Fintype ι]

def centeredMode (i : ι → ℕ) (k : ℤ) (x : Torus) :=
  (𝔼 j, cosine k (i j • x)) - (∫ y, cosine k y ∂haar)

lemma mode_cont (i : ι → ℕ) (k : ℤ) : Continuous (centeredMode i k) := by
  unfold centeredMode cosine eChar
  simp only [expect_eq_sum_div_card]
  fun_prop

lemma centeredMode_ne (i : ι → ℕ) {k : ℤ} (hk : k ≠ 0) :
    vec (centeredMode i k) = (Fintype.card ι:ℝ)⁻¹ • ∑ j, vec (cosine (k*i j)) := by
  have he : centeredMode i k = fun x =>
      (Fintype.card ι:ℝ)⁻¹ * ∑ j, cosine (k*i j) x := by
    funext x
    simp [centeredMode,cosine_int,hk,expect_eq_sum_div_card,div_eq_inv_mul,
      show ∀ j, cosine k (i j • x) = cosine (k*i j) x by
        intro j; rw [cosine,cosine,eChar_dilate]]
  rw [he,vec_mul (memLp_finset_sum univ
    (f := fun j => cosine (k*i j)) (fun _ _ => sq_cont (cosine_cont _))),
    vec_sum _ (F := fun j => cosine (k*i j)) (fun _ _ => sq_cont (cosine_cont _))]

lemma mode_bound [Nonempty ι] {i : ι → ℕ} (hi : Function.Injective i)
    (hp : ∀ j, 0 < i j) (k : ℤ) :
    ‖vec (centeredMode i k)‖ ≤ (√(Fintype.card ι : ℝ))⁻¹ := by
  have hc : 0 < (Fintype.card ι:ℝ) := by exact_mod_cast Fintype.card_pos
  classical
  by_cases hk : k = 0
  · subst k
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [vec_norm (sq_cont (mode_cont ..))]
    have he : centeredMode i 0 = fun _ => 0 := by
      funext x
      simp [centeredMode,cosine,eChar,expect_const univ_nonempty]
    rw [he,power]
    simp
  have hd (a b : ι) : inner ℝ (vec (cosine (k*i a))) (vec (cosine (k*i b))) =
      if a = b then 1/2 else 0 := by
    have hh : k*(i a:ℤ) + k*i b ≠ 0 := by
      rw [← mul_add]
      exact mul_ne_zero hk (by have := hp a;omega)
    rw [cosine_dot hh]
    simp only [mul_right_inj' hk,Int.natCast_inj,hi.eq_iff]
  rw [centeredMode_ne i hk,norm_smul,Real.norm_of_nonneg (by positivity)]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow,inv_pow,inv_pow,Real.sq_sqrt hc.le,← real_inner_self_eq_norm_sq,sum_inner]
  simp_rw [inner_sum,hd]
  simp only [sum_ite_eq,mem_univ,if_true,sum_const,card_univ,nsmul_eq_mul]
  field_simp
  norm_num

end Dilation
