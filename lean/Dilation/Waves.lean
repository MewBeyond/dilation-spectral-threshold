import Dilation.Space

/-!
Exact orthogonality and correlation of real tones with complex amplitudes on the circle.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

open scoped ComplexConjugate

abbrev eChar (j : ℤ) (x : Torus) : ℂ := fourier j x

def tone (c : ℂ) (j : ℕ) (x : Torus) := 2 * (c * eChar j x).re

def hat (f : Torus → ℝ) (j : ℤ) := fourierCoeff (fun x => (f x : ℂ)) j

lemma int_cont {E : Type} [NormedAddCommGroup E] {f : Torus → E} (h : Continuous f) :
    Integrable f haar := h.integrable_of_hasCompactSupport (.of_compactSpace _)

lemma sq_cont {f : Torus → ℝ} (h : Continuous f) : Square f :=
  h.memLp_of_hasCompactSupport (.of_compactSpace _)

@[simp] lemma eChar_norm (j : ℤ) (x : Torus) : ‖eChar j x‖ = 1 := by
  simp [eChar, fourier_apply]

lemma eChar_dilate (n : ℕ) (j : ℤ) (x : Torus) :
    eChar j (n • x) = eChar (j * n) x := by
  rw [eChar,eChar,fourier_apply,fourier_apply,mul_smul]
  simp

lemma eChar_orth (k j : ℤ) :
    ∫ x, eChar j x * conj (eChar k x) ∂haar = if k = j then 1 else 0 := by
  rw [← (orthonormal_iff_ite.mp (orthonormal_fourier (T := 1))) k j, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_fourierLp (T := 1) 2 k,coeFn_fourierLp (T := 1) 2 j] with x h g
  rw [RCLike.inner_apply,h,g]

lemma eChar_int (j : ℤ) : ∫ x, eChar j x ∂haar = if j = 0 then 1 else 0 := by
  simpa [eChar,eq_comm] using eChar_orth 0 j

lemma tone_cont (c : ℂ) (j : ℕ) : Continuous (tone c j) := by
  unfold tone eChar
  fun_prop

lemma tone_complex (c : ℂ) (j : ℕ) (x : Torus) :
    (tone c j x : ℂ) = c * eChar j x + conj c * eChar (-↑j) x := by
  rw [tone,← Complex.add_conj,map_mul,← fourier_neg]

lemma tone_dilate (n : ℕ) (c : ℂ) (j : ℕ) (x : Torus) :
    tone c j (n • x) = tone c (n*j) x := by
  simp only [tone,eChar_dilate,Nat.cast_mul,mul_comm (n : ℤ)]

lemma hat_int (f : Torus → ℝ) (j : ℤ) :
    hat f j = ∫ x, (f x : ℂ) * conj (eChar j x) ∂haar := by
  simp only [hat,fourierCoeff,fourier_neg,smul_eq_mul,eChar,haar]
  simp_rw [mul_comm _ (↑(f _):ℂ)]

lemma hat_neg (f : Torus → ℝ) (k : ℤ) : hat f (-k) = conj (hat f k) := by
  simp only [hat_int,← integral_conj,map_mul,Complex.conj_ofReal,eChar,fourier_neg]

lemma tone_hat (c : ℂ) (j : ℕ) (k : ℤ) :
    hat (tone c j) k = (if k = j then c else 0) + (if k = -↑j then conj c else 0) := by
  rw [hat_int]
  simp_rw [tone_complex,add_mul,mul_assoc]
  rw [integral_add (int_cont (by unfold eChar; fun_prop))
    (int_cont (by unfold eChar; fun_prop)),integral_const_mul,integral_const_mul,
    eChar_orth,eChar_orth]
  simp [mul_ite]

lemma hat_inner {f : Torus → ℝ} (hf : Square f) (c : ℂ) (j : ℕ) :
    inner ℝ (vec f) (vec (tone c j)) = 2 * (hat f j * conj c).re := by
  rw [vec_inner hf (sq_cont (tone_cont ..)),hat_int,← integral_mul_const]
  have h : Integrable (fun x => (↑(f x) : ℂ) * conj (eChar j x) * conj c) haar := by
    apply Integrable.mul_const
    refine (hf.ofReal (K := ℂ)).integrable_mul (q := 2) ?_
    exact (show Continuous (fun x => conj (eChar j x)) by unfold eChar; fun_prop
      ).memLp_of_hasCompactSupport (.of_compactSpace _)
  rw [show (∫ x, ↑(f x) * conj (eChar j x) * conj c ∂haar).re =
    ∫ x, (↑(f x) * conj (eChar j x) * conj c).re ∂haar from (integral_re h).symm,
    ← integral_const_mul]
  congr 1
  ext x
  simp [tone]
  ring

lemma tone_inner (c d : ℂ) {j k : ℕ} (hj : 0 < j) :
    inner ℝ (vec (tone c j)) (vec (tone d k)) =
      if j = k then 2 * (c * conj d).re else 0 := by
  rw [hat_inner (sq_cont (tone_cont ..)),tone_hat]
  have h : (k : ℤ) ≠ -↑j := by omega
  simp [h,eq_comm]
  split <;> simp

lemma tone_power (c : ℂ) {j : ℕ} (hj : 0 < j) :
    power (tone c j) = 2 * ‖c‖^2 := by
  rw [← vec_norm (sq_cont (tone_cont ..)),← real_inner_self_eq_norm_sq,
    tone_inner _ _ hj,if_pos rfl,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

end Dilation
