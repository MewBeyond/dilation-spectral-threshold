import Dilation.Local

/-!
Polarization and positivity transport quadratic bounds through a product of two kernels.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def cross (A : ι → ι → ℝ) (x y : ι → ℝ) : ℝ := ∑ i, ∑ j, x i * y j * A i j

lemma cross_comm {A : ι → ι → ℝ} (hs : ∀ i j, A i j = A j i)
    (x y : ι → ℝ) : cross A x y = cross A y x := by
  unfold cross
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hs, mul_comm (x j)]

lemma cross_expand {A : ι → ι → ℝ} (hs : ∀ i j, A i j = A j i)
    (x y : ι → ℝ) (t : ℝ) :
    form A (fun i => x i+t*y i) = form A x + 2*t*cross A x y + t^2*form A y := by
  calc
    _ = form A x + t*cross A x y + t*cross A y x + t^2 * form A y := by
      simp only [form,cross,mul_sum,← sum_add_distrib]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    _ = _ := by rw [cross_comm hs]; ring

lemma cross_psd {A : ι → ι → ℝ} (hs : ∀ i j, A i j = A j i)
    (hp : ∀ x, 0 ≤ form A x) (x y : ι → ℝ) :
    cross A x y ≤ √(form A x) * √(form A y) := by
  have H (t : ℝ) : 0 ≤ form A x + 2*t*cross A x y + t^2*form A y := by
    rw [← cross_expand hs]
    exact hp _
  rw [← Real.sqrt_mul (hp x)]
  apply le_sqrt_of_sq_le
  rcases (hp y).eq_or_lt with h|h
  · by_cases h0 : cross A x y = 0
    · simp [← h,h0]
    have h' := H (-(form A x+1)/(2*cross A x y))
    rw [← h,mul_zero,add_zero] at h'
    field_simp at h'
    linarith
  · have h' := H (-cross A x y / form A y)
    field_simp at h'
    nlinarith only [h']

def bound (A : ι → ι → ℝ) (b : ℝ) : Prop := ∀ x, form A x ≤ b * mass x

def kron (A : ι → ι → ℝ) (B : κ → κ → ℝ) (i j : ι × κ) : ℝ :=
  A i.1 j.1 * B i.2 j.2

lemma kron_eq (A : ι → ι → ℝ) (B : κ → κ → ℝ) (x : ι × κ → ℝ) :
    form (kron A B) x =
    ∑ i, ∑ j, cross B (fun v => x (i,v)) (fun v => x (j,v)) * A i j := by
  simp only [form,Fintype.sum_prod_type,kron,cross,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun a _ =>
    sum_congr rfl fun b _ => by ring

lemma bound_kron {A : ι → ι → ℝ} {B : κ → κ → ℝ} {a b : ℝ}
    (ha : bound A a) (hb : bound B b)
    (an : 0 ≤ a) (na : ∀ i j, 0 ≤ A i j)
    (sb : ∀ i j, B i j = B j i) (pb : ∀ x, 0 ≤ form B x) :
    bound (kron A B) (a*b) := by
  intro x
  let r := fun i => fun j => x (i,j)
  rw [kron_eq]
  refine le_trans ?_ (le_trans (ha (fun i => √(form B (r i)))) ?_)
  · exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right (cross_psd sb pb _ _) (na i j)
  · rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ an
    unfold mass
    rw [Fintype.sum_prod_type,mul_sum]
    apply sum_le_sum
    intro i _
    rw [sq_sqrt (pb _)]
    exact hb _

end Dilation
