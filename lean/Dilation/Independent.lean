import Dilation.Base

/-!
Purely finite product averages. Off-diagonal covariances vanish by factorization,
including for an empty index set.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

/-- A probability weight on a finite type. -/
structure Law {κ : Type*} [Fintype κ] (w : κ → ℝ) : Prop where
  nn : ∀ x, 0 ≤ w x
  one : ∑ x, w x = 1

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def joint (w : ι → κ → ℝ) (a : ι → κ) := ∏ i, w i (a i)

variable [DecidableEq ι] {w : ι → κ → ℝ}

lemma independent (h : ∀ i, Law (w i)) : Law (joint w) := by
  refine ⟨fun a => prod_nonneg fun i _ => (h i).nn _,?_⟩
  rw [show ∑ a, joint w a = ∏ i, ∑ x, w i x by rw [Fintype.prod_sum];rfl]
  exact prod_eq_one fun i _ => (h i).one

lemma mean_single (h : ∀ i, Law (w i)) (i : ι) (f : κ → ℝ) :
    ∑ a, joint w a * f (a i) = ∑ x, w i x * f x := by
  let V (j : ι) (x : κ) := w j x * (if j = i then f x else 1)
  have ht (j : ι) : (∑ x, V j x) = if j = i then (∑ x, w i x * f x) else 1 := by
    by_cases hj : j = i
    · subst j; simp [V]
    · simp [V,hj,(h j).one]
  have g (a : ι → κ) : joint w a * f (a i) = ∏ j, V j (a j) := by
    simp only [V,joint,prod_mul_distrib,Fintype.prod_ite_eq']
  simp_rw [g]
  rw [← Fintype.prod_sum V]
  simp_rw [ht]
  simp

lemma mean_off (i j : ι) (hij : i ≠ j) (f g : κ → ℝ)
    (hf : ∑ x, w i x * f x = 0) :
    ∑ a, joint w a * (f (a i) * g (a j)) = 0 := by
  let V (k : ι) (x : κ) :=
    w k x * ((if k = i then f x else 1) * (if k = j then g x else 1))
  have h (a : ι → κ) : joint w a * (f (a i) * g (a j)) = ∏ k, V k (a k) := by
    simp only [V,joint,prod_mul_distrib,Fintype.prod_ite_eq']
  simp_rw [h]
  rw [← Fintype.prod_sum V]
  exact prod_eq_zero (mem_univ i) (by simp [V,hij,hf])

lemma mean_square (h : ∀ i, Law (w i)) (f : ι → κ → ℝ)
    (hf : ∀ i, ∑ x, w i x * f i x = 0) :
    ∑ a, joint w a * (∑ i, f i (a i))^2 =
      ∑ i, ∑ x, w i x * (f i x)^2 := by
  simp only [sq, sum_mul_sum]
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm,sum_eq_single i]
  · exact mean_single h i (fun x => f i x * f i x)
  · intro j _ hj
    exact mean_off i j hj.symm _ _ (hf i)
  · simp

/-- Product-law variance, with deterministic upper bounds for each coordinate. -/
lemma variance_le (h : ∀ i, Law (w i)) (f : ι → κ → ℝ) (m R : ι → ℝ)
    (hm : ∀ i, ∑ y, w i y * f i y = m i)
    (hR : ∀ i y, |f i y| ≤ R i) :
    ∑ a, joint w a * ((∑ i, f i (a i)) - ∑ i, m i)^2 ≤ ∑ i, R i ^ 2 := by
  simp only [← sum_sub_distrib]
  have z (i : ι) : ∑ y, w i y * (f i y - m i) = 0 := by
    simp only [mul_sub,sum_sub_distrib,hm,← sum_mul,(h i).one,one_mul,sub_self]
  rw [mean_square h (fun i y => f i y - m i) z]
  refine sum_le_sum fun i _ => ?_
  have v : ∑ y, w i y * (f i y)^2 ≤ R i ^ 2 := by
    calc
      _ ≤ ∑ y, w i y * R i ^ 2 := by
        refine sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ ((h i).nn y)
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hR i y) 2
      _ = _ := by rw [← sum_mul,(h i).one,one_mul]
  have hh : (∑ y, w i y * (f i y - m i)^2) = (∑ y, w i y * (f i y)^2) -
      2 * (∑ y, w i y * f i y) * m i + (∑ y, w i y) * m i ^ 2 := by
    simp only [mul_sum,sum_mul,← sum_sub_distrib,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [hh,hm,(h i).one]
  nlinarith

end Dilation
