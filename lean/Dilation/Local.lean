import Dilation.Jacobi

/-!
Split the geometric kernel into the identity, a path adjacency term and a tail with a
dimension-free row sum.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

/-- Kernel on one prime's exponent chain. -/
def chain (d : ℕ) (z : ℝ) (i j : Fin (d+1)) : ℝ :=
  z ^ (i.val - j.val + (j.val - i.val))

variable {d : ℕ} {z : ℝ}

theorem chain_symm (z : ℝ) (i j : Fin (d+1)) : chain d z i j = chain d z j i := by
  unfold chain
  rw [add_comm]

@[simp] theorem chain_diag (z : ℝ) (i : Fin (d+1)) : chain d z i i = 1 := by
  simp [chain]

lemma chain_nn (hz : 0 ≤ z) (i j : Fin (d+1)) : 0 ≤ chain d z i j :=
  pow_nonneg hz _

def far (d k : ℕ) (z : ℝ) (i j : Fin (d+1)) : ℝ :=
  if i.val + k ≤ j.val then z ^ (j.val-i.val) else 0

lemma far_nn (k : ℕ) (hz : 0 ≤ z) (i j : Fin (d+1)) : 0 ≤ far d k z i j := by
  unfold far
  split <;> positivity

lemma geo_subsum {ι : Type*} {s : Finset ι} (hz : 0 ≤ z) (hz1 : z < 1)
    (f : ι → ℕ) (hf : Set.InjOn f s) :
    ∑ i ∈ s, z ^ f i ≤ (1-z)⁻¹ := by
  rw [← tsum_geometric_of_lt_one hz hz1, ← sum_image (f := fun a => z^a) hf]
  exact (summable_geometric_of_lt_one hz hz1).sum_le_tsum _ (fun i _ => pow_nonneg hz i)

lemma far_row (k : ℕ) (hz : 0 ≤ z) (hz1 : z < 1) (i : Fin (d+1)) :
    ∑ j, far d k z i j ≤ z^k / (1-z) := by
  unfold far
  rw [← sum_filter, div_eq_mul_inv]
  let J : Finset (Fin (d+1)) := {j : Fin (d+1) | i.val + k ≤ j.val}
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (geo_subsum (s:=J) hz hz1 (fun j => j.val-i.val-k) ?_) (pow_nonneg hz k))
  · rw [mul_sum]
    apply sum_le_sum
    intro j hj
    have h := (mem_filter.mp hj).2
    rw [← pow_add,show k + (j.val-i.val-k) = j.val-i.val by omega]
  · intro j hj t ht he
    dsimp [J] at *
    simp only [mem_coe,mem_filter,mem_univ,true_and] at hj ht
    apply Fin.ext
    omega

lemma far_col (k : ℕ) (hz : 0 ≤ z) (hz1 : z < 1) (j : Fin (d+1)) :
    ∑ i, far d k z i j ≤ z^k / (1-z) := by
  unfold far
  rw [← sum_filter, div_eq_mul_inv]
  let J : Finset (Fin (d+1)) := {i : Fin (d+1) | i.val+k ≤ j.val}
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (geo_subsum (s:=J) hz hz1 (fun i => j.val-i.val-k) ?_) (pow_nonneg hz k))
  · rw [mul_sum]
    apply sum_le_sum
    intro i hi
    have h := (mem_filter.mp hi).2
    rw [← pow_add,show k + (j.val-i.val-k) = j.val-i.val by omega]
  · intro i hi t ht he
    dsimp [J] at *
    simp only [mem_coe,mem_filter,mem_univ,true_and] at hi ht
    apply Fin.ext
    omega

variable {ι : Type*} [Fintype ι]

lemma form_nn {x : ι → ℝ} {A : ι → ι → ℝ} (ha : ∀ i j, 0 ≤ A i j) (hx : ∀ i, 0 ≤ x i) :
    0 ≤ form A x := sum_nonneg fun i _ => sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (hx _) (hx _)) (ha i j)

lemma form_le {A : ι → ι → ℝ} {R : ℝ} (ha : ∀ i j, 0 ≤ A i j)
    (hr : ∀ i, ∑ j, A i j ≤ R) (hc : ∀ j, ∑ i, A i j ≤ R) (x : ι → ℝ) :
    form A x ≤ R * mass x := by
  have row : ∑ i, ∑ j, x i ^ 2 * A i j ≤ R * mass x := by
    simp only [← mul_sum]
    unfold mass
    rw [mul_sum]
    exact sum_le_sum fun i _ => by rw [mul_comm R]; exact mul_le_mul_of_nonneg_left (hr i) (sq_nonneg _)
  have col : ∑ i, ∑ j, x j ^ 2 * A i j ≤ R * mass x := by
    rw [sum_comm]
    simp only [← mul_sum]
    unfold mass
    rw [mul_sum]
    exact sum_le_sum fun j _ => by rw [mul_comm R]; exact mul_le_mul_of_nonneg_left (hc j) (sq_nonneg _)
  suffices 2 * form A x ≤ ∑ i, ∑ j, (x i ^ 2 * A i j + x j ^ 2 * A i j) by
    simp only [sum_add_distrib] at this
    linarith
  simp only [form,mul_sum]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => by
    nlinarith only [mul_nonneg (sq_nonneg (x i-x j)) (ha i j)]

lemma form_add (A B : ι → ι → ℝ) (x : ι → ℝ) :
    form (fun i j => A i j + B i j) x = form A x + form B x := by
  simp [form,mul_add,sum_add_distrib]

lemma form_flip (A : ι → ι → ℝ) (x : ι → ℝ) :
    form (fun i j => A j i) x = form A x := by
  unfold form
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [mul_comm (x j)]

lemma chain_split (z : ℝ) (x : Vec d) :
    form (chain d z) x = mass x + 2 * form (far d 1 z) x := by
  have hh : chain d z = fun i j => (if i = j then (1:ℝ) else 0) +
      (far d 1 z i j + far d 1 z j i) := by
    funext i j
    by_cases h : i=j
    · subst j; simp [far]
    rw [if_neg h]
    unfold chain far
    split_ifs <;> simp <;>
      first | omega | congr 1; omega
  rw [hh,form_add,form_add,form_flip (far d 1 z),two_mul]
  simp [form,mass,← sq]

lemma chain_second (z : ℝ) (x : Vec d) :
    form (chain d z) x = mass x + z * step x + 2 * form (far d 2 z) x := by
  let a (i j : Fin (d+1)) : ℝ := if i.val+1 = j.val then z else 0
  have h : far d 1 z = fun i j => a i j + far d 2 z i j := by
    funext i j
    unfold far a
    by_cases h : i.val+1 = j.val
    · simp [h,show ¬(i.val+2 ≤ j.val) by omega,show j.val-i.val=1 by omega]
    simp only [if_neg h,zero_add,show (i.val+1 ≤ j.val) = (i.val+2 ≤ j.val) by apply propext; omega]
  have h' : form a x = (∑ i : Fin d, x i.castSucc * x i.succ) * z := by
    unfold form
    rw [Fin.sum_univ_castSucc]
    have last : ∀ j : Fin (d+1), a (Fin.last d) j = 0 :=
      fun j => if_neg (by simp; omega)
    simp only [last, mul_zero, sum_const_zero,add_zero,sum_mul]
    apply sum_congr rfl
    intro i _
    rw [sum_eq_single i.succ]
    · simp [a]
    · intro j _ hn
      simp [a,show i.val+1 ≠ j.val from fun h => hn (Fin.ext h.symm)]
    · simp
  rw [chain_split,h,form_add,h',step]
  ring

end Dilation
