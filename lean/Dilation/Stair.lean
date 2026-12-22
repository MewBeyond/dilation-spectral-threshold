import Dilation.Bilinear

/-!
A triangular Gram representation for the local geometric kernels also detects the last
nonzero coordinate.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

def stair (z : ℝ) (i k : ℕ) : ℝ :=
  if k ≤ i then (if k = 0 then 1 else √(1-z^2)) * z^(i-k) else 0

variable {z : ℝ}

lemma stair_norm (hz : 0 ≤ z) (hz1 : z < 1) (n : ℕ) :
    ∑ j ∈ range (n+1), (stair z n j)^2 = 1 := by
  induction n with
  | zero => simp [stair]
  | succ n ih =>
    have h : 0 ≤ 1-z^2 := by nlinarith
    rw [sum_range_succ]
    have jlast : stair z (n+1) (n+1) = √(1-z^2) := by simp [stair]
    rw [jlast, sq_sqrt h]
    have e : ∑ j ∈ range (n+1), (stair z (n+1) j)^2 =
        (∑ j ∈ range (n+1), (stair z n j)^2) * z^2 := by
      rw [sum_mul]
      apply sum_congr rfl
      intro j hj
      have hj' := mem_range.mp hj
      rw [← mul_pow]
      simp [stair,show j ≤ n+1 by omega,show j ≤ n by omega,
        show n+1-j=n-j+1 by omega,pow_succ,mul_assoc]
    rw [e,ih]; ring

lemma stair_cross (hz : 0 ≤ z) (hz1 : z < 1)
    (d i j : ℕ) (h : i ≤ j) (hj : j ≤ d) :
    ∑ k ∈ range (d+1), stair z i k * stair z j k = z^(j-i) := by
  rw [← sum_subset (range_mono (show i+1 ≤ d+1 by omega)) (by
        intro k _ hk
        have h' : ¬ k ≤ i := by simp at hk; omega
        simp [stair,h'])]
  conv_rhs => rw [← one_mul (z ^ _), ← stair_norm hz hz1 i, sum_mul]
  apply sum_congr rfl
  intro k hk
  have hk' := mem_range.mp hk
  simp only [stair,if_pos (show k ≤ i by omega), if_pos (show k ≤ j by omega),
    show j-k=i-k+(j-i) by omega,pow_add]
  ring

def gram {ι κ : Type*} [Fintype κ] (T : ι → κ → ℝ) (i j : ι) := ∑ k, T i k * T j k

lemma chain_gram (d : ℕ) (hz : 0 ≤ z) (hz1 : z < 1) :
    chain d z = gram (fun i k : Fin (d+1) => stair z i.val k.val) := by
  funext i j
  unfold gram
  rw [Fin.sum_univ_eq_sum_range (fun k => stair z i.val k * stair z j.val k)]
  rcases le_total i.val j.val with h|h
  · rw [stair_cross hz hz1 d i j h (by omega)]
    simp [chain,Nat.sub_eq_zero_of_le h]
  · simp_rw [mul_comm (stair z i.val _)]
    rw [stair_cross hz hz1 d j i h (by omega)]
    simp [chain,Nat.sub_eq_zero_of_le h]

lemma stair_ne (hz : 0 ≤ z) (hz1 : z < 1) (i : ℕ) : stair z i i ≠ 0 := by
  simp only [stair, if_pos le_rfl, Nat.sub_self,pow_zero,mul_one]
  split
  · exact one_ne_zero
  · exact (sqrt_pos.2 (by nlinarith)).ne'

lemma stair_support (i k : ℕ) (h : stair z i k ≠ 0) : k ≤ i := by
  by_contra! g
  exact h (if_neg g.not_ge)

end Dilation
