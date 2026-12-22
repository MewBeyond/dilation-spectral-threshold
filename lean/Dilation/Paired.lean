import Dilation.QuadraticMean

/-!
Two positive integers are determined up to exchange by their sum and product. The
diagonal is subtracted once.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

lemma two_roots {a b c d : ℕ} :
    (a+b = c+d ∧ a*b = c*d) ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  constructor
  · rintro ⟨h,h'⟩
    have he : ((a:ℤ)-c) * ((a:ℤ)-d) = 0 := by
      have h₁ : (a:ℤ)+b = c+d := by exact_mod_cast h
      have h₂ : (a:ℤ)*b = c*d := by exact_mod_cast h'
      nlinarith
    rcases mul_eq_zero.mp he with h₀ | h₀ <;> omega
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> constructor <;> ring

variable {ι : Type} [Fintype ι]

def matchesAt (k : ι → ℕ) (a b : ι) : ℝ := if k a = k b then 1 else 0
def squareW (w : ι → ℝ) (p : ι × ι) := w p.1 * w p.2
def pairsAt (k : ι → ℕ) (p q : ι × ι) : ℝ :=
  if k p.1 + k p.2 = k q.1 + k q.2 ∧ k p.1 * k p.2 = k q.1 * k q.2 then 1 else 0
def allAt (k : ι → ℕ) (p q : ι × ι) : ℝ :=
  if k p.1 = k p.2 ∧ k p.1 = k q.1 ∧ k p.1 = k q.2 then 1 else 0

omit [Fintype ι] in
lemma pairs_kernel (k : ι → ℕ) (p q : ι × ι) :
    pairsAt k p q =
      matchesAt k p.1 q.1 * matchesAt k p.2 q.2 +
      matchesAt k p.1 q.2 * matchesAt k p.2 q.1 - allAt k p q := by
  simp only [pairsAt,two_roots,matchesAt,allAt]
  split_ifs <;> first | norm_num1; done | grind

lemma tensor_test (w : ι → ℝ) (r : ι → ι → ℝ) :
    testSum (squareW w) (fun p q => r p.1 q.1 * r p.2 q.2) = (testSum w r)^2 := by
  unfold testSum
  rw [sq,sum_mul,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type,sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun b _ => by unfold squareW; ring

lemma swapped_test (w : ι → ℝ) (r : ι → ι → ℝ) :
    testSum (squareW w) (fun p q => r p.1 q.2 * r p.2 q.1) = (testSum w r)^2 := by
  rw [← tensor_test]
  unfold testSum
  refine sum_congr rfl fun i _ => Fintype.sum_equiv (Equiv.prodComm ..) _ _ fun j => ?_
  simp [squareW,mul_comm]

lemma fourth_paired (w : ι → ℝ) (k : ι → ℕ) :
    testSum (squareW w) (pairsAt k) =
      2*(testSum w (matchesAt k))^2 - testSum (squareW w) (allAt k) := by
  rw [two_mul,← tensor_test]
  have h := (tensor_test w (matchesAt k)).trans (swapped_test w (matchesAt k)).symm
  conv_rhs => lhs;rhs;rw [h]
  simp only [testSum,pairs_kernel,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib]

end Dilation
