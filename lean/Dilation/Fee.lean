import Dilation.Lot

/-!
Control the weighted cost of a finite block from an index ceiling and its squared
coefficient mass.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

def Cheap {ι : Type} (s K η E : ℝ) (i : ι → ℕ) :=
  ∀ j, exp (K * T s (i j)) ≤ η * E

variable {ι : Type} [Fintype ι] {s K η E b : ℝ}

lemma Cheap.fee (U : Lot) (h : Cheap s K η E U.idx)
    (hη : 0 < η) (h₁ : E * mass U.amp ≤ 1) :
    U.fee s K ≤ η := by
  unfold Lot.fee
  refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (sq_nonneg (U.amp i))).trans ?_
  rw [← sum_mul, mul_comm, mul_assoc]
  exact mul_le_of_le_one_right hη.le h₁

lemma Cheap.of_log {α : Type} {i : α → ℕ} (hK : 0 ≤ K)
    (hc : ∀ j, log (i j) ≤ exp b) (hl : ∀ j, ∀ t : ℝ, log (i j) ≤ exp t → T s (i j) ≤ tau s t)
    (he : exp (K * tau s b) ≤ η * E) : Cheap s K η E i := by
  intro j
  exact (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hl j _ (hc j)) hK)).trans he

lemma finite_ceiling (i : ι → ℕ) {lo : ℕ} (hl : ∀ j, lo < i j) :
    ∃ hi, lo < hi ∧ ∀ j, i j ∈ Ioc lo hi := by
  refine ⟨lo+1+∑ j, i j,by omega,fun j => mem_Ioc.mpr ⟨hl j,?_⟩⟩
  exact (single_le_sum (f := i) (fun _ _ => Nat.zero_le _) (mem_univ j)).trans
    (Nat.le_add_left _ _)

lemma finite_price {lo : ℕ} (hs : RangeOK s) :
    ∃ L ≥ lo, ∀ n : ℕ, L < n → ∀ t : ℝ, log n ≤ exp t → T s n ≤ tau s t := by
  obtain ⟨M,hM⟩ := eventually_atTop.1 (T_upper hs)
  exact ⟨max lo M,le_max_left ..,fun i hi => hM i ((le_max_right ..).trans hi.le)⟩

end Dilation
