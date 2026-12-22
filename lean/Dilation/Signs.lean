import Dilation.Selection

/-!
Independent signs on a finite set give the second and fourth moments by toggling a
coordinate.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

variable {ι : Type} [Fintype ι]

def signAt (ε : ι → Bool) (i : ι) : ℝ := if ε i then 1 else -1

omit [Fintype ι] in
lemma sign_sq (ε : ι → Bool) (i : ι) : signAt ε i ^ 2 = 1 := by
  unfold signAt
  split <;> norm_num

def toggle (i : ι) : (ι → Bool) ≃ (ι → Bool) := by
  classical
  let g := fun (ε : ι → Bool) j => if i = j then !(ε j) else ε j
  have h : Function.Involutive g := by
    intro ε
    funext j
    unfold g
    by_cases he : i = j <;> simp [he]
  exact ⟨g,g,h,h⟩

omit [Fintype ι] in
lemma sign_toggle (i : ι) (ε : ι → Bool) :
    signAt (toggle i ε) i = -signAt ε i := by
  classical
  cases h : ε i <;> simp [signAt,toggle,h]

omit [Fintype ι] in
lemma sign_same {i j : ι} (h : i ≠ j) (ε : ι → Bool) :
    signAt (toggle i ε) j = signAt ε j := by
  classical
  simp [signAt,toggle,h]

def signed (S : Finset ι) (w : ι → ℝ) (ε : ι → Bool) :=
  ∑ i ∈ S, signAt ε i * w i

omit [Fintype ι] in
lemma signed_toggle [DecidableEq ι] {S : Finset ι} (w : ι → ℝ) {i : ι} (hi : i ∉ S)
    (ε : ι → Bool) :
    signed (insert i S) w (toggle i ε) = -signAt ε i * w i + signed S w ε := by
  rw [signed,sum_insert hi,sign_toggle,signed]
  congr 1
  exact sum_congr rfl fun j hj => by rw [sign_same (by rintro rfl;contradiction)]

variable [DecidableEq ι]

lemma toggle_mean (i : ι) (f : (ι → Bool) → ℝ) :
    𝔼 ε, f ε = (𝔼 ε, (f ε + f (toggle i ε)) / 2) := by
  have he : (𝔼 ε, f ε) = 𝔼 ε, f (toggle i ε) :=
    Fintype.expect_equiv (toggle i).symm f _ (by intro; simp)
  rw [← expect_div,expect_add_distrib,← he]
  ring

lemma sign_moments (w : ι → ℝ) (S : Finset ι) :
    (𝔼 ε, signed S w ε ^ 2) = ∑ i ∈ S, w i^2 ∧
    (𝔼 ε, signed S w ε ^ 4) ≤ 3 * (∑ i ∈ S, w i^2)^2 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [signed]
  | @insert i S hi ih =>
    have h (ε : ι → Bool) : signed (insert i S) w ε = signAt ε i * w i + signed S w ε :=
      sum_insert hi
    rw [sum_insert hi]
    constructor
    · rw [toggle_mean i (fun ε => signed (insert i S) w ε ^ 2)]
      calc
        _ = 𝔼 ε, (w i^2 + signed S w ε^2) := expect_congr rfl fun ε _ => by
          rw [signed_toggle w hi,h]
          linear_combination w i^2 * sign_sq ε i
        _ = _ := by rw [expect_add_distrib,expect_const univ_nonempty,ih.1]
    · rw [toggle_mean i (fun ε => signed (insert i S) w ε ^ 4)]
      calc
        _ = 𝔼 ε, (w i^4 + 6*w i^2 * signed S w ε^2 + signed S w ε^4) :=
          expect_congr rfl fun ε _ => by
            rw [signed_toggle w hi,h]
            linear_combination (w i^4 * (signAt ε i^2+1) + 6*w i^2 * signed S w ε^2) * sign_sq ε i
        _ ≤ _ := by
          rw [expect_add_distrib,expect_add_distrib,expect_const univ_nonempty,← mul_expect,ih.1]
          nlinarith [ih.2,sq_nonneg (w i^2)]

end Dilation
