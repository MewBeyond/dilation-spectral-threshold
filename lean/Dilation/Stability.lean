import Dilation.TriBounds

/-!
The shortened budget changes the main term and both corrections by at most the
normalized cubic error.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

variable {s b t R : ℝ}

lemma opt_bound (s : ℝ) {t : ℝ} (hp : 0 < t) (ht : t ≤ 1) :
    optimum s t ≤ |C s| + |firstTerm s| + |secondTerm s| := by
  unfold optimum
  exact (le_abs_self _).trans ((abs_pair (abs_pair le_rfl
    (abs_prod ((abs_of_pos hp).le.trans ht) le_rfl))
      (abs_prod ((abs_of_nonneg (sq_nonneg t)).le.trans (pow_le_one₀ hp.le ht)) le_rfl)).trans_eq
        (by ring))

lemma retreat_inverse (hb : 2 ≤ b) :
    0 ≤ 1/retreat b - 1/b ∧ 1/retreat b - 1/b ≤ 1/b^3 := by
  have hp : 1 ≤ retreat b := (show 1 ≤ b/2 by linarith).trans (retreat_bounds hb).1
  have hg : 0 < b := by linarith
  have hu := zero_lt_one.trans_le hp
  refine ⟨sub_nonneg.mpr (one_div_le_one_div_of_le hu (retreat_bounds hb).2),?_⟩
  rw [show 1/retreat b-1/b = (b-retreat b)/(retreat b*b) by field_simp,show b-retreat b=1/b^3 by unfold retreat;ring]
  exact div_le_self (by positivity) (one_le_mul_of_one_le_of_one_le hp (by linarith))

lemma retreat_optimum (s : ℝ) (hb : 2 ≤ b) :
    |optimum s (1/b) - optimum s (1/retreat b)| ≤
      (|firstTerm s| + 2*|secondTerm s|)/b^3 := by
  have hp : 1 ≤ retreat b := (show 1 ≤ b/2 by linarith).trans (retreat_bounds hb).1
  have hu := zero_lt_one.trans_le hp
  have hg : 0 < b := by linarith
  have hi : 1/retreat b + 1/b ≤ 2 := by
    linarith [(one_div_le_one_div_of_le zero_lt_one hp),
      one_div_le_one_div_of_le zero_lt_one (show 1 ≤ b by linarith)]
  rw [abs_sub_comm,show optimum s (1/retreat b)-optimum s (1/b) =
    (1/retreat b-1/b) *
      (firstTerm s+(1/retreat b+1/b)*secondTerm s) by unfold optimum;ring]
  exact (abs_prod ((abs_of_nonneg (retreat_inverse hb).1).le.trans (retreat_inverse hb).2)
    (abs_pair le_rfl (abs_prod ((abs_of_nonneg (by positivity)).le.trans hi) le_rfl))).trans_eq
      (by ring)

def retreatCost (s R : ℝ) :=
  (|firstTerm s| + 2*|secondTerm s|) + 8*R + (|C s| + |firstTerm s| + |secondTerm s|)

lemma retreat_stable (s : ℝ) (hb : 2 ≤ b) (hR : 0 < R) :
    optimum s (1/b) - retreatCost s R / b^3 ≤
    (1-1/b^3) * (optimum s (1/retreat b)-R/(retreat b)^3) := by
  have hp : 1 ≤ retreat b := (show 1 ≤ b/2 by linarith).trans (retreat_bounds hb).1
  have hu := zero_lt_one.trans_le hp
  have hg : 0 < b := by linarith
  have hx := (div_le_one hu).mpr hp
  have h₁ := (abs_le.mp (retreat_optimum s hb)).2
  have h₂ : R/(retreat b)^3 ≤ 8*R/b^3 := by
    apply le_trans (div_le_div_of_nonneg_left hR.le (pow_pos (by positivity) 3)
      (pow_le_pow_left₀ (by positivity) (retreat_bounds hb).1 3))
    exact le_of_eq (by ring)
  have h₃ := div_le_div_of_nonneg_right (opt_bound s (by positivity) hx)
    (pow_pos hg 3).le
  have h₄ : 0 ≤ (1/b^3)*(R/(retreat b)^3) := by positivity
  unfold retreatCost
  rw [add_div,add_div]
  simp only [div_eq_mul_inv] at h₁ h₂ h₃ h₄ ⊢
  linarith

end Dilation
