import Dilation.PhaseChoice

/-!
At the crossing the positive second correction supplies enough room even with no first
correction.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

variable {s η c R : ℝ}

lemma eventual_correction (hs : RangeOK s) (h : s₀ ≤ s) (R : ℝ) (hR : 0 < R) :
    ∃ c > 0, ∀ᶠ b : ℝ in atTop,
      C s + c/b^2 ≤ optimum s (1/b) - R/b^3 := by
  have he : ∃ c > 0, ∀ᶠ b : ℝ in atTop, c+R/b ≤ firstTerm s*b + secondTerm s := by
    rcases h.eq_or_lt with h | h
    · subst s
      refine ⟨secondTerm s₀/2,half_pos secondTerm_pos,?_⟩
      filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop (R/(secondTerm s₀/2))]
        with b hb ht
      rw [firstTerm_zero,zero_mul,zero_add]
      have hr : R/b ≤ secondTerm s₀/2 :=
        (div_le_iff₀ hb).mpr (by linarith [(div_le_iff₀ (half_pos secondTerm_pos)).mp ht])
      linarith
    · refine ⟨1,zero_lt_one,?_⟩
      filter_upwards [eventually_ge_atTop 1,(tendsto_id.const_mul_atTop (firstTerm_pos hs h)).eventually
        (eventually_ge_atTop (1+R-secondTerm s))] with b hb ht
      change 1+R-secondTerm s ≤ firstTerm s * b at ht
      linarith [div_le_self hR.le hb]
  obtain ⟨c,hc,he⟩ := he
  refine ⟨c,hc,?_⟩
  filter_upwards [he,eventually_gt_atTop 0] with b ht hb
  unfold optimum
  field_simp at ht ⊢
  linarith

lemma phase_price (hs : RangeOK s) (hc : 0 < c) (hη : 0 < η) (A : ℝ) :
    ∀ᶠ b : ℝ in atTop, ∀ E, exp (tau s b * (C s + c/b^2)) ≤ E →
      0 < E ∧ A ≤ E ∧ exp (C s * tau s b) ≤ η * E := by
  have h := tendsto_exp_atTop.comp ((tau_grows hs 2).const_mul_atTop hc)
  filter_upwards [eventually_gt_atTop 0,h.eventually (eventually_ge_atTop (1/η)),
    h.eventually (eventually_ge_atTop A)] with b hb ht hu E hE
  have h₁ : exp (C s * tau s b) * exp (c*(tau s b/b^2)) ≤ E := by
    rw [← exp_add,show C s * tau s b + c*(tau s b/b^2) = tau s b * (C s+c/b^2) by ring]
    exact hE
  have h₂ : 1 ≤ exp (C s * tau s b) := one_le_exp (mul_nonneg (C_pos hs).le (tau_pos s hb).le)
  refine ⟨lt_of_lt_of_le (exp_pos _) hE,
    le_trans hu ((le_mul_of_one_le_left (exp_pos _).le h₂).trans h₁),?_⟩
  change 1/η ≤ exp (c*(tau s b/b^2)) at ht
  have ht' := mul_le_mul_of_nonneg_left ((div_le_iff₀ hη).mp ht)
    (exp_pos (C s * tau s b)).le
  linarith [mul_le_mul_of_nonneg_left h₁ hη.le]

end Dilation
