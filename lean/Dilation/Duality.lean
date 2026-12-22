import Dilation.Envelope

/-!
Mix two maximizing tuples to hit the budget exactly, then pass to the pair projection.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

variable {s lo hi mid M A L r : ℝ} {d : ℕ} {P : Finset ℕ}

/-- Bracket a minimizer by two nearby optimizers. Mixing squared coordinates
keeps the cost exact, with no simplicity or differentiability assumption. -/
theorem budget_duality (h0 : 0 < lo) (ha : lo < mid) (hb : mid < hi)
    (h₁ : dual s P d M mid < dual s P d M lo)
    (h₂ : dual s P d M mid < dual s P d M hi)
    (h₃ : ∀ t ∈ Set.Icc lo hi, A ≤ dual s P d M t) :
    ∃ v : P → Vec d, (∀ p, Ray (v p)) ∧ logMean v = M ∧ A-1 ≤ profit s v := by
  obtain ⟨t,⟨ht,ht'⟩,hmin⟩ := dual_min h0 ha hb h₁ h₂
  let B := ∑ p : P, log p.val * d
  have hn : 0 ≤ B := sum_nonneg fun _ _ => mul_nonneg (log_natCast_nonneg _) (by positivity)
  let W := B + |M| + 1
  have hW : 0 < W := by unfold W; positivity
  let u := min (min (t-lo) (hi-t)) (1/W)
  have hu : 0 < u := lt_min (lt_min (sub_pos.mpr ht) (sub_pos.mpr ht')) (by positivity)
  have hw : u * W ≤ 1 := (le_div_iff₀ hW).mp (min_le_right _ _)
  have hu₁ : u ≤ t-lo := le_trans (min_le_left _ _) (min_le_left _ _)
  have hu₂ : u ≤ hi-t := le_trans (min_le_left _ _) (min_le_right _ _)
  have hl : t-u ∈ Set.Icc lo hi := ⟨by linarith, by linarith⟩
  have hr : t+u ∈ Set.Icc lo hi := ⟨by linarith, by linarith⟩
  obtain ⟨v,hv,ev⟩ := dual_eq s M P d (h0.le.trans hl.1)
  obtain ⟨w,hw',ew⟩ := dual_eq s M P d (h0.le.trans hr.1)
  have hL := (score_le s M (h0.le.trans ht.le) hv).trans ((hmin hl).trans_eq ev)
  have hR := (score_le s M (h0.le.trans ht.le) hw').trans ((hmin hr).trans_eq ew)
  have hA := (h₃ _ hl).trans_eq ev
  have hB := (h₃ _ hr).trans_eq ew
  unfold score at hL hR hA hB
  refine balance s M t _ hv hw' ?_ ?_ ?_ ?_
  · apply le_of_mul_le_mul_left _ hu
    linarith
  · apply le_of_mul_le_mul_left _ hu
    linarith
  · have h : logMean v - M ≤ W := by
      unfold W
      have : logMean v ≤ B := logMean_le hv
      linarith [neg_le_abs M]
    unfold score
    nlinarith only [mul_le_mul_of_nonneg_left h hu.le,hw,hA]
  · have h : M - logMean w ≤ W := by
      unfold W
      linarith [le_abs_self M, logMean_nn w]
    unfold score
    nlinarith only [mul_le_mul_of_nonneg_left h hu.le,hw,hB]

theorem dual_block (h : Primes P) (hs : 0 < s) (hr : 0 < r)
    (hd : 4*r ≤ L) (hc : shiftBudget s P d ≤ r) (hσ : 4 * varBudget P d ≤ r^2)
    (h0 : 0 < lo) (ha : lo < mid) (hb : mid < hi)
    (h₁ : dual s P d (L-2*r) mid < dual s P d (L-2*r) lo)
    (h₂ : dual s P d (L-2*r) mid < dual s P d (L-2*r) hi)
    (h₃ : ∀ t ∈ Set.Icc lo hi, A ≤ dual s P d (L-2*r) t) :
    ∃ V : Block, V.capped L ∧ V.based P ∧
      exp (A-1-lossBudget s P-log 2) ≤ V.energy s := by
  obtain ⟨v,hv,hm,hp⟩ := budget_duality h0 ha hb h₁ h₂ h₃
  exact ⟨makeBlock h L hv, makeBlock_capped h hv, makeBlock_based h hv,
    le_trans (exp_le_exp.mpr (by linarith)) (block_profit h hs hv hr hd hm hc hσ)⟩

end Dilation
