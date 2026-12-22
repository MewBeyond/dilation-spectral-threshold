import Dilation.Budgets
import Dilation.PrimeEstimate

/-!
Quantify the cost of finite chains and unused slack on the lower side.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

def need (s e b l : ℝ) :=
  dual s (window e b) (height e b) (budget b) (priceRate s b l)

variable {s e b l : ℝ}

lemma cap_error (hs : RangeOK s) (he : Narrow e) :
    ∀ᶠ b in atTop, (∑ p ∈ window e b, decay s p) * (2 / (height e b + 1 : ℝ))
      ≤ tau s b/b^3 := by
  have h : (1-s)*(1+e)-e < 1-s := by nlinarith [hs.pos,he.pos]
  filter_upwards [eventually_gt_atTop 0, small_exp h (2/(1-s)) 0] with b hb hh
  have hu := height_low e b
  have hp := sub_pos.mpr hs.upper
  refine (mul_le_mul (window_decay hs he hb)
    (div_le_div_of_nonneg_left zero_le_two (exp_pos _) (hu.trans (le_add_of_nonneg_right
      zero_le_one))) (by positivity) (by positivity)).trans ?_
  rw [sub_mul _ e b,exp_sub] at hh
  exact le_trans (le_of_eq (by ring)) hh

lemma slack_small (s : ℝ) :
    ∀ᶠ b in atTop, ∀ l ∈ prices s, priceRate s b l * (2*slack b) ≤ tau s b/b^3 := by
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (2 * exp (ell s+1))]
    with b hb h l hl
  have hv : 2*exp l ≤ b := le_trans
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hl.2) zero_le_two) h
  have hτ := tau_pos s hb
  rw [slack,show priceRate s b l * (2*(exp b/b^4)) =
      priceRate s b l * exp b * (2/b^4) by ring,priceRate_scale]
  field_simp
  linarith

lemma need_ge (hs : RangeOK s) (he : Narrow e) :
    ∀ᶠ b in atTop, ∀ l ∈ prices s,
      tau s b*(proxy s e b l - 2/b^3) ≤ need s e b l ∧
      need s e b l ≤ tau s b * proxy s e b l := by
  filter_upwards [eventually_gt_atTop 0,cap_error hs he,slack_small s] with b hb h₁ h₂ l hl
  have ht := (priceRate_pos s l hb).le
  have hτ := tau_pos s hb
  let v (p : ℕ) := priceRate s b l * log p / decay s p
  let a (p : ℕ) := decay s p * cap (height e b) (v p)
  let S := ∑ p ∈ window e b, a p
  have hv (p : ℕ) : 0 ≤ v p := div_nonneg
    (mul_nonneg ht (log_natCast_nonneg _)) (decay_pos _ _).le
  have hu : S ≤ primeMain s e b l := sum_le_sum fun p _ =>
    mul_le_mul_of_nonneg_left (cap_le_F _ (hv p)) (decay_pos _ _).le
  have hd : primeMain s e b l ≤ S + tau s b/b^3 := by
    refine le_trans ?_ (add_le_add_left h₁ _)
    unfold S
    rw [sum_mul,← sum_add_distrib]
    refine sum_le_sum fun p _ => ?_
    unfold core a
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (cap_cut _ (hv p)) (decay_pos _ _).le
  have hsmall : 0 ≤ priceRate s b l*(2*slack b) := by unfold slack;positivity
  have eq : tau s b * proxy s e b l = priceRate s b l * exp b + primeMain s e b l := by
    rw [proxy,mul_add,mul_div_cancel₀ _ hτ.ne',priceRate_scale]
  change _ ≤ S + priceRate s b l * budget b ∧ S + priceRate s b l * budget b ≤ _
  rw [mul_sub,eq,budget,mul_sub (priceRate s b l),mul_div_assoc',mul_comm (tau s b) 2,mul_div_assoc]
  constructor <;> linarith [h₂ l hl]

end Dilation
