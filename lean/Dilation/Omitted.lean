import Dilation.PrimeCosts

/-!
Compare the missing primes against integer sums and control the complete tilted upper
bound.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

variable {s e b t l : ℝ} {P : Finset ℕ}

lemma small_primes (hs : RangeOK s) (he : Narrow e) :
    ∀ᶠ b in atTop, ∀ P : Finset ℕ, Primes P → (∀ p ∈ P, (p:ℝ) ≤ xLo e b) →
      ∀ t ≥ 0, (∑ p ∈ P, core s t p) ≤ tau s b/b^3 := by
  have h : (1-s)*(1-e) < 1-s := by nlinarith [hs.upper,he.pos]
  filter_upwards [small_exp h (2/(1-s)) 0, he.xLo_top.eventually (eventually_ge_atTop 1)]
    with b h₁ h₂ P hp hx t ht
  refine (hp.core_head hs ht h₂ hx).trans ?_
  rw [xLo,log_exp,← mul_assoc]
  exact le_trans (le_of_eq (by ring)) h₁

lemma far_comparison (hs : RangeOK s) (he : Narrow e) (hb : 0 < b)
    (hl : l ∈ prices s) (ht : priceRate s b l/b^4 ≤ t) :
    squareCost s * decay (2*s-1) (xHi e b) / (t*log (xHi e b)) ≤
    (squareCost s / exp (ell s-1)) * b^4 * exp ((s-(2*s-1)*(1+e))*b) := by
  have hh := squareCost_pos hs
  have ht' := div_pos (priceRate_pos s l hb) (pow_pos hb 4)
  have hd := (priceRate_mono s hb).monotone hl.1
  have hx : b ≤ (1+e)*b := by nlinarith [he.pos]
  rw [xHi,decay,log_exp]
  refine (div_le_div_of_nonneg_left (by positivity)
    (mul_pos (div_pos (priceRate_pos s (ell s-1) hb) (pow_pos hb 4)) hb)
    (mul_le_mul ((div_le_div_of_nonneg_right hd (pow_pos hb 4).le).trans ht) hx hb.le
      (ht'.le.trans ht))).trans ?_
  rw [sub_mul s,mul_assoc (2*s-1),exp_sub (s*b),neg_mul,exp_neg,priceRate]
  exact le_of_eq (by field_simp)

lemma far_primes (hs : RangeOK s) (he : Narrow e) :
    ∀ᶠ b in atTop, ∀ P : Finset ℕ, Primes P → (∀ p ∈ P, xHi e b < (p:ℝ)) →
      ∀ l ∈ prices s, ∀ t ≥ priceRate s b l/b^4, (∑ p ∈ P, core s t p) ≤ tau s b/b^3 := by
  have h : s-(2*s-1)*(1+e) < 1-s := by
    nlinarith only [mul_pos (sub_pos.mpr hs.twice) he.pos]
  filter_upwards [small_exp h (squareCost s / exp (ell s-1)) 4, eventually_gt_atTop 0]
    with b h₁ hb P hp hx l hl t ht
  have ht' := div_pos (priceRate_pos s l hb) (pow_pos hb 4)
  have hh : 1 < xHi e b := one_lt_exp_iff.mpr (mul_pos (add_pos zero_lt_one he.pos) hb)
  exact (hp.core_far hs (ht'.trans_le ht) hh hx).trans
    ((far_comparison hs he hb hl ht).trans h₁)

lemma core_near (s : ℝ) (hb : 0 < b) (hp : Primes P) (e l : ℝ)
    (hx : ∀ p ∈ P, xLo e b < (p:ℝ) ∧ (p:ℝ) ≤ xHi e b) :
    ∑ p ∈ P, core s (priceRate s b l) p ≤ primeMain s e b l :=
  sum_le_sum_of_subset_of_nonneg
    (fun p h => mem_window.mpr ⟨hx p h,hp p h⟩)
    (fun p h _ => core_nn s (priceRate_pos _ _ hb).le (prime_one (window_ok _ _ p h)).le)

/-- The rough part can be charged at a much lower price. -/
def twoRates (s e b l t : ℝ) (p : ℕ) : ℝ :=
  if (p:ℝ) ≤ xHi e b then priceRate s b l else t

lemma upper_primes (hs : RangeOK s) (he : Narrow e) :
    ∀ᶠ b in atTop, ∀ P : Finset ℕ, Primes P → ∀ l ∈ prices s,
      ∀ t ≥ priceRate s b l/b^4,
      (∑ p ∈ P, primeBound (decay s p) (twoRates s e b l t p * log p)) ≤
        primeMain s e b l + 3 * (tau s b/b^3) := by
  filter_upwards [small_primes hs he, far_primes hs he, eventually_gt_atTop 0,
    (tau_grows hs 3).eventually (eventually_ge_atTop (rowCost s * squareCost s))]
    with b h₁ h₂ hb hc P hp l hl t ht
  refine (hp.row_cost hs _).trans ?_
  let R := P.filter fun p : ℕ => (p:ℝ) ≤ xHi e b
  have hr : Primes R := fun p hx => hp p (mem_filter.mp hx).1
  have hF := h₂ (P.filter fun p : ℕ => ¬(p:ℝ) ≤ xHi e b)
    (fun p hx => hp p (mem_filter.mp hx).1)
    (fun _ hx => lt_of_not_ge (mem_filter.mp hx).2) l hl t ht
  have hL := h₁ (R.filter fun p : ℕ => (p:ℝ) ≤ xLo e b)
    (fun p hx => hr p (mem_filter.mp hx).1)
    (fun _ hx => (mem_filter.mp hx).2) _ (priceRate_pos s l hb).le
  have hM := core_near s hb (P := R.filter fun p : ℕ => ¬(p:ℝ) ≤ xLo e b)
    (fun p hx => hr p (mem_filter.mp hx).1) e l (fun _ hx =>
      ⟨lt_of_not_ge (mem_filter.mp hx).2,(mem_filter.mp (mem_filter.mp hx).1).2⟩)
  have hR := add_le_add hL hM
  rw [sum_filter_add_sum_filter_not] at hR
  have hh : (∑ p ∈ P, core s (twoRates s e b l t p) p) =
      (∑ p ∈ R, core s (priceRate s b l) p) +
      ∑ p ∈ P.filter (fun p : ℕ => ¬(p:ℝ) ≤ xHi e b), core s t p := by
    rw [← sum_filter_add_sum_filter_not P (fun p : ℕ => (p:ℝ) ≤ xHi e b)]
    congr 1
    · exact sum_congr rfl fun _ h => by rw [twoRates,if_pos (mem_filter.mp h).2]
    · exact sum_congr rfl fun _ h => by rw [twoRates,if_neg (mem_filter.mp h).2]
  rw [hh]
  linarith

end Dilation
