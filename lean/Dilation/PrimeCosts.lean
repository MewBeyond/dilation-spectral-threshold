import Dilation.SumPowers
import Dilation.PrimeWindow
import Dilation.Block

/-!
Uniform summability of the quadratic costs and power estimates for the two tails of the
local variational expression.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

def squareCost (s : ℝ) := decay (2*s-1) (1/2)/(2*s-1)
def rowCost (s : ℝ) := 2/(1-decay s 2)

variable {s t x : ℝ} {P : Finset ℕ} {p : ℕ}

lemma squareCost_pos (hs : RangeOK s) : 0 < squareCost s :=
  div_pos (decay_pos _ _) (sub_pos.mpr hs.twice)

lemma rowCost_pos (hs : 0 < s) : 0 < rowCost s := div_pos (by norm_num)
  (sub_pos.mpr (decay_lt_one hs (by norm_num)))

lemma prime_one (hp : Nat.Prime p) : (1:ℝ) < p := by exact_mod_cast hp.one_lt

lemma prime_denom (hs : 0 < s) (hp : Nat.Prime p) :
    2/(1-decay s p) ≤ rowCost s := by
  have h₂ : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  exact div_le_div_of_nonneg_left (by norm_num)
    (sub_pos.mpr (decay_lt_one hs (by norm_num : (1:ℝ)<2)))
      (sub_le_sub_left (decay_anti hs.le (by norm_num) h₂) 1)

lemma decay_sq (s x : ℝ) : decay s x ^ 2 = decay (2*s) x := by
  rw [sq,decay,decay,← exp_add]
  ring_nf

lemma Primes.squares (h : Primes P) (hs : RangeOK s) :
    ∑ p ∈ P, decay s p ^ 2 ≤ squareCost s := by
  simp_rw [decay_sq]
  exact tail_decay hs.twice le_rfl fun p hp => prime_one (h _ hp)

lemma Primes.loss (h : Primes P) (hs : RangeOK s) : lossBudget s P ≤ 4*squareCost s :=
  mul_le_mul_of_nonneg_left (h.squares hs) (by norm_num)

lemma Primes.row_cost (h : Primes P) (hs : RangeOK s) (w : ℕ → ℝ) :
    ∑ p ∈ P, primeBound (decay s p) (w p*log p) ≤
    (∑ p ∈ P, core s (w p) p) + rowCost s * squareCost s := by
  unfold primeBound
  rw [sum_add_distrib]
  apply add_le_add_left
  apply le_trans _ (mul_le_mul_of_nonneg_left (h.squares hs) (rowCost_pos hs.pos).le)
  rw [mul_sum]
  refine sum_le_sum fun p hp => ?_
  rw [mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right (prime_denom hs.pos (h _ hp)) (sq_nonneg _)

lemma Primes.core_head (h : Primes P) (hs : RangeOK s) (ht : 0 ≤ t) (hx : 1 ≤ x)
    (hp : ∀ p ∈ P, (p:ℝ) ≤ x) :
    ∑ p ∈ P, core s t p ≤ 2 * (exp ((1-s)*log x)/(1-s)) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (head_decay hs.pos hs.upper hx
    (S := P) fun p h' => ⟨(h _ h').one_lt,hp p h'⟩) zero_le_two)
  rw [mul_sum]
  exact sum_le_sum fun p h' => core_le _ ht (prime_one (h p h')).le

lemma Primes.core_far (h : Primes P) (hs : RangeOK s) (ht : 0 < t) (hx : 1 < x)
    (hp : ∀ p ∈ P, x < (p:ℝ)) :
    ∑ p ∈ P, core s t p ≤ squareCost s * decay (2*s-1) x / (t*log x) := by
  have hw : decay (2*s-1) (x/2)/(2*s-1) = squareCost s * decay (2*s-1) x := by
    rw [show x/2 = 1/2*x by ring,decay_mul (by norm_num) (zero_lt_one.trans hx)]
    unfold squareCost
    ring
  rw [← hw]
  apply le_trans _ (div_le_div_of_nonneg_right (tail_decay hs.twice hx.le hp)
    (mul_pos ht (log_pos hx)).le)
  rw [Finset.sum_div]
  exact sum_le_sum fun p h' => (core_tail _ ht (prime_one (h p h'))).trans
    (div_le_div_of_nonneg_left (decay_pos _ _).le (mul_pos ht (log_pos hx))
      (mul_le_mul_of_nonneg_left (log_le_log (zero_lt_one.trans hx) (hp p h').le) ht.le))

end Dilation
