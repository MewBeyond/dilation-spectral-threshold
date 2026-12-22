import Dilation.Split
import Dilation.Edge

/-!
After removing few indices, the budget of the small-prime part is reduced on every
remaining row.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

def initial (N : ℕ) (e b : ℝ) := (primes N).filter (fun p : ℕ => (p:ℝ) ≤ xHi e b)

lemma initial_prime (N : ℕ) (e b : ℝ) : Primes (initial N e b) :=
  fun p h => primes_ok N p (mem_filter.mp h).1

lemma initial_sub (N : ℕ) (e b : ℝ) : initial N e b ⊆ primesTo (xHi e b) :=
  fun _ hp => (mem_to (xHi_pos _ _).le).mpr ⟨(mem_filter.mp hp).2, initial_prime _ _ _ _ hp⟩

variable {s b e t l u : ℝ} {N : ℕ}

lemma discard_estimate (h : scarce e b) (hN : exp b ≤ log N) :
    ((discard (initial N e b) N (exp b)).card : ℝ) ≤ exp (3*e*log N + (log N-exp b)) := by
  let P := initial N e b
  let S := smoothSet P N
  have hs (i : S) : friable (xHi e b) (log N) i.val := by
    obtain ⟨hi,hp⟩ := mem_filter.mp i.property
    obtain ⟨h₀,h₁⟩ := mem_segment.mp hi
    exact ⟨h₀,hp.trans (initial_sub _ _ _),
      log_le_log (Nat.cast_pos.mpr h₀) (by exact_mod_cast h₁)⟩
  have he := h Subtype.val Subtype.val_injective _ hN hs
  rw [Fintype.card_coe] at he
  rw [exp_add]
  exact (discard_le (initial_prime N e b) N _).trans
    (mul_le_mul_of_nonneg_right he (exp_pos _).le)

lemma rates_cost (hb : 0 < b) (ht : 0 ≤ t) (s e l : ℝ) (i : Idx N)
    (hd : i ∉ discard (initial N e b) N (exp b)) :
    ∑ p ∈ primes N, twoRates s e b l t p * log p * i.val.factorization p ≤
      priceRate s b l * exp b + t*log N := by
  have he : log (part (initial N e b) i.val) ≤ exp b :=
    le_of_not_gt fun h => hd (mem_filter.mpr ⟨mem_univ _,h⟩)
  have hx : log i.val ≤ log N :=
    log_le_log (Nat.cast_pos.mpr (idx_pos i)) (by exact_mod_cast idx_le i)
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left he (priceRate_pos s l hb).le)
    (mul_le_mul_of_nonneg_left hx ht))
  rw [(initial_prime N e b).log_part (idx_pos i),initial,
    (primes_ok N).log_factor (idx_pos i) (factors_le (idx_le i)),
    sum_coe_sort (primes N) (fun p => log p * i.val.factorization p),sum_filter,
    mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro p _
  rw [twoRates]
  have hp := mul_nonneg ht (mul_nonneg (log_natCast_nonneg p)
    (Nat.cast_nonneg (α := ℝ) (i.val.factorization p)))
  split
  · rw [mul_assoc];exact le_add_of_nonneg_right hp
  · rw [mul_zero,zero_add,mul_assoc]

theorem count_cut (hs : RangeOK s) (hb : 0 < b) (ht : 0 ≤ t)
    (H : (∑ p ∈ primes N, primeBound (decay s p) (twoRates s e b l t p * log p)) +
      (priceRate s b l * exp b + t*log N) < u) :
    countAt s N u ≤ (discard (initial N e b) N (exp b)).card := by
  let D := discard (initial N e b) N (exp b)
  let I := {i : Idx N // i ∉ D}
  let j : I → Idx N := Subtype.val
  let f : I → ℕ := fun i => (j i).val
  have hj : Function.Injective j := Subtype.val_injective
  have hf : Function.Injective f := Subtype.val_injective.comp hj
  have hw : ∀ p ∈ primes N, 0 ≤ twoRates s e b l t p * log p := by
    intro p _
    refine mul_nonneg ?_ (log_natCast_nonneg _)
    unfold twoRates
    split
    · exact (priceRate_pos _ _ hb).le
    · exact ht
  have hbnd := (primes_ok N).compress hs.pos f hf (fun i => idx_pos (j i))
    (fun i => factors_le (idx_le (j i))) _ hw
    (fun i => rates_cost hb ht s e l (j i) i.property)
  apply minmax_upper
  intro x hx hd
  let y : I → ℝ := x ∘ j
  have he : x = pad j y := by
    funext i
    by_cases hi : i ∈ D
    · rw [pad_out j y i (by rintro ⟨z,rfl⟩;exact z.property hi),hd i hi]
    · exact (pad_apply hj y ⟨i,hi⟩).symm
  rw [he,pad_form hj,pad_mass hj]
  rw [he,pad_mass hj] at hx
  exact (hbnd y).trans_lt (mul_lt_mul_of_pos_right (exp_lt_exp.mpr H) hx)

end Dilation
