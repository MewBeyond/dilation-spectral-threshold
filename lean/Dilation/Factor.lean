import Dilation.Base

/-!
Recover exponent tuples by unique factorization, including the empty prime set and the
index one.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

def Primes (P : Finset ℕ) : Prop := ∀ p ∈ P, Nat.Prime p

abbrev Box (P : Finset ℕ) (d : ℕ) := P → Fin (d+1)

def value {P : Finset ℕ} {d : ℕ} (a : Box P d) := ∏ p : P, (p.val : ℕ) ^ (a p).val

variable {P : Finset ℕ} {d m n : ℕ}

lemma Primes.pos (h : Primes P) (p : P) : 0 < p.val := (h _ p.property).pos

lemma Primes.value_pos (h : Primes P) (a : Box P d) : 0 < value a :=
  prod_pos fun p _ => pow_pos (h.pos p) _

lemma Primes.value_factor (h : Primes P) (a : Box P d) (p : P) :
    (value a).factorization p.val = (a p).val := by
  unfold value
  rw [Nat.factorization_prod_apply (fun i _ => (pow_pos (h.pos i) _).ne'),sum_eq_single p]
  · rw [Nat.factorization_pow,Finsupp.smul_apply,(h _ p.property).factorization_self]
    simp
  · intro q _ hq
    rw [Nat.factorization_pow,Finsupp.smul_apply,(h _ q.property).factorization,
      Finsupp.single_eq_of_ne (show p.val ≠ q.val from fun hh => hq (Subtype.ext hh.symm))]
    simp
  · simp

lemma Primes.value_inj (h : Primes P) (d : ℕ) : Function.Injective (value (P:=P) (d:=d)) := by
  intro a b hab
  funext p
  exact Fin.ext ((h.value_factor a p).symm.trans (hab ▸ h.value_factor b p))

lemma Primes.support (h : Primes P) (a : Box P d) : (value a).primeFactors ⊆ P := by
  intro q hq
  by_contra hn
  have H : (value a).factorization q = 0 := by
    unfold value
    rw [Nat.factorization_prod_apply (fun i _ => (pow_pos (h.pos i) _).ne')]
    apply sum_eq_zero
    intro p _
    have hh : q ≠ p.val := by rintro rfl; exact hn p.property
    simp [Nat.factorization_pow,(h _ p.property).factorization,Finsupp.single_eq_of_ne hh]
  rw [← Nat.support_factorization,Finsupp.mem_support_iff] at hq
  exact hq H

lemma value_order {a b : Box P d} (h : ∀ p, (a p).val ≤ (b p).val) :
    value a ∣ value b :=
  prod_dvd_prod_of_dvd _ _ fun i _ => pow_dvd_pow _ (h i)

def digits (P : Finset ℕ) (d n : ℕ) : Box P d := fun p =>
  ⟨min (n.factorization p.val) d, by omega⟩

lemma digits_val (P : Finset ℕ) (hn : 0 < n) (hd : n ≤ d) (p : P) :
    (digits P d n p).val = n.factorization p.val :=
  min_eq_left ((Nat.factorization_lt _ hn.ne').le.trans hd)

lemma value_digits (hn : 0 < n) (hd : n ≤ d) (h : n.primeFactors ⊆ P) :
    value (digits P d n) = n := by
  simp only [value,digits_val P hn hd]
  rw [prod_coe_sort P (fun p => p ^ n.factorization p)]
  rw [← n.factorization.prod_of_support_subset (by rwa [Nat.support_factorization])
    (fun p v => p^v) (by simp)]
  exact Nat.factorization_prod_pow_eq_self hn.ne'

lemma Primes.log_value (h : Primes P) (a : Box P d) :
    log (value a) = ∑ p : P, log p.val * (a p).val := by
  rw [value,Nat.cast_prod,log_prod]
  · exact sum_congr rfl fun i _ => by rw [Nat.cast_pow,log_pow,mul_comm]
  · exact fun p _ => Nat.cast_ne_zero.mpr (pow_pos (h.pos p) _).ne'

lemma Primes.log_factor (h : Primes P) (hn : 0 < n) (hs : n.primeFactors ⊆ P) :
    log n = ∑ p : P, log p.val * n.factorization p.val := by
  simpa only [value_digits hn le_rfl hs,digits_val P hn le_rfl] using
    h.log_value (digits P n n)

end Dilation
