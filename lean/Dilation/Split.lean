import Dilation.Sparse

/-!
Split each index into its chosen-prime part and its coprime complement. Count deletions
by the size of the first part.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

variable {P : Finset ℕ} {n p N : ℕ}

def part (P : Finset ℕ) (n : ℕ) := value (digits P n n)
def rest (P : Finset ℕ) (n : ℕ) := n / part P n

lemma outside_factors (hp : p ∉ n.primeFactors) : n.factorization p = 0 := by
  rw [← Nat.support_factorization,Finsupp.mem_support_iff] at hp
  exact not_not.mp hp

lemma Primes.part_pos (h : Primes P) (n : ℕ) : 0 < part P n := h.value_pos _

lemma Primes.part_based (h : Primes P) (n : ℕ) : (part P n).primeFactors ⊆ P := h.support _

lemma Primes.part_dvd (h : Primes P) (hn : 0 < n) : part P n ∣ n := by
  rw [← Nat.factorization_le_iff_dvd (h.part_pos n).ne' hn.ne']
  intro p
  by_cases hp : p ∈ P
  · exact le_of_eq ((h.value_factor (digits P n n) ⟨p,hp⟩).trans
      (digits_val P hn le_rfl _))
  · rw [outside_factors (fun hv => hp (h.part_based n hv))]
    exact Nat.zero_le _

lemma Primes.split_eq (h : Primes P) (hn : 0 < n) : part P n * rest P n = n :=
  Nat.mul_div_cancel' (h.part_dvd hn)

lemma Primes.log_part (h : Primes P) (hn : 0 < n) :
    log (part P n) = ∑ p ∈ P, log p * n.factorization p := by
  rw [part,h.log_value]
  simp_rw [digits_val P hn le_rfl]
  exact sum_coe_sort P (fun p => log p * n.factorization p)

lemma Primes.split_log (h : Primes P) (hn : 0 < n) :
    log (part P n) + log (rest P n) = log n := by
  have hp := h.part_pos n
  have hr : 0 < rest P n := Nat.div_pos (Nat.le_of_dvd hn (h.part_dvd hn)) hp
  rw [← log_mul (Nat.cast_ne_zero.mpr hp.ne') (Nat.cast_ne_zero.mpr hr.ne'),
    ← Nat.cast_mul,h.split_eq hn]

def smoothSet (P : Finset ℕ) (N : ℕ) :=
  (segment N).filter (fun n => n.primeFactors ⊆ P)

def discard (P : Finset ℕ) (N : ℕ) (L : ℝ) :=
  univ.filter (fun i : Idx N => L < log (part P i.val))

lemma discard_le (h : Primes P) (N : ℕ) (L : ℝ) :
    ((discard P N L).card : ℝ) ≤ (smoothSet P N).card * exp (log N-L) := by
  let g := fun i : Idx N => (part P i.val,rest P i.val)
  have hi : Function.Injective g := by
    intro i j he
    apply Subtype.ext
    simpa [g,h.split_eq (idx_pos i),h.split_eq (idx_pos j)] using
      congrArg (fun z : ℕ × ℕ => z.1*z.2) he
  have hv : (discard P N L).card ≤
      ((smoothSet P N) ×ˢ segment ⌊exp (log N-L)⌋₊).card := by
    refine card_le_card_of_injOn g ?_ hi.injOn
    intro i hi
    have hi' := idx_pos i
    have hb : log i.val ≤ log N :=
      log_le_log (Nat.cast_pos.mpr hi') (by exact_mod_cast idx_le i)
    have hw := Nat.le_of_dvd hi' (h.part_dvd hi')
    have he := h.split_log hi'
    have hd : L < log (part P i.val) := (mem_filter.mp hi).2
    have hr : 0 < rest P i.val := Nat.div_pos hw (h.part_pos _)
    refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_segment.mpr
      ⟨h.part_pos _,hw.trans (idx_le i)⟩,h.part_based _⟩,mem_segment.mpr ⟨hr,?_⟩⟩
    rw [Nat.le_floor_iff (exp_pos _).le]
    exact (log_le_iff_le_exp (Nat.cast_pos.mpr hr)).mp (by linarith)
  rw [card_product,card_segment] at hv
  exact (Nat.cast_le.mpr hv).trans (by rw [Nat.cast_mul]; gcongr;exact Nat.floor_le (exp_pos _).le)

end Dilation
