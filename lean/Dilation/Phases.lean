import Dilation.Wheel

/-!
Prime assignments extend multiplicatively to supported integers. One unequal valuation
forces orthogonality.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

open scoped ComplexConjugate

abbrev Assign (P : Finset ℕ) (D : ℕ) := P → ZMod D

variable {P : Finset ℕ} {D : ℕ} [NeZero D] {m n : ℕ}

def Supported (P : Finset ℕ) (n : ℕ) := 0 < n ∧ n.primeFactors ⊆ P

lemma Supported.mul (hm : Supported P m) (hn : Supported P n) : Supported P (m*n) := by
  refine ⟨Nat.mul_pos hm.1 hn.1,?_⟩
  rw [Nat.primeFactors_mul hm.1.ne' hn.1.ne']
  exact union_subset hm.2 hn.2

lemma Supported.divisor (hn : Supported P n) (h : m ∣ n) : Supported P m :=
  ⟨Nat.pos_of_dvd_of_pos h hn.1,fun _ hp => hn.2 (Nat.mem_primeFactors.mpr
    ⟨(Nat.mem_primeFactors.mp hp).1,dvd_trans (Nat.mem_primeFactors.mp hp).2.1 h,hn.1.ne'⟩)⟩

lemma Supported.out (hn : Supported P n) {p : ℕ} (hp : p ∉ P) : n.factorization p = 0 := by
  by_cases h : Nat.Prime p
  · exact Nat.factorization_eq_zero_of_not_dvd fun hd =>
      hp (hn.2 (Nat.mem_primeFactors.mpr ⟨h,hd,hn.1.ne'⟩))
  · exact Nat.factorization_eq_zero_of_not_prime _ h

/-- One independent root at each prime. -/
def phase (χ : Assign P D) (n : ℕ) : ℂ :=
  wheel (∑ p : P, (n.factorization p.val : ZMod D) * χ p)

@[simp] lemma phase_norm (χ : Assign P D) (n : ℕ) : ‖phase χ n‖ = 1 := wheel_norm _

@[simp] lemma phase_one (χ : Assign P D) : phase χ 1 = 1 := by simp [phase]

lemma phase_mul (χ : Assign P D) (hm : 0 < m) (hn : 0 < n) :
    phase χ (m*n) = phase χ m * phase χ n := by
  simp [phase,Nat.factorization_mul hm.ne' hn.ne',add_mul,sum_add_distrib,wheel_add]

lemma phase_add (n : ℕ) (χ ψ : Assign P D) :
    phase (χ+ψ) n = phase χ n * phase ψ n := by
  simp [phase,mul_add,sum_add_distrib,wheel_add]

lemma phase_at (p : P) (n : ℕ) :
    phase (fun q : P => if q = p then (1:ZMod D) else 0) n =
      wheel (n.factorization p.val : ZMod D) := by
  simp [phase,mul_ite]

lemma phase_distinct (hm : Supported P m) (hn : Supported P n) (hm' : m ≤ D) (hn' : n ≤ D)
    (h : m ≠ n) : ∃ χ : Assign P D, phase χ m ≠ phase χ n := by
  by_contra! hh
  apply h
  refine Nat.factorization_inj hm.1.ne' hn.1.ne' ?_
  ext p
  by_cases hp : p ∈ P
  · let a : P := ⟨p,hp⟩
    have he := hh (fun q : P => if q = a then (1:ZMod D) else 0)
    rw [phase_at,phase_at] at he
    have hv := congrArg ZMod.val (wheel_inj he)
    simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt
      ((Nat.factorization_lt a.val hm.1.ne').trans_le hm'),Nat.mod_eq_of_lt
      ((Nat.factorization_lt a.val hn.1.ne').trans_le hn')] using hv
  · rw [hm.out hp,hn.out hp]

lemma phase_orth (hm : Supported P m) (hn : Supported P n) (hm' : m ≤ D) (hn' : n ≤ D) :
    (𝔼 χ : Assign P D, phase χ m * conj (phase χ n)) = if m = n then 1 else 0 := by
  by_cases he : m = n
  · subst n
    simp [unit_conj (phase_norm _ m)]
  · obtain ⟨χ,hχ⟩ := phase_distinct hm hn hm' hn' he
    rw [if_neg he]
    exact orth_shift (fun x => phase x m) (fun x => phase x n)
      (phase_add m) (phase_add n) (fun x => phase_norm x n) hχ

end Dilation
