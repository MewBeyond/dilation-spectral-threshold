import Dilation.Edge

/-!
Fresh primes lift an index set injectively and separate the GCD kernel into two factors.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

structure Fresh (V : Block) (P : Finset ℕ) : Prop where
  prime : Primes P
  outside : ∀ p : P, ∀ i, Nat.Coprime p.val (V.idx i)

def replica (V : Block) (P : Finset ℕ) (a : P × V.I) := a.1.val * V.idx a.2

lemma G_self (s : ℝ) (n : ℕ) : G s n n = 1 := by
  rw [G,Nat.gcd_self,← two_mul,sub_self,mul_zero,exp_zero]

variable {V : Block} {P : Finset ℕ} {s e b : ℝ}

lemma fresh_window (h : V.based (window e b)) (hp : Primes P)
    (hu : ∀ p ∈ P, xHi e b < (p:ℝ)) : Fresh V P := by
  refine ⟨hp,fun p i => ((hp _ p.property).coprime_iff_not_dvd).mpr fun hd => ?_⟩
  have hv := h i (Nat.mem_primeFactors.mpr ⟨hp _ p.property,hd,(V.pos i).ne'⟩)
  exact (hu _ p.property).not_ge (mem_window.mp hv).1.2

lemma Fresh.inj (h : Fresh V P) : Function.Injective (replica V P) := by
  rintro ⟨p,i⟩ ⟨q,j⟩ he
  change p.val * V.idx i = q.val * V.idx j at he
  have hp := h.prime _ p.property
  have hv : p.val ∣ q.val * V.idx j := he ▸ dvd_mul_right _ _
  have hd := (hp.dvd_mul.mp hv).resolve_right (hp.coprime_iff_not_dvd.mp (h.outside p j))
  have hq : p = q := Subtype.ext (((Nat.dvd_prime (h.prime _ q.property)).mp hd).resolve_left hp.ne_one)
  subst q
  exact Prod.ext rfl (V.inj (Nat.eq_of_mul_eq_mul_left hp.pos he))

lemma Fresh.kernel (h : Fresh V P) (s : ℝ) (a c : P × V.I) :
    G s (replica V P a) (replica V P c) =
    G s a.1.val c.1.val * G s (V.idx a.2) (V.idx c.2) := by
  obtain ⟨p,i⟩ := a
  obtain ⟨q,j⟩ := c
  have hp := h.prime _ p.property
  have hq := h.prime _ q.property
  have h₁ := V.pos i
  have h₂ := V.pos j
  have he : Nat.gcd (p.val * V.idx i) (q.val * V.idx j) =
      Nat.gcd p.val q.val * Nat.gcd (V.idx i) (V.idx j) := by
    rcases eq_or_ne p q with rfl|hn
    · rw [Nat.gcd_mul_left,Nat.gcd_self]
    have hc := (Nat.coprime_primes hp hq).mpr (fun h => hn (Subtype.ext h))
    rw [(hc.mul_right (h.outside p j)).gcd_mul_left_cancel, Nat.gcd_comm _ (q.val * _),
      (h.outside q i).gcd_mul_left_cancel,hc.gcd_eq_one,one_mul,Nat.gcd_comm]
  have hv := Nat.gcd_pos_of_pos_left q.val hp.pos
  have hw := Nat.gcd_pos_of_pos_left (V.idx j) h₁
  have hp' := hp.pos
  have hq' := hq.pos
  simp only [replica,G,he,Nat.cast_mul,log_mul
    (Nat.cast_ne_zero.mpr hp'.ne') (Nat.cast_ne_zero.mpr h₁.ne'),
    log_mul (Nat.cast_ne_zero.mpr hq'.ne') (Nat.cast_ne_zero.mpr h₂.ne'),
    log_mul (Nat.cast_ne_zero.mpr hv.ne') (Nat.cast_ne_zero.mpr hw.ne')]
  rw [← exp_add]
  ring_nf

end Dilation
