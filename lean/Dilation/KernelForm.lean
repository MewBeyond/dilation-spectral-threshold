import Dilation.Factor
import Dilation.Damped

/-!
Logarithmic prime distances reproduce the natural GCD kernel exactly, with an
independent real-power formula.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

/-- Positive power weight on the positive half-line. -/
def decay (s t : ℝ) := exp (-s * log t)

lemma decay_pos (s t : ℝ) : 0 < decay s t := exp_pos _

lemma decay_lt_one {s t : ℝ} (hs : 0 < s) (ht : 1 < t) : decay s t < 1 :=
  Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hs) (log_pos ht))

lemma decay_eq {t : ℝ} (ht : 0 < t) (s : ℝ) : decay s t = t ^ (-s) := by
  rw [decay,rpow_def_of_pos ht,mul_comm]

lemma decay_mul {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (s : ℝ) :
    decay s (x*y) = decay s x * decay s y := by
  simp only [decay,log_mul hx.ne' hy.ne',mul_add,exp_add]

lemma decay_anti {x y s : ℝ} (hs : 0 ≤ s) (hx : 0 < x) (hle : x ≤ y) :
    decay s y ≤ decay s x := by
  unfold decay
  exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left (log_le_log hx hle) (neg_nonpos.mpr hs))

/-- Only applied to positive indices. -/
def G (s : ℝ) (m n : ℕ) :=
  exp (-s * (log m + log n - 2 * log (m.gcd n)))

variable {s : ℝ} {P : Finset ℕ} {m n d : ℕ}

lemma G_eq (s : ℝ) (hm : 0 < m) (hn : 0 < n) :
    G s m n = (m.gcd n : ℝ) ^ (2*s) / ((m:ℝ) * n)^s := by
  have g : 0 < (m.gcd n : ℝ) := by exact_mod_cast Nat.gcd_pos_of_pos_left n hm
  rw [G,rpow_def_of_pos g, rpow_def_of_pos (by positivity),← exp_sub,
    log_mul (by positivity) (by positivity)]
  congr 1
  ring

lemma G_symm (s : ℝ) (m n : ℕ) : G s m n = G s n m := by
  rw [G,G,add_comm,Nat.gcd_comm]

@[simp] lemma G_diag (s : ℝ) (n : ℕ) : G s n n = 1 := by
  simp [G,two_mul]

lemma G_pos (s : ℝ) (m n : ℕ) : 0 < G s m n := exp_pos _

lemma exp_dist (s p : ℝ) (a b : ℕ) :
    exp (-s * (log p * a + log p * b - 2 * (log p * ((min a b : ℕ):ℝ)))) =
    decay s p ^ (a-b+(b-a)) := by
  rw [decay,← exp_nat_mul]
  congr 1
  rcases le_total a b with h|h
  · rw [min_eq_left h,Nat.sub_eq_zero_of_le h,zero_add,Nat.cast_sub h]
    ring
  · rw [min_eq_right h,Nat.sub_eq_zero_of_le h,add_zero,Nat.cast_sub h]
    ring

lemma Primes.kernel (h : Primes P) (s : ℝ) (a b : Box P d) :
    G s (value a) (value b) =
      tensor (fun i : P => chain d (decay s i.val)) a b := by
  have g := h.log_factor (Nat.gcd_pos_of_pos_left (value b) (h.value_pos a))
    ((Nat.primeFactors_mono (Nat.gcd_dvd_left _ _) (h.value_pos a).ne').trans (h.support a))
  rw [G,h.log_value,h.log_value,g]
  simp only [Nat.factorization_gcd (h.value_pos a).ne' (h.value_pos b).ne',
    Finsupp.inf_apply,h.value_factor,mul_sum,← sum_add_distrib,
    ← sum_sub_distrib,Real.exp_sum,exp_dist,tensor,chain]

lemma Primes.damping (h : Primes P) (hs : 0 < s) (w : ℕ → ℝ) (hw : ∀ p ∈ P, 0 ≤ w p)
    (x : Box P d → ℝ) :
    form (fun i j => G s (value i) (value j)) x ≤
      exp (∑ p ∈ P, primeBound (decay s p) (w p)) *
        mass (fun a => exp ((∑ i : P, w i.val * (a i).val)/2) * x a) := by
  have h' := tensor_chain d (fun i : P => decay s i.val) (fun i => w i.val)
    (fun i => decay_pos _ _) (fun i => decay_lt_one hs (by exact_mod_cast (h _ i.property).one_lt))
    (fun i => hw _ i.property) x
  simp_rw [h.kernel]
  rwa [← sum_coe_sort P (fun p => primeBound (decay s p) (w p))]

end Dilation
