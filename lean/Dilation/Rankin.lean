import Dilation.PrimeCosts

/-!
A positive power weight bounds the number of integers supported on a finite prime set.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

variable {s : ℝ} {P : Finset ℕ}

lemma finite_geo {z : ℝ} (hz : 0 < z) (hu : z < 1) (n : ℕ) :
    ∑ j : Fin n, z ^ j.val ≤ exp (2/(1-z)*z) := by
  rw [Fin.sum_univ_eq_sum_range (fun j => z^j),geom_sum_eq hu.ne,
    ← neg_div_neg_eq,neg_sub,neg_sub]
  have hp := sub_pos.mpr hu
  refine le_trans ?_ (add_one_le_exp _)
  rw [div_mul_eq_mul_div,div_add_one hp.ne',div_le_div_iff_of_pos_right hp]
  linarith [pow_pos hz n]

lemma Primes.box_sum (h : Primes P) (hs : 0 < s) (d : ℕ) :
    ∑ a : Box P d, decay s (value a) ≤ exp (rowCost s * ∑ p ∈ P, decay s p) := by
  have he (a : Box P d) :
      decay s (value a) = ∏ p : P, decay s p.val ^ (a p).val := by
    rw [decay,h.log_value,mul_sum,exp_sum]
    exact prod_congr rfl fun i _ => by rw [decay,← exp_nat_mul];ring_nf
  simp_rw [he]
  rw [← Fintype.prod_sum (κ := fun _ : P => Fin (d+1))
        (fun p i => decay s p.val ^ i.val), ← sum_coe_sort P (fun p => decay s p),
      mul_sum,exp_sum]
  refine prod_le_prod (fun i _ => sum_nonneg fun _ _ => pow_nonneg (decay_pos _ _).le _)
    fun i _ => (finite_geo (decay_pos _ _)
      (decay_lt_one hs (prime_one (h _ i.property))) (d+1)).trans ?_
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (prime_denom hs (h _ i.property))
    (decay_pos _ _).le)

theorem Primes.rankin {ι : Type*} [Fintype ι] (h : Primes P) (hs : 0 < s) {L : ℝ}
    (f : ι → ℕ) (hi : Function.Injective f) (hp : ∀ i, 0 < f i)
    (hc : ∀ i, (f i).primeFactors ⊆ P) (hb : ∀ i, log (f i) ≤ L) :
    (Fintype.card ι : ℝ) ≤ exp (s * L + rowCost s * ∑ p ∈ P, decay s p) := by
  let d := univ.sup f
  let v := fun i => digits P d (f i)
  have hv (i : ι) : value (v i) = f i :=
    value_digits (hp i) (le_sup (f := f) (mem_univ i)) (hc i)
  have hj : Function.Injective v := fun i j hh =>
    hi ((hv i).symm.trans ((congrArg value hh).trans (hv j)))
  have ha : ∑ i, decay s (f i) ≤ exp (rowCost s * ∑ p ∈ P, decay s p) := by
    refine le_trans ?_ (h.box_sum hs d)
    have he : (∑ i, decay s (f i)) = ∑ a ∈ univ.image v, decay s (value a) := by
      rw [sum_image hj.injOn]
      simp only [hv]
    rw [he]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => (decay_pos _ _).le
  rw [exp_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ha (exp_pos _).le)
  rw [mul_sum,show (Fintype.card ι : ℝ) = ∑ _ : ι, (1:ℝ) by simp]
  refine sum_le_sum fun i _ => ?_
  rw [decay,← exp_add,one_le_exp_iff]
  nlinarith [hb i]

end Dilation
