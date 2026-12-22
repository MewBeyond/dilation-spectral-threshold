import Dilation.KernelForm
import Dilation.Embed

/-!
Embed a finite collection of integers into a common exponent box and compress the tensor
bound to that collection.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

lemma bound_embed (e : ι → κ) (he : Function.Injective e)
    (A : κ → κ → ℝ) (g : κ → ℝ) (l B : ℝ)
    (h : ∀ x : κ → ℝ, form A x ≤ exp l * mass (fun i => exp (g i / 2) * x i))
    (hg : ∀ i, g (e i) ≤ B) :
    bound (fun i j => A (e i) (e j)) (exp (l+B)) := by
  intro x
  rw [← pad_form he x A,exp_add,mul_assoc]
  have t := h (pad e x)
  rw [pad_tilt he x (fun a => exp (g a / 2))] at t
  refine t.trans (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le)
  unfold mass
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [mul_pow,← exp_nat_mul]
  push_cast
  rw [mul_div_cancel₀ _ (show (2 : ℝ) ≠ 0 by norm_num)]
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (hg i)) (sq_nonneg _)

variable {s : ℝ} {P : Finset ℕ}

/-- The damping budget is allowed to be different at every prime. -/
theorem Primes.compress (h : Primes P) (hs : 0 < s)
    (a : ι → ℕ) (ha : Function.Injective a) (hp : ∀ i, 0 < a i)
    (hc : ∀ i, (a i).primeFactors ⊆ P)
    (w : ℕ → ℝ) (hw : ∀ p ∈ P, 0 ≤ w p) {B : ℝ}
    (hg : ∀ i, ∑ p ∈ P, w p * (a i).factorization p ≤ B) :
    bound (fun i j => G s (a i) (a j))
      (exp ((∑ p ∈ P, primeBound (decay s p) (w p))+B)) := by
  let d := univ.sup a
  have hd (i : ι) : a i ≤ d := le_sup (f:=a) (mem_univ _)
  let e := fun i => digits P d (a i)
  have hv (i : ι) : value (e i) = a i := value_digits (hp i) (hd i) (hc i)
  have he : Function.Injective e :=
    fun i j hij => ha ((hv i).symm.trans ((congrArg value hij).trans (hv j)))
  have h' := bound_embed e he (fun u v => G s (value u) (value v))
    (fun u => ∑ i : P, w i.val * (u i).val) _ B (h.damping hs w hw) (by
      intro i
      simp only [e,digits_val P (hp i) (hd i)]
      rw [sum_coe_sort P (fun p => w p * (a i).factorization p)]
      exact hg _)
  simpa only [hv] using h'

omit [Fintype κ] in
lemma Primes.uniform (h : Primes P) (hs : 0 < s)
    (a : ι → ℕ) (ha : Function.Injective a) (hp : ∀ i, 0 < a i)
    (hc : ∀ i, (a i).primeFactors ⊆ P)
    {t L : ℝ} (ht : 0 ≤ t) (hl : ∀ i, log (a i) ≤ L) :
    bound (fun i j => G s (a i) (a j))
      (exp ((∑ p ∈ P, primeBound (decay s p) (t*log p))+t*L)) := by
  apply h.compress hs a ha hp hc (fun p => t*log p)
    (fun p _ => mul_nonneg ht (log_natCast_nonneg _))
  intro i
  have eq := h.log_factor (hp i) (hc i)
  rw [sum_coe_sort P (fun p => log p * (a i).factorization p)] at eq
  simp only [mul_assoc,← mul_sum,← eq]
  exact mul_le_mul_of_nonneg_left (hl i) ht

end Dilation
