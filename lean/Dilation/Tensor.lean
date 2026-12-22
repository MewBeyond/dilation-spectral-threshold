import Dilation.Stair

/-!
Tensorize Gram representations and bounds over an arbitrary finite set of primes.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

variable {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]

lemma gram_sum (T : ι → κ → ℝ) (x : ι → ℝ) :
    form (gram T) x = ∑ k, (∑ i, x i * T i k)^2 := by
  simp only [form,gram,mul_sum,sq,sum_mul]
  conv_rhs =>
    rw [sum_comm]
    arg 2
    ext i
    rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    sum_congr rfl fun k _ => by ring

lemma gram_psd (T : ι → κ → ℝ) (x : ι → ℝ) : 0 ≤ form (gram T) x := by
  rw [gram_sum]; exact sum_nonneg fun _ _ => sq_nonneg _

omit [Fintype ι] in
lemma gram_symm (T : ι → κ → ℝ) (i j : ι) : gram T i j = gram T j i :=
  sum_congr rfl fun _ _ => mul_comm _ _

def tensor (A : ι → κ → μ → ℝ) (x : ι → κ) (y : ι → μ) := ∏ i, A i (x i) (y i)

omit [Fintype κ] in
lemma tensor_gram [DecidableEq ι] (T : ι → κ → μ → ℝ) :
    tensor (fun i => gram (T i)) = gram (tensor T) := by
  funext x y
  simp only [tensor,gram, Fintype.prod_sum, ← prod_mul_distrib]

lemma bound_transport {A : ι → ι → ℝ} {B : κ → κ → ℝ}
    (e : ι ≃ κ) (h : ∀ i j, A i j = B (e i) (e j)) {b : ℝ}
    (hb : bound B b) : bound A b := by
  intro x
  have hh := hb (fun i => x (e.symm i))
  unfold form mass at hh
  simp_rw [← e.sum_comp] at hh
  simpa [← h,form,mass] using hh

theorem bound_tensor (ι : Type*) [Fintype ι] [DecidableEq ι]
    (A : ι → κ → κ → ℝ) (b : ι → ℝ)
    (hb : ∀ i, bound (A i) (b i)) (hn : ∀ i, 0 ≤ b i)
    (ha : ∀ i j k, 0 ≤ A i j k)
    (ht : ∀ i, ∃ T : κ → κ → ℝ, A i = gram T) :
    bound (tensor A) (∏ i, b i) := by
  classical
  revert A b
  refine Fintype.induction_empty_option (P := fun α _ =>
    ∀ [DecidableEq α] (A : α → κ → κ → ℝ) (b : α → ℝ),
    (∀ i, bound (A i) (b i)) → (∀ i, 0 ≤ b i) → (∀ i j k, 0 ≤ A i j k) →
    (∀ i, ∃ T : κ → κ → ℝ, A i = gram T) → bound (tensor A) (∏ i, b i))
    ?_ ?_ ?_ ι
  · intro α β _ e ih _ A b hb hn ha ht
    letI := Fintype.ofEquiv β e.symm
    let u : (β → κ) ≃ (α → κ) := e.symm.arrowCongr (Equiv.refl _)
    rw [← e.prod_comp b]
    apply bound_transport u _ (ih (fun i => A (e i)) (fun i => b (e i))
      (fun i => hb _) (fun i => hn _) (fun i => ha _) (fun i => ht _))
    intro i j
    simpa [u,tensor] using (e.prod_comp (fun k => A k (i k) (j k))).symm
  · intro _ A b _ _ _ _ x
    simp [form,mass,tensor,sq]
  · intro α _ ih _ A b hb hn ha ht
    let B (i : α) := A (some i)
    let u : (Option α → κ) ≃ κ × (α → κ) := Equiv.piOptionEquivProd
    have hB : bound (tensor B) (∏ i, b (some i)) :=
      ih B (fun i => b (some i)) (fun i => hb _) (fun i => hn _)
        (fun i => ha _) (fun i => ht _)
    have hG : ∃ T : (α → κ) → (α → κ) → ℝ, tensor B = gram T := by
      choose T hT using (show ∀ i, ∃ T : κ → κ → ℝ, B i = gram T from fun i => ht _)
      exact ⟨tensor T, by simp_rw [show B = fun i => gram (T i) from funext hT, tensor_gram]⟩
    obtain ⟨T,hT⟩ := hG
    rw [Fintype.prod_option]
    refine bound_transport u ?_ (bound_kron (hb none) hB (hn _) (ha _)
      (by rw [hT]; exact gram_symm _) (by rw [hT]; exact gram_psd _))
    intro i j
    simp [tensor,kron,u,B,Fintype.prod_option]

end Dilation
