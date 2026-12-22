import Dilation.Pencil
import Dilation.Tensor

/-!
Diagonal conjugation splits over primes. The remaining scalar weight is the exponential
of the log-index budget.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def damp (A : ι → ι → ℝ) (w : ι → ℝ) (i j : ι) := A i j / (w i * w j)

lemma form_damp (A : ι → ι → ℝ) (w v : ι → ℝ) :
    form (damp A w) v = form A (fun i => v i / w i) := by
  unfold form damp
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

omit [Fintype ι] in
lemma damp_gram (T : ι → κ → ℝ) (w : ι → ℝ) :
    damp (gram T) w = gram (fun i j => T i j / w i) := by
  funext i j
  simp only [damp, gram,sum_div]
  apply sum_congr rfl
  intro k _
  ring

variable {d : ℕ} {z r : ℝ}

def primeBound (z r : ℝ) := z * F (r/z) + 2*z^2/(1-z)

lemma primeBound_nn (hz : 0 < z) (hz1 : z < 1) (hr : 0 ≤ r) :
    0 ≤ primeBound z r := by
  have := F_nn (div_nonneg hr hz.le)
  have := sub_pos.mpr hz1
  unfold primeBound
  positivity

lemma bound_damped (d : ℕ) (hz : 0 < z) (hz1 : z < 1) (hr : 0 ≤ r) :
    bound (damp (chain d z) (fun i => tilt r i.val)) (exp (primeBound z r)) := by
  intro v
  rw [form_damp]
  have h := chain_upper (d:=d) (fun i => v i / tilt r i.val) hz hz1 hr
  simpa only [tilt, mul_div_cancel₀ _ (exp_ne_zero _)] using h

lemma tensor_chain (d : ℕ) [DecidableEq ι]
    (z w : ι → ℝ) (hz : ∀ i, 0 < z i) (hz1 : ∀ i, z i < 1) (hw : ∀ i, 0 ≤ w i)
    (v : (ι → Fin (d+1)) → ℝ) :
    form (tensor (fun i => chain d (z i))) v ≤
      exp (∑ i, primeBound (z i) (w i)) *
        mass (fun a => exp ((∑ i, w i * (a i).val)/2) * v a) := by
  let A := fun i => chain d (z i)
  let W (i : ι) (j : Fin (d+1)) := tilt (w i) j.val
  let B := fun i => damp (A i) (W i)
  let V := fun a : ι → Fin (d+1) => ∏ i, W i (a i)
  have hm : ∀ a, V a = exp ((∑ i, w i * (a i).val)/2) := by
    intro a
    simp only [V,W,tilt,Real.exp_sum,sum_div]
  have e : tensor B = damp (tensor A) V := by
    funext i j
    simp only [B,damp,tensor,V,prod_div_distrib,prod_mul_distrib]
  have h := bound_tensor ι B (fun i => exp (primeBound (z i) (w i)))
    (fun i => bound_damped d (hz i) (hz1 i) (hw i)) (fun i => (exp_pos _).le)
    (fun i j k => div_nonneg (chain_nn (hz i).le _ _) (by unfold W tilt; positivity))
    (fun i => by
      unfold B A
      rw [chain_gram d (hz i).le (hz1 i), damp_gram]
      exact ⟨_, rfl⟩)
  rw [e] at h
  have a := h (fun i => V i * v i)
  rw [form_damp] at a
  simpa only [hm, mul_div_cancel_left₀ _ (exp_ne_zero _),Real.exp_sum] using a

end Dilation
