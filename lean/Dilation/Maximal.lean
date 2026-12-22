import Dilation.Binary

/-!
Apply the binary decomposition and the spectral bound to the pointwise maximal function
of a block.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

variable {t j N : ℕ} {f : Torus → ℝ} {Z s : ℝ}

lemma prefix_mono {g : Torus → ℝ} (hf : Square f) (hg : Square g)
    (h : ∀ x, |f x| ≤ g x) : ‖vec f‖ ≤ ‖vec g‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [vec_norm hf, vec_norm hg]
  exact integral_mono hf.integrable_sq hg.integrable_sq fun x => by
    rw [← sq_abs (f x)]
    exact pow_le_pow_left₀ (abs_nonneg _) (h x) _

lemma GramBound.maximal (h : GramBound f s Z) (hz : 0 ≤ Z) (hf : Square f)
    (he : 0 ≤ edge s N) (a : ℕ → ℝ) (j : ℕ) (ht : 0 < t) (hn : t+2^j ≤ N) :
    power (control f a j t) ≤
      (j+1:ℝ)^2 * (Z * edge s N * ∑ n ∈ Ico t (t+2^j), a n^2) := by
  induction j generalizing t with
  | zero =>
    simp only [pow_zero,Nat.cast_zero,zero_add,one_pow,one_mul] at hn ⊢
    have hh := h.chunks hz hf a (prefix_set ht hn)
    simpa [power,control_start,spanSum] using hh
  | succ j ih =>
    rw [pow_succ] at hn
    let d := t+2^j
    have hd : 0 < d := by unfold d;positivity
    have ht' : t ≤ d := Nat.le_add_right ..
    have hd' : d+2^j = t+2^(j+1) := by unfold d;rw [pow_succ];omega
    have hn' : d+2^j ≤ N := by unfold d;omega
    let M := Z * edge s N * ∑ n ∈ Ico t (t+2^(j+1)), a n^2
    have hm : 0 ≤ M := mul_nonneg (mul_nonneg hz he) (sum_nonneg fun _ _ => sq_nonneg _)
    let L := fun x => |spanSum f a t d x|
    let R := fun x => max (control f a j t x) (control f a j d x)
    have hL : Square L := (prefix_sq hf a ht d).abs
    have hR : Square R := (control_sq hf a j ht).sup (control_sq hf a j hd)
    have l : ‖vec L‖ ≤ √M := by
      apply Real.le_sqrt_of_sq_le
      rw [vec_abs (prefix_sq hf a ht d)]
      refine (h.chunks hz hf a (prefix_set ht (by omega : d ≤ N))).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hz he)
      exact sum_le_sum_of_subset_of_nonneg
        (Ico_subset_Ico le_rfl (by omega : d ≤ t+2^(j+1))) (fun _ _ _ => sq_nonneg _)
    have r : ‖vec R‖ ≤ (j+1:ℝ) * √M := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow,Real.sq_sqrt hm,vec_norm hR]
      refine (power_max (control_sq hf a j ht) (control_sq hf a j hd)).trans ?_
      refine (add_le_add (ih ht (by change d ≤ N; omega)) (ih hd hn')).trans_eq ?_
      rw [← mul_add,← mul_add,sum_Ico_consecutive _ ht' (Nat.le_add_right d _),hd']
    rw [← vec_norm (control_sq hf a _ ht)]
    change ‖vec (fun x => L x + R x)‖^2 ≤ _ * M
    rw [vec_add hL hR]
    refine (pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le ..).trans (add_le_add l r)) 2).trans_eq ?_
    push_cast
    nlinarith only [congrArg (fun x => (j+1+1:ℝ)^2 * x) (Real.sq_sqrt hm)]

end Dilation
