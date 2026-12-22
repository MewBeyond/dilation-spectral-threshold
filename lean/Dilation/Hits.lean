import Dilation.Dyadic
import Dilation.Selection

/-!
A quadratic decrease forces infinitely many positive hits almost everywhere. Summable
norm errors vanish along the same sequence.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

variable {R : ℕ → Residue} {P : ℕ → Torus → ℝ}

lemma residue_decay (h : ∀ j, (R (j+1)).size + (R j).size^2 / 2048 ≤ (R j).size) :
    Tendsto (fun j => vec (R j).r) atTop (𝓝 0) := by
  have hs : Summable (fun j => (R j).size^2) := by
    refine summable_of_sum_range_le (fun _ => sq_nonneg _) (c := 2048 * (R 0).size) ?_
    intro n
    calc
      _ ≤ ∑ j ∈ range n, 2048 * ((R j).size - (R (j+1)).size) :=
        sum_le_sum fun j _ => by linarith [h j]
      _ ≤ _ := by
        rw [← mul_sum,sum_range_sub' (fun i => (R i).size)]
        linarith [(R n).size_pos]
  have ht : Tendsto (fun j => (R j).size) atTop (𝓝 0) := by
    simpa only [Real.sqrt_sq (Residue.size_pos _).le,Real.sqrt_zero] using hs.tendsto_atTop_zero.sqrt
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun j => Real.le_sqrt_of_sq_le ?_)
    (show Tendsto (fun j => √(R j).size) atTop (𝓝 0) by simpa using ht.sqrt)
  have hc := (R j).cont
  rw [vec_norm (sq_cont hc)]
  exact integral_mono (sq_cont hc).integrable_sq (int_cont hc)
    (fun x => by nlinarith [(R j).pos x,(R j).small x])

lemma infinite_hits (hp : ∀ j, Continuous (P j))
    (hg : ∀ j, (R j).size^2 / 2048 ≤ (R j).gain (P j))
    (hr : ∀ j, R (j+1) = (R j).after (hp j)) :
    ∀ᵐ x ∂haar, ¬ Tendsto (fun j => P j x) atTop (𝓝 0) := by
  have h := residue_decay (R := R) (fun j => by
    rw [hr j,Residue.after_size]
    linarith [hg j])
  obtain ⟨ns,hm,ha⟩ := ae_subsequence (fun j => sq_cont (R j).cont) h
  filter_upwards [ha,Lp.coeFn_zero ℝ 2 haar] with x h₁ h₂
  rw [h₂,Pi.zero_apply] at h₁
  intro ht
  obtain ⟨n,hn⟩ := eventually_atTop.1 (ht.abs.eventually
    (gt_mem_nhds (by norm_num : |(0:ℝ)|<1/4)))
  have he : ∀ j ≥ n, (R j).r x = (R n).r x := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => rfl
    | succ i hi ih =>
      rw [hr i]
      simp [Residue.after,hit_zero (hn i hi).le,ih]
  have he' : (R n).r x = 0 := tendsto_nhds_unique
    (tendsto_nhds_of_eventually_eq (hm.tendsto_atTop.eventually
      ((eventually_ge_atTop n).mono he))) h₁
  exact ((R n).pos x).ne' he'

lemma ae_vanish {u : ℕ → Torus → ℝ} (hu : ∀ j, Square (u j))
    (h : Summable fun j => ‖vec (u j)‖) :
    ∀ᵐ x ∂haar, Tendsto (fun j => u j x) atTop (𝓝 0) := by
  have hh : Summable fun j => ‖vec (fun x => |u j x|)‖ := by
    refine h.of_nonneg_of_le (fun _ => norm_nonneg _) fun j => ?_
    exact le_of_sq_le_sq (by rw [vec_abs (hu j),vec_norm (hu j)]) (norm_nonneg _)
  filter_upwards [ae_sum_of_vec (fun j => (hu j).abs)
    (fun _ _ => abs_nonneg _) hh] with x hx
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hx.tendsto_atTop_zero

end Dilation
