import Dilation.Overlap
import Dilation.Synthesis

/-!
Pass from correlations of finite frequency sums to the GCD majorant in the limit.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

open scoped ComplexConjugate

def correlation (f : Torus → ℝ) (m n : ℕ) :=
  inner ℝ (vec (fun x => f (m • x))) (vec (fun x => f (n • x)))

variable {s B : ℝ} {m n : ℕ} {c : ℕ → ℂ} {f : Torus → ℝ}

lemma packet_dilate (c : ℕ → ℂ) (S : Finset ℕ) (m : ℕ) :
    vec (fun x => packet c S (m • x)) = ∑ i ∈ S, vec (tone (c i) (m*i)) := by
  simp_rw [packet,tone_dilate]
  exact vec_sum S (F := fun i => tone (c i) (m*i)) (fun _ _ => sq_cont (tone_cont ..))

lemma trig_corr (c : ℕ → ℂ) (N : ℕ) (hm : 0 < m) (n : ℕ) :
    correlation (trig c N) m n = ∑ j ∈ segment N, ∑ k ∈ segment N,
      if m*j = n*k then 2 * (c j * conj (c k)).re else 0 := by
  rw [correlation,trig,packet_dilate,packet_dilate,sum_inner]
  refine sum_congr rfl fun j hj => ?_
  simp_rw [inner_sum,tone_inner _ _ (Nat.mul_pos hm (mem_segment.mp hj).1)]

lemma Synth.corr (hf : Synth c f) (hm : 0 < m) (hn : 0 < n) :
    Tendsto (fun N => correlation (trig c N) m n) atTop (𝓝 (correlation f m n)) := by
  have h (k : ℕ) (hk : 0 < k) :
      Tendsto (fun N => vec (fun x => trig c N (k • x))) atTop (𝓝 (vec (fun x => f (k • x)))) := by
    simp_rw [vec_dilate (trig_sq ..) hk,vec_dilate hf.1 hk]
    exact (Lp.compMeasurePreservingₗᵢ ℝ _ (preserves hk)).continuous.continuousAt.tendsto.comp hf.2
  exact (h m hm).inner (𝕜 := ℝ) (h n hn)

lemma trig_bound (hc : Envelope s B c) (N : ℕ) (hm : 0 < m) (n : ℕ) :
    |correlation (trig c N) m n| ≤ 2 * B^2 * overlap s (segment N) m n := by
  rw [trig_corr c N hm,overlap,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
  split
  · rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),mul_assoc]
    refine mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans ?_) (by norm_num)
    rw [norm_mul,RCLike.norm_conj, sq,mul_mul_mul_comm B]
    exact mul_le_mul (hc i (mem_segment.mp hi).1) (hc j (mem_segment.mp hj).1)
      (norm_nonneg _) ((norm_nonneg _).trans (hc i (mem_segment.mp hi).1))
  · simp

lemma gram_bound (hs : RangeOK s) (hf : Admissible s f) :
    ∃ Z : ℝ, 0 < Z ∧ ∀ m n : ℕ, 0 < m → 0 < n → |correlation f m n| ≤ Z * G s m n := by
  obtain ⟨B,_,c,hc,h⟩ := hf.series hs
  have hz := zetaBound_pos hs
  refine ⟨2*B^2*zetaBound s + 1, by positivity, fun m n hm hn => ?_⟩
  refine le_of_tendsto (h.corr hm hn).abs (.of_forall fun N => ?_)
  refine (trig_bound hc N hm n).trans ((mul_le_mul_of_nonneg_left (overlap_upper hs N hm hn)
    (by positivity : 0 ≤ 2*B^2)).trans ?_)
  linarith [G_pos s m n]

end Dilation
