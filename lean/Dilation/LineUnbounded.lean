import Dilation.LineLimits
import Dilation.Below
import Dilation.CosineEnd

/-!
Transfer both kinds of unboundedness to the interval and check independence of the
chosen cosine representative.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

variable {s : ℝ} {a : ℕ → ℝ} {f g : Torus → ℝ}

lemma line_norm (hf : Square f) (a : ℕ → ℝ) (N : ℕ) :
    ∫ x, (natural (onLine f) a N x)^2 ∂unitMeasure = ‖vec (series f a N)‖^2 := by
  rw [natural_eq,vec_norm (series_sq hf _ _)]
  exact int_line (fun x => series f a N x ^ 2)

lemma UnboundedL2.line (h : UnboundedL2 f a) (hf : Square f) :
    LargeNorm (onLine f) a := by
  intro M
  obtain ⟨N,hN⟩ := h (√M)
  exact ⟨N,by rw [line_norm hf]; exact lt_of_not_ge (fun he => hN.not_ge (le_sqrt_of_sq_le he))⟩

lemma UnboundedBoth.line (h : UnboundedBoth f a) (hf : Square f) :
    LargeNorm (onLine f) a ∧ LargePoint (onLine f) a := by
  have he : natural (onLine f) a = fun N => onLine (series f a N) := funext (natural_eq f a)
  refine ⟨h.1.line hf,?_⟩
  rw [LargePoint,he]
  exact reduce_preserving.quasiMeasurePreserving.ae
    (p := fun x => ∀ M, ∃ N, M < |series f a N x|) h.2

lemma cosine_lift (hf : Square f) (h : CosineLimit s (onLine f)) : IsCosine s f := by
  rw [CosineLimit,cosineSeries_eq] at h
  have hh := h.2.2
  simp_rw [mean_square_line (trig_sq _ _) hf] at hh
  refine ⟨hf,tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using hh.sqrt

lemma same_cosine (hf : IsCosine s f) (hg : IsCosine s g) (h : UnboundedBoth f a) :
    UnboundedBoth g a := by
  have hv : vec f = vec g := Synth.unique hf hg
  have he (N) : vec (series f a N) = vec (series g a N) := by
    rw [series,series,chunk_eq,chunk_eq,combo_vec hf.1 (fun i : Idx N => idx_pos i),
      combo_vec hg.1 (fun i : Idx N => idx_pos i)]
    simp_rw [vec_dilate hf.1 (idx_pos _),vec_dilate hg.1 (idx_pos _),hv]
  have hh : ∀ᵐ x ∂haar, ∀ N, series f a N x = series g a N x := by
    refine ae_all_iff.mpr fun N => ?_
    have ht := vec_ae (series_sq hf.1 a N)
    rw [he] at ht
    exact ht.symm.trans (vec_ae (series_sq hg.1 a N))
  constructor
  · intro M
    obtain ⟨N,hN⟩ := h.1 M
    exact ⟨N,by rw [← he];exact hN⟩
  · filter_upwards [h.2,hh] with x hx hy
    simpa only [hy] using hx

end Dilation
