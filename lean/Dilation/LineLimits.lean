import Dilation.UnitInterval
import Dilation.Dyadic

/-!
Transport both modes of convergence and the fixed cosine series to the real line.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

def L2Limit (u : ℕ → ℝ → ℝ) (z : ℝ → ℝ) : Prop :=
  (∀ N, MemLp (u N) 2 unitMeasure) ∧ MemLp z 2 unitMeasure ∧
    Tendsto (fun N => ∫ x, (u N x - z x)^2 ∂unitMeasure) atTop (𝓝 0)

def PointLimit (u : ℕ → ℝ → ℝ) (z : ℝ → ℝ) : Prop :=
  ∀ᵐ x ∂unitMeasure, Tendsto (fun N => u N x) atTop (𝓝 (z x))

def Both (f : ℝ → ℝ) (a : ℕ → ℝ) :=
  ∃ z, L2Limit (natural f a) z ∧ PointLimit (natural f a) z

def LargeNorm (f : ℝ → ℝ) (a : ℕ → ℝ) :=
  ∀ M : ℝ, ∃ N, M < ∫ x, (natural f a N x)^2 ∂unitMeasure

def LargePoint (f : ℝ → ℝ) (a : ℕ → ℝ) :=
  ∀ᵐ x ∂unitMeasure, ∀ M : ℝ, ∃ N, M < |natural f a N x|

def cosineSeries (s : ℝ) (N : ℕ) (x : ℝ) :=
  √2 * ∑ j ∈ Icc 1 N, (j:ℝ)^(-s) * cos (2*π*j*x)

def CosineLimit (s : ℝ) (f : ℝ → ℝ) := L2Limit (cosineSeries s) f

variable {u : ℕ → Torus → ℝ} {z f : Torus → ℝ} {a : ℕ → ℝ} {s : ℝ}

lemma mean_square_line {f g : Torus → ℝ} (hf : Square f) (hg : Square g) :
    ∫ x, (onLine f x - onLine g x)^2 ∂unitMeasure = ‖vec f - vec g‖^2 := by
  rw [← vec_sub hf hg, vec_norm (f := fun x => f x - g x) (hf.sub hg)]
  exact int_line (fun t => (f t - g t)^2)

lemma onLine_limit (hu : ∀ N, Square (u N)) (hz : Square z)
    (ht : Tendsto (fun N => vec (u N)) atTop (𝓝 (vec z))) :
    L2Limit (fun N => onLine (u N)) (onLine z) := by
  refine ⟨fun n => (hu n).comp_measurePreserving reduce_preserving,
    hz.comp_measurePreserving reduce_preserving,?_⟩
  simp_rw [mean_square_line (hu _) hz]
  simpa using (tendsto_iff_norm_sub_tendsto_zero.mp ht).pow 2

lemma Converges.line (h : Converges f a) (hf : Square f) : Both (onLine f) a := by
  obtain ⟨g,hg,h⟩ := h
  have he : natural (onLine f) a = fun N => onLine (series f a N) := funext (natural_eq f a)
  rw [Both,he]
  refine ⟨onLine g,onLine_limit (series_sq hf a) (Lp.memLp g) (by rw [vec_id];exact hg),?_⟩
  exact reduce_preserving.quasiMeasurePreserving.ae
    (p := fun x => Tendsto (fun N => series f a N x) atTop (𝓝 (g x))) h

lemma cosineSeries_eq (s : ℝ) :
    cosineSeries s = fun n => onLine (trig (cosineCoeff s) n) := by
  funext n x
  rw [onLine,trig,packet,cosineSeries,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [← mul_assoc]
  exact (cosine_formula s (mem_segment.mp hi).1 x).symm

lemma IsCosine.line (h : IsCosine s f) : CosineLimit s (onLine f) := by
  rw [CosineLimit,cosineSeries_eq]
  exact onLine_limit (trig_sq _) h.1 h.2

end Dilation
