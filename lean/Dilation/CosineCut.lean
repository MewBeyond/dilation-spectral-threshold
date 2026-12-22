import Dilation.CopiedPoly

/-!
Truncate the cosine series on a sparse test and estimate the discarded norm before
copying.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace Block

variable (V : Block) {s : ℝ} {f : Torus → ℝ}

lemma crude (hf : Square f) :
    power (combo f V.idx V.coeff) ≤ Fintype.card V.I * power f := by
  have he (j : V.I) : ‖vec (fun x => f (V.idx j • x))‖ = ‖vec f‖ := by
    rw [vec_dilate hf (V.pos j), LinearIsometry.norm_map]
  rw [← vec_norm (combo_sq hf V.pos V.coeff),combo_vec hf V.pos,← vec_norm hf]
  have hh := norm_sum_le univ (fun j => V.coeff j • vec (fun x => f (V.idx j • x)))
  simp_rw [norm_smul,he,Real.norm_of_nonneg (V.nn _),← sum_mul] at hh
  refine (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right V.sum_coeff (sq_nonneg _)

def drift (f : Torus → ℝ) (s : ℝ) (D : ℕ) (x : Torus) :=
  combo f V.idx V.coeff x - V.poly s D x

lemma drift_sq (hf : Square f) (s : ℝ) (D : ℕ) : Square (V.drift f s D) :=
  (combo_sq hf V.pos V.coeff).sub (sq_cont (V.poly_cont s D))

lemma drift_power (hs : RangeOK s) (hf : IsCosine s f) {D : ℕ} (hD : 0 < D) :
    power (V.drift f s D) ≤ Fintype.card V.I * packetTail s 1 D := by
  have hh : V.drift f s D = combo (fun x => f x - trig (cosineCoeff s) D x) V.idx V.coeff := by
    funext x
    simp only [drift,poly,combo,mul_sub,sum_sub_distrib]
  rw [hh]
  exact (V.crude (f := fun x => f x - trig (cosineCoeff s) D x)
    (hf.1.sub (trig_sq ..))).trans (mul_le_mul_of_nonneg_left
      (Synth.error hf hs (cosine_envelope s) hD) (by positivity))

lemma poly_large (hf : IsCosine s f) (D : ℕ) (hV : 4 ≤ V.energy s)
    (hd : power (V.drift f s D) ≤ 1) : V.energy s / 4 ≤ power (V.poly s D) := by
  have hh := V.cosine_power hf
  have hg := combo_sq hf.1 V.pos V.coeff
  have hp := sq_cont (V.poly_cont s D)
  rw [← vec_norm hg] at hh
  rw [← vec_norm (V.drift_sq hf.1 _ _)] at hd
  unfold drift at hd
  rw [vec_sub hg hp] at hd
  rw [← vec_norm hp]
  have ha := norm_le_norm_sub_add (vec (combo f V.idx V.coeff)) (vec (V.poly s D))
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) ha 2,
    sq_nonneg (‖vec (V.poly s D)‖ - ‖vec (combo f V.idx V.coeff) - vec (V.poly s D)‖)]

end Block

end Dilation
