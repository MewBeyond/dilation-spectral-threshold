import Dilation.Correlation

/-!
The fixed cosine series has nonnegative Fourier weights. A single common frequency gives
the lower GCD correlation.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

open scoped ComplexConjugate

def cosineCoeff (s : ℝ) (j : ℕ) : ℂ := ↑(√2 / 2 * decay s j)

def IsCosine (s : ℝ) := Synth (cosineCoeff s)

variable {s : ℝ} {f : Torus → ℝ} {j m n : ℕ}

lemma cosine_envelope (s : ℝ) : Envelope s 1 (cosineCoeff s) := by
  intro j _
  have h := decay_pos s j
  rw [cosineCoeff,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  exact mul_le_mul_of_nonneg_right (by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]) h.le

lemma cosine_formula (s : ℝ) (hj : 0 < j) (x : ℝ) :
    tone (cosineCoeff s j) j (x : Torus) =
      √2 * (j : ℝ)^(-s) * cos (2*π*j*x) := by
  have he : eChar j (x : Torus) = Complex.exp (↑(2*π*j*x) * Complex.I) := by
    rw [eChar,fourier_coe_apply]
    push_cast
    ring_nf
  rw [tone,he,cosineCoeff,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.exp_ofReal_mul_I_re,
    rpow_def_of_pos (by positivity : (0:ℝ) < j),decay]
  ring_nf

lemma cosine_exists (hs : RangeOK s) : ∃ f, IsCosine s f :=
  (cosine_envelope s).synth hs

lemma IsCosine.admissible (hf : IsCosine s f) : Admissible s f :=
  Synth.admissible hf zero_le_one (cosine_envelope s)

lemma cosine_trig (s : ℝ) (N : ℕ) (hm : 0 < m) (n : ℕ) :
    correlation (trig (cosineCoeff s) N) m n = overlap s (segment N) m n := by
  rw [trig_corr _ _ hm,overlap]
  refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
  split
  · simp only [cosineCoeff, Complex.conj_ofReal,← Complex.ofReal_mul,Complex.ofReal_re]
    linear_combination (decay s i * decay s k / 2) * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  · rfl

lemma IsCosine.corr_lower (hf : IsCosine s f) (hm : 0 < m) (hn : 0 < n) :
    G s m n ≤ correlation f m n := by
  refine ge_of_tendsto (Synth.corr hf hm hn) ?_
  filter_upwards [eventually_ge_atTop (max m n)] with N hN
  rw [cosine_trig s _ hm n]
  exact overlap_lower s hm hn (mem_segment.mpr ⟨(lcm_index hm hn).1,
    (lcm_index hm hn).2.trans ((le_max_right ..).trans hN)⟩)
    (mem_segment.mpr ⟨(lcm_index hn hm).1,(lcm_index hn hm).2.trans ((le_max_left ..).trans hN)⟩)

end Dilation
