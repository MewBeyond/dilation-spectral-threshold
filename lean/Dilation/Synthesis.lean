import Dilation.Packets

/-!
Fourier uniqueness identifies the synthesized function and shows that every admissible
function has the required expansion.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

open scoped ComplexConjugate

variable {f g : Torus → ℝ} {s B : ℝ} {c : ℕ → ℂ}

lemma hat_ae {f g : Torus → ℂ} (h : f =ᵐ[haar] g) (j : ℤ) :
    fourierCoeff f j = fourierCoeff g j := by
  apply integral_congr_ae
  filter_upwards [h] with x hx
  change fourier (-j) x • f x = fourier (-j) x • g x
  rw [hx]

lemma hat_ext (hf : Square f) (hg : Square g) (h : ∀ j : ℕ, hat f j = hat g j) :
    vec f = vec g := by
  have H : ∀ j : ℤ, hat f j = hat g j := by
    intro j
    rcases le_total 0 j with hj|hj
    · simpa [Int.toNat_of_nonneg hj] using h j.toNat
    · simpa [Int.toNat_of_nonneg (neg_nonneg.mpr hj),hat_neg] using
        congrArg (⇑(starRingEnd ℂ)) (h (-j).toNat)
  let F := (hf.ofReal (K := ℂ)).toLp _
  let U := (hg.ofReal (K := ℂ)).toLp _
  have hF : ⇑F =ᵐ[haar] fun x => (f x : ℂ) := (hf.ofReal (K := ℂ)).coeFn_toLp
  have hU : ⇑U =ᵐ[haar] fun x => (g x : ℂ) := (hg.ofReal (K := ℂ)).coeFn_toLp
  have e : F = U := by
    apply fourierBasis.repr.injective
    ext1
    funext j
    rw [fourierBasis_repr,fourierBasis_repr,hat_ae hF,hat_ae hU]
    exact H j
  rw [e] at hF
  apply Lp.ext
  filter_upwards [hF,hU,vec_ae hf,vec_ae hg] with x hx hy hf' hg'
  rw [hf',hg']
  exact Complex.ofReal_injective (hx.symm.trans hy)

lemma trig_hat (c : ℕ → ℂ) (j N : ℕ) (hj : j ≤ N) :
    hat (trig c N) j = if j = 0 then 0 else c j := by
  rw [hat_int,trig]
  unfold packet
  simp only [Complex.ofReal_sum,sum_mul]
  rw [integral_finset_sum _ (fun i _ => int_cont (by
    have := tone_cont (c i) i
    unfold eChar; fun_prop))]
  have h (i : ℕ) (hi : i ∈ segment N) :
      ∫ x, (↑(tone (c i) i x) : ℂ) * conj (eChar j x) ∂haar = if j = i then c i else 0 := by
    have h' : (j:ℤ) ≠ -↑i := by have := (mem_segment.mp hi).1;omega
    rw [← hat_int,tone_hat]
    simp [h']
  rw [sum_congr rfl h,sum_ite_eq]
  simp only [mem_segment,hj,and_true]
  split_ifs <;> first | rfl | omega

lemma Synth.hat_nat (hf : Synth c f) (j : ℕ) :
    hat f j = if j = 0 then 0 else c j := by
  let z := if j = 0 then 0 else c j
  have h (w : ℂ) : 2 * (hat f j * conj w).re = 2 * (z * conj w).re := by
    rw [← hat_inner hf.1 w j]
    have ht := hf.2.inner (𝕜 := ℝ) (tendsto_const_nhds (x := vec (tone w j)))
    refine tendsto_nhds_unique ht (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop j] with N hN
    simp only [hat_inner (trig_sq c N),trig_hat c j N hN,z]
  exact sub_eq_zero.mp (by
    have he := h (hat f j - z)
    have he' : ( (hat f j - z) * conj (hat f j - z)).re = 0 := by
      rw [sub_mul,Complex.sub_re]
      linarith
    rw [Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_zero] at he'
    exact he')

lemma Synth.admissible (hf : Synth c f) (hB : 0 ≤ B) (hc : Envelope s B c) :
    Admissible s f := by
  refine ⟨hf.1,by simpa using hf.hat_nat 0,B,hB,fun j hj => ?_⟩
  have hp := Int.natAbs_pos.mpr hj
  have hw := hf.hat_nat j.natAbs
  rw [if_neg hp.ne'] at hw
  have he : ‖hat f j‖ = ‖hat f (j.natAbs : ℤ)‖ := by
    rcases le_total 0 j with h|h
    · rw [Int.natCast_natAbs,abs_of_nonneg h]
    · rw [Int.natCast_natAbs,abs_of_nonpos h,hat_neg,RCLike.norm_conj]
  rw [he,hw]
  exact hc _ hp

lemma Admissible.series (hf : Admissible s f) (hs : RangeOK s) :
    ∃ B : ℝ, 0 ≤ B ∧ ∃ c, Envelope s B c ∧ Synth c f := by
  obtain ⟨h,hz,B,hB,hc⟩ := hf
  let c : ℕ → ℂ := fun j => hat f j
  have he : Envelope s B c := by
    intro j hj
    simpa [c] using hc (j:ℤ) (by omega)
  obtain ⟨g,hg⟩ := he.synth hs
  have hv : vec f = vec g := by
    refine hat_ext h hg.1 fun j => ?_
    rw [hg.hat_nat]
    split
    · subst j;simpa
    · rfl
  exact ⟨B,hB,c,he,h,by rw [hv];exact hg.2⟩

end Dilation
