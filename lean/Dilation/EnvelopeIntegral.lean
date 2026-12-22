import Dilation.DensityMoments
import Dilation.Minimum

/-!
A single integrable envelope controls a compact set of prices and all polynomial weights
used in the change of variables.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

def envelope (s u : ℝ) := (1+|u|)^5 * density s (ell s-1) u

variable {s l b : ℝ}

lemma envelope_nn (s u : ℝ) : 0 ≤ envelope s u :=
  mul_nonneg (by positivity) (density_pos _ _ _).le

@[fun_prop] lemma envelope_cont (s : ℝ) : Continuous (envelope s) := by
  unfold envelope
  fun_prop

lemma envelope_integrable (hs : RangeOK s) : Integrable (envelope s) := by
  unfold envelope
  let l := ell s-1
  rw [(change_density hs l (fun u => (1+|u|)^5)).1]
  let M := 1+q s*(1+|l|)
  have hq := hs.q_pos
  have hm : 0 < M := by unfold M;positivity
  have hh : Integrable (fun t => rho (alpha s) t + |t^5*rho (alpha s) t|) :=
    (rho_integrable hs.a_mem).add (moment_integrable hs.a_mem 5).abs
  refine (hh.const_mul (scaleJ s l*M^5)).mono' (Continuous.aestronglyMeasurable (by fun_prop))
    (ae_of_all _ fun t => ?_)
  have hz := rho_pos (alpha s) t
  have hc := scaleJ_pos hs l
  have ha : 1+|q s*(t-l)| ≤ M*max 1 |t| := by
    rw [abs_mul,abs_of_pos hq]
    have : |t-l| ≤ |t|+|l| := by simpa using abs_sub_le t 0 l
    have hm₁ : 1 ≤ max 1 |t| := le_max_left _ _
    have hm₂ : |t| ≤ max 1 |t| := le_max_right _ _
    have h : 1+|q s| *(|t|+|l|) ≤ M*max 1 |t| := by
      rw [abs_of_pos hq]
      unfold M
      nlinarith [mul_le_mul_of_nonneg_left hm₂ hq.le,
        mul_le_mul_of_nonneg_left hm₁ (mul_nonneg hq.le (abs_nonneg l))]
    rw [abs_of_pos hq] at h
    exact le_trans (by gcongr) h
  have hu : max 1 |t| ^ 5 ≤ 1 + |t|^5 := by
    rcases le_total 1 |t| with ht|ht
    · rw [max_eq_right ht];linarith
    · rw [max_eq_left ht,one_pow]
      exact le_add_of_nonneg_right (by positivity)
  have h' := pow_le_pow_left₀ (by positivity) ha 5
  rw [mul_pow] at h'
  rw [Real.norm_of_nonneg (by positivity),abs_mul (t^5),abs_pow,abs_of_pos hz]
  calc
    _ ≤ scaleJ s l*(M^5*(1+|t|^5)*rho (alpha s) t) := by
      apply mul_le_mul_of_nonneg_left _ hc.le
      exact mul_le_mul_of_nonneg_right (h'.trans (mul_le_mul_of_nonneg_left hu (by positivity))) hz.le
    _ = _ := by ring

lemma density_envelope (hl : l ∈ prices s) (u : ℝ) :
    (1+|u|)^3 * density s l u ≤ envelope s u :=
  mul_le_mul (pow_le_pow_right₀ (by simp) (by norm_num))
    (density_anti s u hl.1) (density_pos _ _ _).le (by positivity)

lemma weight_bound (hs : RangeOK s) (hb : 1 ≤ b) (u : ℝ) :
    |weight s b u| ≤ 20*(1+|u|)^2 := by
  have hq : |q s| ≤ 2 := (abs_of_pos hs.q_pos).le.trans hs.q_ub.le
  have hn : 0 < b := by linarith
  have hp : |pLin s u| ≤ 2*(1+|u|) := by
    rw [pLin,abs_mul,abs_neg,add_comm u]
    exact mul_le_mul hq ((abs_add_le _ _).trans (by simp)) (abs_nonneg _) (by norm_num)
  have hd : |pQuad s u| ≤ 3*|u|^2 + 10*|u| + 4 := by
    have h₁ : |q s+1| ≤ 3 := (abs_add_le _ _).trans (by rw [abs_one];linarith)
    have h₂ : |2*q s+1| ≤ 5 := by
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_one,abs_of_pos (by norm_num : (0:ℝ)<2)]
      linarith
    have h₃ := pow_le_pow_left₀ (abs_nonneg _) hq 2
    unfold pQuad
    apply (abs_add_le _ _).trans
    refine add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_
    · rw [abs_div,abs_mul,abs_pow,abs_of_pos (by norm_num : (0:ℝ)<2)]
      nlinarith only [mul_le_mul_of_nonneg_right (abs_prod hq h₁) (sq_nonneg |u|)]
    · exact (abs_prod (abs_prod hq h₂) le_rfl).trans_eq (by ring)
    · rw [abs_pow];linarith
  unfold weight
  have hu := le_trans (abs_add_le _ _) (add_le_add
    (abs_add_le 1 (pLin s u / b)) (le_refl |pQuad s u / b^2|))
  rw [abs_one,abs_div,abs_div,abs_pow,abs_of_pos hn] at hu
  have H : 1 ≤ b^2 := one_le_pow₀ hb
  refine hu.trans ?_
  nlinarith [div_le_self (abs_nonneg (pLin s u)) hb,
    div_le_self (abs_nonneg (pQuad s u)) H, abs_nonneg u]

end Dilation
