import Dilation.Coordinates

/-!
An explicit stationary price attains the global infimum uniquely by the strict
exponential tangent inequality.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

def ell (s : ℝ) := log (alpha s * q s * H (alpha s)) / q s
def mainTerm (s l : ℝ) := exp l + leadJ s l
def C (s : ℝ) := mainTerm s (ell s)

variable {s : ℝ}

lemma scaleJ_pos (hs : RangeOK s) (l : ℝ) : 0 < scaleJ s l := mul_pos hs.q_pos (exp_pos _)

lemma leadJ_pos (hs : RangeOK s) (l : ℝ) : 0 < leadJ s l :=
  mul_pos (scaleJ_pos hs l) (H_pos hs.a_mem)

lemma C_pos (hs : RangeOK s) : 0 < C s := add_pos (exp_pos _) (leadJ_pos hs _)

lemma J_positive (hs : RangeOK s) {c : ℝ} (hc : 0 < c) : 0 < J s c := by
  rw [← exp_log hc, (J_eq hs _).2]
  exact leadJ_pos hs _

lemma q_ell (hs : RangeOK s) :
    q s * ell s = log (alpha s * q s * H (alpha s)) := mul_div_cancel₀ _ hs.q_pos.ne'

lemma stationarity (hs : RangeOK s) :
    exp (ell s) = alpha s * leadJ s (ell s) := by
  have ha := hs.a_pos
  have hq := hs.q_pos
  have hh := H_pos hs.a_mem
  have he : exp (q s * ell s) = alpha s * q s * H (alpha s) := by
    rw [q_ell hs,exp_log (by positivity)]
  calc
    exp (ell s) = exp (q s * ell s) * exp (-alpha s * ell s) := by
      rw [← exp_add,← add_mul,← q_eq]
      congr 1
      ring
    _ = _ := by rw [he, leadJ, scaleJ]; ring

lemma cstar_formula (hs : RangeOK s) :
    exp (ell s) = (alpha s * J s 1)^s := by
  have ha := hs.a_pos
  have hq := hs.q_pos
  have hh := H_pos hs.a_mem
  have he : J s 1 = q s * H (alpha s) := by
    simpa [leadJ, scaleJ] using (J_eq hs 0).2
  rw [he,rpow_def_of_pos (by positivity), ← mul_assoc, ← q_ell hs]
  congr 1
  linear_combination -ell s * hs.sq_eq

lemma leadJ_add (s l x : ℝ) :
    leadJ s (l+x) = leadJ s l * exp (-alpha s*x) := by
  unfold leadJ scaleJ
  rw [mul_add,exp_add]
  ring

lemma strict_main (hs : RangeOK s) {l : ℝ} (hl : l ≠ ell s) : C s < mainTerm s l := by
  let x := l - ell s
  have he : l = ell s + x := by unfold x;ring
  have hx := Real.add_one_lt_exp (show x ≠ 0 from sub_ne_zero.mpr hl)
  have hy := add_one_le_exp (-alpha s*x)
  unfold C mainTerm
  rw [he, exp_add,leadJ_add]
  have h₁ := mul_lt_mul_of_pos_left hx (exp_pos (ell s))
  have h₂ := mul_le_mul_of_nonneg_left hy (leadJ_pos hs (ell s)).le
  nlinarith only [h₁,h₂,congrArg (· * x) (stationarity hs)]

theorem C_inf (hs : RangeOK s) :
    C s = sInf ((fun c => c + J s c) '' Set.Ioi (0:ℝ)) := by
  symm
  apply IsLeast.csInf_eq
  constructor
  · exact ⟨exp (ell s),exp_pos _,by dsimp only;rw [(J_eq hs _).2];rfl⟩
  · rintro _ ⟨c,hc,rfl⟩
    change 0 < c at hc
    dsimp only
    rw [← exp_log hc,(J_eq hs _).2]
    rcases eq_or_ne (log c) (ell s) with h|h
    · rw [h]; exact le_rfl
    · exact (strict_main hs h).le

end Dilation
