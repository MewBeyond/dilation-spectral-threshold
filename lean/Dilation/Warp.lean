import Dilation.WarpTaylor

/-!
Use the forward change of variables throughout. This avoids differentiating the Jacobi
profile.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

def U (s b z : ℝ) := z + q s * log (1+z/b)

def jacobianU (s b z : ℝ) := 1 + q s / (b+z)

def densityRatio (s b z : ℝ) := exp (-q s*log (1+z/b)) / jacobianU s b z

def weight (s b u : ℝ) := 1 + pLin s u / b + pQuad s u / b^2

variable {s b z : ℝ}

lemma U_deriv (s : ℝ) (hb : 0 < b) (hz : 0 < b+z) :
    HasDerivAt (U s b) (jacobianU s b z) z := by
  have hp : 0 < 1+z/b := by rw [show 1+z/b = (b+z)/b by field_simp]; exact div_pos hz hb
  convert (hasDerivAt_id' z).add
    (((((hasDerivAt_id' z).div_const b).const_add 1).log hp.ne').const_mul (q s)) using 1
  unfold jacobianU
  field_simp

lemma jacobianU_ge (hs : RangeOK s) (hz : 0 < b+z) : 1 ≤ jacobianU s b z :=
  le_add_of_nonneg_right (div_pos hs.q_pos hz).le

lemma U_left (hs : RangeOK s) (hb : 0 < b) (hz : 0 < b+z) (hl : z ≤ 0) :
    U s b z ≤ z := by
  apply add_le_of_nonpos_right
  apply mul_nonpos_of_nonneg_of_nonpos hs.q_pos.le
  exact log_nonpos (by rw [show 1+z/b = (b+z)/b by field_simp];exact (div_pos hz hb).le)
    (add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg hl hb.le))

lemma U_right (hs : RangeOK s) (hb : 0 < b) (hl : 0 ≤ z) :
    z ≤ U s b z :=
  le_add_of_nonneg_right (mul_nonneg hs.q_pos.le
    (log_nonneg (le_add_of_nonneg_right (div_nonneg hl hb.le))))

lemma U_mag (hs : RangeOK s) (hb : 0 < b) (hz : 0 < b+z) : |z| ≤ |U s b z| := by
  rcases le_total z 0 with h|h
  · rw [abs_of_nonpos h]
    exact (neg_le_neg (U_left hs hb hz h)).trans (neg_le_abs _)
  · rw [abs_of_nonneg h]
    exact (U_right hs hb h).trans (le_abs_self _)

lemma transPoly_eq (s b z : ℝ) :
    transPoly s (warp s (z/b) (1/b)) (1/b) = weight s b (U s b z) := by
  have he : warp s (z/b) (1/b) = U s b z / b := by unfold warp U;ring
  rw [he,transPoly,weight,pLin,pQuad]
  ring

lemma spread_eq (s : ℝ) (hb : 0 < b) (hz : 0 < b+z) :
    spread s (z/b) (1/b) = (1+z/b) * jacobianU s b z := by
  unfold spread jacobianU
  field_simp

lemma warpBound_nn (s : ℝ) : 0 ≤ warpBound s := by
  unfold warpBound numerCost polyCost denomCost warpCost Quad.expBound
  dsimp only
  positivity

theorem densityRatio_bound (hs : RangeOK s) (hb : 10 ≤ b) (hz : |z| ≤ b/10) :
    |densityRatio s b z - weight s b (U s b z)| ≤
      (2 * warpBound s / b^3) * (1+|U s b z|)^3 := by
  have hp : 0 < b := by linarith
  have hz' : 0 < b+z := by linarith [neg_le_abs z]
  let r := (1+|z|)/b
  have hu : r ≤ 1/4 := by unfold r;rw [div_le_iff₀ hp];linarith
  have hr : Small r := ⟨by unfold r;positivity,by linarith⟩
  have hh : 0 < 1+|z| := by positivity
  have hx : |z/(1+|z|)| ≤ 1 := by rw [abs_div,abs_of_pos hh,div_le_one hh];linarith
  have hy : |1/(1+|z|)| ≤ 1 := by rw [abs_div,abs_of_pos hh,abs_one,div_le_one hh];simp
  have h := warp_error hr hu hx hy hs
  rw [show r*(z/(1+|z|)) = z/b by unfold r;field_simp,
      show r*(1/(1+|z|)) = 1/b by unfold r;field_simp,transPoly_eq,spread_eq _ hp hz'] at h
  have hu' := jacobianU_ge hs hz'
  have hg : 1/2 ≤ 1+z/b := by
    have : -(1/2) ≤ z/b := (le_div_iff₀ hp).mpr (by linarith [neg_le_abs z])
    linarith
  let g := (1+z/b) * jacobianU s b z
  have hg' : 1/2 ≤ g := (le_mul_of_one_le_right (by linarith : 0 ≤ 1+z/b) hu').trans' hg
  have he : (densityRatio s b z - weight s b (U s b z))*g =
      exp (-q s*log (1+z/b)) * (1+z/b) - weight s b (U s b z) * g := by
    unfold g densityRatio
    rw [sub_mul]
    congr 1
    have : 0 < jacobianU s b z := by linarith
    field_simp
  change |exp _ * (1+z/b) - weight _ _ _ * g| ≤ _ at h
  rw [← he, abs_mul, abs_of_pos (by linarith : 0 < g)] at h
  refine le_trans (b := 2 * (warpBound s * r^3)) (by nlinarith [abs_nonneg (densityRatio s b z - weight s b (U s b z))]) ?_
  rw [show 2*(warpBound s*r^3) = 2*warpBound s/b^3*(1+|z|)^3 by unfold r;ring]
  have := warpBound_nn s
  have := U_mag hs hp hz'
  gcongr

end Dilation
