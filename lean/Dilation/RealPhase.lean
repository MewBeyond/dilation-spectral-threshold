import Dilation.Orders

/-!
Choose the rotation and the prime phases together, charging the reflected term to the
finite selection.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

open scoped ComplexConjugate

namespace Block

variable (V : Block) {s : ℝ} {P : Finset ℕ}

def signal (s : ℝ) (θ : V.Menu P) (x : Torus) :=
  (wheel θ.2 * V.primary s θ.1 x).re / √(V.load s)

lemma signal_cont (s : ℝ) (θ : V.Menu P) : Continuous (V.signal s θ) := by
  have := V.primary_cont s θ.1
  unfold signal
  fun_prop

lemma signal_second (h : V.based P) (he : 0 < V.load s) (x : Torus) :
    (𝔼 θ : V.Menu P, (V.signal s θ x)^2) = 1/2 := by
  rw [← univ_product_univ, expect_product]
  simp only [signal,div_pow,Real.sq_sqrt he.le]
  simp_rw [← expect_div,spin_two]
  rw [← expect_div,V.primary_second s h]
  field_simp

lemma signal_weight (h : V.based P) (he : 0 < V.load s) (R : Residue) :
    R.size/4 ≤ 𝔼 θ : V.Menu P, ∫ x, R.r x * (V.signal s θ x)^2 ∂haar := by
  rw [mean_int (F := fun θ x => R.r x * (V.signal s θ x)^2)
    (fun θ => int_cont (R.cont.mul ((V.signal_cont _ _).pow 2)))]
  simp_rw [← mul_expect,V.signal_second h he,integral_mul_const]
  change R.size/4 ≤ R.size * (1/2)
  linarith [R.size_pos]

lemma signal_fourth (h : V.based P) (he : 0 < V.load s) :
    (𝔼 θ : V.Menu P, ∫ x, (V.signal s θ x)^4 ∂haar) ≤ 3/4 := by
  have hx (χ : V.Code P) : (𝔼 u : Spin, ∫ x, (V.signal s (χ,u) x)^4 ∂haar) =
      3 * (∫ x, ‖V.primary s χ x‖^4 ∂haar) / 8 / (V.load s)^2 := by
    rw [mean_int (F := fun u x => (V.signal s (χ,u) x)^4)
      (fun u => int_cont ((V.signal_cont _ _).pow 4))]
    have hs : (√(V.load s))^4 = V.load s ^ 2 := by
      rw [show (4:ℕ)=2*2 by decide,pow_mul,Real.sq_sqrt he.le]
    simp_rw [signal,div_pow,hs,← expect_div,spin_four,integral_div,integral_const_mul]
  rw [← univ_product_univ,expect_product]
  simp_rw [hx,← expect_div,← mul_expect]
  rw [div_le_iff₀ (by positivity)]
  linarith [V.primary_fourth s h]

def penalty (s : ℝ) (θ : V.Menu P) :=
  (2 * V.mirrorLoss s θ.1 + 4 * zetaBound s) / V.load s

lemma penalty_nn (hs : RangeOK s) (he : 0 < V.load s) (θ : V.Menu P) :
    0 ≤ V.penalty s θ := by
  have hz := zetaBound_pos hs
  have hm : 0 ≤ V.mirrorLoss s θ.1 := integral_nonneg (fun _ => sq_nonneg _)
  unfold penalty
  positivity

lemma phase_choice (hs : RangeOK s) (h : V.based P) (R : Residue)
    {η : ℝ} (hη : 0 < η) (he : 0 < V.load s) (hb : 6*zetaBound s ≤ tolerance R η * V.load s) :
    ∃ θ : V.Menu P, R.size^2 / 2048 ≤ R.gain (V.signal s θ) ∧ V.penalty s θ ≤ η := by
  apply select_choice R hη (V.signal_cont s) (V.signal_weight h he R)
    ((V.signal_fourth h he).trans (by norm_num)) (V.penalty_nn hs he)
  rw [← univ_product_univ, expect_product]
  simp_rw [penalty,expect_const univ_nonempty,← expect_div,expect_add_distrib,
    ← mul_expect,expect_const univ_nonempty]
  rw [div_le_iff₀ he]
  linarith [V.mirror_small hs h]

end Block

end Dilation
