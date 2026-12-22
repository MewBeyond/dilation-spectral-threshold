import Dilation.Rays

/-!
Suprema over finite chains. The cap refers to the largest exponent, so a cap of zero
leaves one coordinate.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

/-- Supremum of Jacobi quotients over all finite nonnegative unit vectors. -/
def F (r : ℝ) : ℝ := sSup {a | ∃ d : ℕ, ∃ x : Vec d, Ray x ∧ a = gain r x}

/-- Same variational problem with exponents at most d. -/
def cap (d : ℕ) (r : ℝ) : ℝ := sSup {a | ∃ x : Vec d, Ray x ∧ a = gain r x}

variable {d : ℕ} {r t u : ℝ} {x : Vec d}

lemma le_cap (h : Ray x) (hr : 0 ≤ r) : gain r x ≤ cap d r :=
  le_csSup (s := {a | ∃ y : Vec d, Ray y ∧ a = gain r y})
    ⟨2, fun _ ⟨_, hv, he⟩ => he ▸ gain_le_two hr hv⟩ ⟨x,h,rfl⟩

lemma cap_le (h : ∀ y : Vec d, Ray y → gain r y ≤ u) : cap d r ≤ u :=
  csSup_le (s := {a | ∃ y : Vec d, Ray y ∧ a = gain r y})
    ⟨0, origin d,origin_ray d,(gain_origin r d).symm⟩ fun _ ⟨y,hy,he⟩ => he ▸ h y hy

lemma cap_nn (d : ℕ) (hr : 0 ≤ r) : 0 ≤ cap d r := by
  simpa only [gain_origin] using le_cap (origin_ray d) hr

lemma exists_gt_cap (h : u < cap d r) : ∃ y : Vec d, Ray y ∧ u < gain r y := by
  by_contra! H
  exact h.not_ge (cap_le H)

lemma le_F (h : Ray x) (hr : 0 ≤ r) : gain r x ≤ F r :=
  le_csSup (s := {a | ∃ d : ℕ, ∃ y : Vec d, Ray y ∧ a = gain r y})
    ⟨2, fun _ ⟨_,_, hv, he⟩ => he ▸ gain_le_two hr hv⟩ ⟨d,x,h,rfl⟩

lemma F_le (h : ∀ j : ℕ, ∀ y : Vec j, Ray y → gain r y ≤ u) : F r ≤ u :=
  csSup_le (s := {a | ∃ d : ℕ, ∃ y : Vec d, Ray y ∧ a = gain r y})
    ⟨0,0,origin 0,origin_ray 0,(gain_origin r 0).symm⟩ fun _ ⟨j,y,hy,he⟩ => he ▸ h j y hy

lemma F_nn (hr : 0 ≤ r) : 0 ≤ F r := by simpa only [gain_origin] using le_F (origin_ray 0) hr

lemma cap_le_F (d : ℕ) (hr : 0 ≤ r) : cap d r ≤ F r := cap_le fun _ h => le_F h hr

lemma F_le_two (hr : 0 ≤ r) : F r ≤ 2 := F_le fun _ _ h => gain_le_two hr h

lemma F_le_inv (hr : 0 < r) : F r ≤ r⁻¹ := F_le fun _ _ h => gain_le_inv hr h

lemma F_anti (hr : 0 ≤ r) (hrt : r ≤ t) : F t ≤ F r := by
  refine F_le fun i v hv => le_trans ?_ (le_F hv hr)
  exact sub_le_sub_left (mul_le_mul_of_nonneg_right hrt (cost_nn v)) _

lemma F_convex : ConvexOn ℝ (Set.Ioi 0) F := by
  refine ⟨convex_Ioi _, ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul]
  refine F_le fun i v hv => le_trans ?_ (add_le_add
    (mul_le_mul_of_nonneg_left (le_F hv (Set.mem_Ioi.mp hx).le) ha)
    (mul_le_mul_of_nonneg_left (le_F hv (Set.mem_Ioi.mp hy).le) hb))
  unfold gain
  nlinarith only [congrArg (· * step v) hab]

lemma F_cont : ContinuousOn F (Set.Ioi 0) := F_convex.continuousOn isOpen_Ioi

lemma F_at (hr : 0 < r) : ContinuousAt F r :=
  F_cont.continuousAt (isOpen_Ioi.mem_nhds hr)

lemma F_ge_trial (hr : 0 ≤ r) : r ≤ F r * (r^2+1) := by
  let y : Vec 1 := ![r,1]
  have yn : ∀ i, 0 ≤ y i := by intro i; fin_cases i <;> simp [y, hr]
  have H := gain_bound yn (u := F r) fun _ hv => le_F hv hr
  have M : mass y = r^2+1 := by simp [mass, y, Fin.sum_univ_succ]
  have A : gain r y = r := by
    norm_num [y,gain,step,cost,Fin.sum_univ_succ,Fin.castSucc_zero]
    ring
  rwa [M, A] at H

lemma F_large (hr : 1 ≤ r) : 1 ≤ 2*r * F r := by
  have h0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
  apply le_of_mul_le_mul_left _ h0
  nlinarith only [F_ge_trial h0.le, mul_nonneg (show 0 ≤ r^2 - 1 by nlinarith) (F_nn h0.le)]

lemma F_small (hr : 0 ≤ r) (hr1 : r ≤ 1) : 1 ≤ 2 * F r := by
  have h := F_large (r := 1) le_rfl
  linarith [F_anti hr hr1]

lemma F_pos (hr : 0 < r) : 0 < F r :=
  pos_of_mul_pos_left (hr.trans_le (F_ge_trial hr.le)) (by positivity)

end Dilation
