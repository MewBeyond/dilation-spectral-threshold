import Dilation.Local

/-!
Compare the numerator with the full weighted denominator before taking the local bound.
Large exponents require no smallness hypothesis.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

variable {d : ℕ} {x : Vec d} {z r w : ℝ}

lemma Ray.chain_bounds (hx : Ray x) (hz : 0 ≤ z) (hz1 : z < 1) :
    1+z*step x ≤ form (chain d z) x ∧
      form (chain d z) x ≤ 1+z*step x+2*z^2/(1-z) := by
  rw [chain_second z, hx.one]
  have l := form_nn (far_nn 2 hz) hx.nn
  have h := form_le (far_nn 2 hz) (far_row 2 hz hz1) (far_col 2 hz hz1) x
  rw [hx.one] at h
  constructor
  · exact le_add_of_nonneg_right (by positivity)
  · rw [mul_div_assoc]
    linarith

lemma Ray.chain_first (hx : Ray x) (hz : 0 ≤ z) (hz1 : z < 1) :
    1 ≤ form (chain d z) x ∧ form (chain d z) x ≤ 1+2*z/(1-z) := by
  rw [chain_split z,hx.one]
  have l := form_nn (far_nn 1 hz) hx.nn
  have h := form_le (far_nn 1 hz) (far_row 1 hz hz1) (far_col 1 hz hz1) x
  rw [hx.one,pow_one] at h
  constructor
  · exact le_add_of_nonneg_right (by positivity)
  · rw [mul_div_assoc]
    linarith

lemma Ray.chain_log (hx : Ray x) (hz : 0 ≤ z) (hz1 : z < 1) :
    z*step x - 4*z^2 ≤ log (form (chain d z) x) := by
  have a := step_nn hx
  have b := step_le x
  rw [hx.one] at b
  have e : 0 < 1 + z*step x := by positivity
  refine le_trans ?_ (log_le_log e (hx.chain_bounds hz hz1).1)
  have h := log_le_sub_one_of_pos (inv_pos.mpr e)
  rw [log_inv] at h
  have H : z*step x - 4*z^2 ≤ 1-(1+z*step x)⁻¹ := by
    rw [le_sub_comm,← one_div,div_le_iff₀ e]
    have ha : (z*step x)^2 ≤ (z*2)^2 :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (by simpa using b) hz) 2
    nlinarith only [ha,mul_nonneg (sq_nonneg z) (mul_nonneg hz a)]
  linarith

/-- Damping is charged to the input norm without expanding at large indices. -/
def tilt (w : ℝ) (i : ℕ) : ℝ := exp (w * i / 2)

lemma Ray.weighted (hx : Ray x) (w : ℝ) :
    1 + w*cost x ≤ mass (fun i => tilt w i.val * x i) := by
  conv_lhs => lhs; rw [← hx.one]
  simp only [cost, mass, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [mul_pow,tilt,← exp_nat_mul]
  push_cast
  rw [show 2 * (w * (i.val:ℝ) / 2) = w * (i.val:ℝ) by ring]
  nlinarith only [mul_le_mul_of_nonneg_right (add_one_le_exp (w * i.val)) (sq_nonneg (x i))]

lemma Ray.tilted_upper (hx : Ray x) (hz : 0 < z) (hz1 : z < 1)
    (hw : 0 ≤ w) :
    form (chain d z) x ≤ exp (z * F (w/z) + 2*z^2/(1-z)) *
      mass (fun i => tilt w i.val * x i) := by
  have hf := F_nn (div_nonneg hw hz.le)
  have hd : 0 < 1-z := sub_pos.mpr hz1
  have hn : 0 ≤ z * F (w/z) + 2*z^2/(1-z) := by positivity
  have ht : 1 ≤ mass (fun i => tilt w i.val * x i) :=
    (le_add_of_nonneg_right (mul_nonneg hw (cost_nn x))).trans (hx.weighted w)
  have h := mul_le_mul_of_nonneg_left (le_F hx (div_nonneg hw hz.le)) hz.le
  rw [gain, mul_sub, ← mul_assoc, mul_div_cancel₀ _ hz.ne'] at h
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (add_one_le_exp _) (zero_le_one.trans ht))
  rw [add_mul,one_mul]
  have h' := le_mul_of_one_le_right hn ht
  linarith only [h,h',hx.weighted w,(hx.chain_bounds hz.le hz1).2]

lemma form_abs {ι : Type*} [Fintype ι] {A : ι → ι → ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (y : ι → ℝ) : form A y ≤ form A (fun i => |y i|) := by
  exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_right (by rw [← abs_mul]; exact le_abs_self _) (hA i j)

lemma chain_upper (x : Vec d) (hz : 0 < z) (hz1 : z < 1) (hw : 0 ≤ w) :
    form (chain d z) x ≤ exp (z * F (w/z) + 2*z^2/(1-z)) *
      mass (fun i => tilt w i.val * x i) := by
  refine le_trans (form_abs (chain_nn hz.le) x) ?_
  let y : Vec d := fun i => |x i|
  have h : mass (fun i => tilt w i.val*x i) = mass (fun i => tilt w i.val*y i) := by
    simp [y,mass,mul_pow]
  rw [h]
  rcases (mass_nonneg y).eq_or_lt with hy|hy
  · have hz' := mass_eq_zero.mp hy.symm
    change form _ y ≤ _
    rw [hz']
    simp [form,mass]
  let c := (√(mass y))⁻¹
  have hc : 0 < c := by unfold c; positivity
  have hcy : Ray (fun i => c * y i) := by
    refine ⟨fun i => mul_nonneg hc.le (abs_nonneg _), ?_⟩
    rw [mass_scale]
    unfold c
    rw [inv_pow,sq_sqrt hy.le,inv_mul_cancel₀ hy.ne']
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hc)
  have H := hcy.tilted_upper hz hz1 hw
  rw [form_scale] at H
  simp_rw [mul_left_comm (tilt w _) c] at H
  rw [mass_scale, mul_left_comm _ (c^2)] at H
  exact H

end Dilation
