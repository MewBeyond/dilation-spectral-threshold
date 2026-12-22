import Dilation.Base

/-!
The exponent chain starts at zero. Cauchy bounds the square of its adjacency form by
four times the site moment.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

/-- Nonnegative real unit vector. -/
structure Ray {ι : Type*} [Fintype ι] (x : ι → ℝ) : Prop where
  nn : ∀ i, 0 ≤ x i
  one : mass x = 1

abbrev Vec (d : ℕ) := Fin (d+1) → ℝ

def step {d : ℕ} (x : Vec d) := 2 * ∑ i : Fin d, x i.castSucc * x i.succ
def cost {d : ℕ} (x : Vec d) := ∑ i : Fin (d+1), (i.val : ℝ) * x i ^ 2
def gain {d : ℕ} (r : ℝ) (x : Vec d) := step x - r * cost x

def origin (d : ℕ) : Vec d := fun i => if i = 0 then 1 else 0

variable {d : ℕ} {x : Vec d}

lemma origin_ray (d : ℕ) : Ray (origin d) := by
  constructor
  · intro i
    simp only [origin]
    split <;> norm_num
  · simp [mass, origin]

lemma gain_origin (r : ℝ) (d : ℕ) : gain r (origin d) = 0 := by
  simp [origin, gain, step, cost]

lemma cost_nn (x : Vec d) : 0 ≤ cost x := sum_nonneg fun i _ => by positivity

lemma cost_le (x : Vec d) : cost x ≤ d * mass x := by
  unfold cost mass
  rw [mul_sum]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
    (by exact_mod_cast Nat.lt_succ_iff.mp i.isLt) (sq_nonneg _)

lemma step_nn (h : Ray x) : 0 ≤ step x :=
  mul_nonneg (by norm_num) (sum_nonneg fun i _ => mul_nonneg (h.nn _) (h.nn _))

lemma step_le (x : Vec d) : step x ≤ 2 * mass x := by
  have H : step x ≤ ∑ i : Fin d, ((x i.castSucc)^2+(x i.succ)^2) := by
    unfold step
    rw [mul_sum]
    exact sum_le_sum fun i _ => by nlinarith [sq_nonneg (x i.castSucc - x i.succ)]
  refine H.trans ?_
  rw [sum_add_distrib, two_mul]
  apply add_le_add
  · unfold mass
    rw [Fin.sum_univ_castSucc]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · unfold mass
    rw [Fin.sum_univ_succ]
    exact le_add_of_nonneg_left (sq_nonneg _)

lemma step_sq_le (h : Ray x) : step x ^ 2 ≤ 4 * cost x := by
  have H := sum_mul_sq_le_sq_mul_sq univ
    (fun i : Fin d => x i.castSucc) (fun i => x i.succ)
  have H₁ : ∑ i : Fin d, x i.castSucc ^ 2 ≤ 1 := by
    have hh := h.one
    unfold mass at hh
    rw [Fin.sum_univ_castSucc] at hh
    exact le_trans (le_add_of_nonneg_right (sq_nonneg _)) hh.le
  have H₂ : ∑ i : Fin d, x i.succ ^ 2 ≤ cost x := by
    unfold cost
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.cast_zero, zero_mul, zero_add]
    exact sum_le_sum fun i _ => le_mul_of_one_le_left (sq_nonneg _)
      (by simp)
  unfold step
  rw [mul_pow]
  rw [show (2:ℝ)^2 = 4 by norm_num]
  refine mul_le_mul_of_nonneg_left (H.trans ?_) (by norm_num)
  exact le_trans (mul_le_of_le_one_left (by positivity) H₁) H₂

lemma gain_le_two {r : ℝ} (hr : 0 ≤ r) (h : Ray x) : gain r x ≤ 2 := by
  have H := step_le x
  rw [h.one] at H
  exact (sub_le_self _ (mul_nonneg hr (cost_nn x))).trans (by simpa using H)

lemma gain_le_inv {r : ℝ} (hr : 0 < r) (h : Ray x) : gain r x ≤ r⁻¹ := by
  rw [gain, ← one_div, le_div_iff₀ hr]
  nlinarith only [mul_le_mul_of_nonneg_left (step_sq_le h) (sq_nonneg r),
    sq_nonneg (r * step x - 2)]

lemma gain_scale (r t : ℝ) (x : Vec d) :
    gain r (fun i => t * x i) = t^2 * gain r x := by
  have A : step (fun i => t * x i) = t^2 * step x := by
    unfold step
    rw [mul_left_comm (t^2)]
    congr 1
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by ring
  have B : cost (fun i => t * x i) = t^2 * cost x := by
    unfold cost
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [gain, A, B, gain]
  ring

lemma gain_bound {r u : ℝ} (hn : ∀ i, 0 ≤ x i)
    (h : ∀ y : Vec d, Ray y → gain r y ≤ u) :
    gain r x ≤ u * mass x := by
  rcases (mass_nonneg x).eq_or_lt with hx|hx
  · rw [mass_eq_zero.mp hx.symm]
    simp [gain, cost, step, mass]
  let a := (√(mass x))⁻¹
  have ha : a^2 * mass x = 1 := by
    unfold a
    rw [inv_pow, sq_sqrt hx.le, inv_mul_cancel₀ hx.ne']
  have ha' : 0 < a := by unfold a; positivity
  have H := h (fun i => a * x i) ⟨fun i => mul_nonneg ha'.le (hn i),
    by rw [mass_scale, ha]⟩
  rw [gain_scale] at H
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos ha')
  rwa [mul_left_comm, ha, mul_one]

end Dilation
