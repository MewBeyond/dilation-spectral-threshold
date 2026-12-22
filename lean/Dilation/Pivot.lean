import Dilation.Jacobi

/-!
Eliminate the first site by completing a square. Upper certificates propagate backwards
and strict positivity propagates forwards.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

/-- Tridiagonal pencil with possibly modified first pivot. -/
def pencil {d : ℕ} (z h r : ℝ) (v : Vec d) :=
  h * mass v + r * cost v - step v - (h-z)*(v 0)^2

def WeakPencil (z h r : ℝ) :=
  ∀ (d : ℕ) (v : Vec d), (∀ i, 0 ≤ v i) → 0 ≤ pencil z h r v

def StrongPencil (z h r : ℝ) :=
  ∀ (d : ℕ) (v : Vec d), (∀ i, 0 ≤ v i) → 0 < mass v → 0 < pencil z h r v

variable {z h y r : ℝ} {d : ℕ}

lemma pencil_F (hu : WeakPencil y y r) : F r ≤ y := by
  apply F_le
  intro k v hv
  have H := hu k v hv.nn
  rw [pencil,hv.one] at H
  unfold gain
  linarith

lemma F_pencil (hr : 0 ≤ r) (hl : F r < y) : StrongPencil y y r := by
  intro k v hv hm
  have H := gain_bound hv (u := F r) fun _ ht => le_F ht hr
  rw [pencil]
  unfold gain at H
  linarith [mul_lt_mul_of_pos_right hl hm]

lemma pencil_first (v : Vec 0) : pencil z h r v = z * v 0 ^ 2 := by
  simp [pencil, mass, step, cost]
  ring

lemma StrongPencil.pos (H : StrongPencil z h r) : 0 < z := by
  have A := H 0 _ (origin_ray 0).nn (by rw [(origin_ray 0).one];exact one_pos)
  simpa [pencil_first, origin] using A

lemma mass_tail (v : Vec (d+1)) :
    mass v = (v 0)^2 + mass (fun i : Fin (d+1) => v i.succ) := by
  unfold mass
  rw [Fin.sum_univ_succ]

lemma pencil_tail (v : Vec (d+1)) (hz : 0 < z) :
    pencil z h r v = z * (v 0 - v (Fin.succ 0) / z)^2 +
      pencil (h+r-z⁻¹) (h+r) r (fun i : Fin (d+1) => v i.succ) := by
  let u : Vec d := fun i => v i.succ
  have hc : cost v = cost u + mass u := by
    unfold cost mass
    rw [Fin.sum_univ_succ, ← sum_add_distrib]
    simp only [Fin.val_zero,Nat.cast_zero,zero_mul,zero_add]
    apply sum_congr rfl
    intro i _
    simp only [Fin.val_succ,Nat.cast_add,Nat.cast_one,u]
    ring
  have hs : step v = 2 * v 0 * u 0 + step u := by
    unfold step
    rw [Fin.sum_univ_succ,mul_add,←mul_assoc]
    rfl
  rw [pencil, hc, hs, mass_tail, pencil]
  dsimp only [u]
  field_simp
  ring

lemma pivot_forward (H : StrongPencil z h r) :
    StrongPencil (h+r-z⁻¹) (h+r) r := by
  intro k v hv hm
  let w : Vec (k+1) := Fin.cons (v 0 / z) v
  have hw : ∀ i, 0 ≤ w i := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact div_nonneg (hv 0) H.pos.le
    · simpa [w] using hv j
  have hw' : (fun i : Fin (k+1) => w i.succ) = v := by ext; simp [w]
  have a := H (k+1) w hw (by rw [mass_tail, hw']; positivity)
  rw [pencil_tail w H.pos,hw'] at a
  simpa [w] using a

lemma pivot_backward (hz : 0 < z)
    (H : WeakPencil (h+r-z⁻¹) (h+r) r) : WeakPencil z h r := by
  intro k v hv
  cases k with
  | zero => rw [pencil_first]; positivity
  | succ k =>
    rw [pencil_tail v hz]
    exact add_nonneg (by positivity) (H _ _ fun i => hv _)

lemma pivot_safe (hz : 1 ≤ z) (ht : 2 ≤ h+r) (hr : 0 ≤ r) :
    WeakPencil z h r := by
  intro k
  induction k generalizing z h with
  | zero => intro v _; rw [pencil_first]; exact mul_nonneg (by linarith) (sq_nonneg _)
  | succ k ih =>
    intro v hv
    rw [pencil_tail v (by linarith)]
    refine add_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (ih ?_ ?_ _ fun i => hv _)
    · linarith [inv_le_one_of_one_le₀ hz]
    · linarith

end Dilation
