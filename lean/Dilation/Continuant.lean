import Dilation.Pivot

/-!
Integer certificates stop before any zero pivot is used as a divisor. Natural
subtraction deliberately clamps a nonpositive next determinant to zero.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

/-- Integer continuants. A nonpositive pivot terminates a lower certificate.
A pivot at least one with all later diagonals at least two terminates an upper one. -/
def auditPivot (hi : Bool) (W R : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → Bool) (fun _ _ _ => false)
    fun _ next D A B =>
      if B = 0 then !hi else
      if W*A ≤ B ∧ 2*W ≤ D+R then hi else
        next (D+R) B ((D+R)*B-W*W*A)

lemma audit_start (hi : Bool) (W R D A B : ℕ) : auditPivot hi W R 0 D A B = false := rfl

lemma audit_next (hi : Bool) (W R k D A B : ℕ) :
    auditPivot hi W R (k+1) D A B =
    (if B = 0 then !hi else
    if W*A ≤ B ∧ 2*W ≤ D+R then hi else
      auditPivot hi W R k (D+R) B ((D+R)*B-W*W*A)) := rfl

def pencilVerdict (hi : Bool) (z h r : ℝ) : Prop :=
  if hi then WeakPencil z h r else ¬StrongPencil z h r

variable {hi : Bool} {W R D A B k : ℕ} {z h r : ℝ}

lemma pivot_cast (hb : 0 < B) (hd : h*W = D)
    (hr : r*W = R) (hz : z*W*A = B) :
    max ((h+r-z⁻¹)*W*B) 0 = (↑((D+R)*B-W*W*A : ℕ) : ℝ) := by
  have zz : z ≠ 0 := by
    rintro rfl
    simp at hz
    exact (show (0:ℝ) < B by positivity).ne hz
  have eid : (h+r-z⁻¹)*W*B = ((D:ℝ)+R)*B-W*W*A := by
    rw [←hd,←hr,←hz];field_simp
  rw [eid]
  rcases le_total (W*W*A) ((D+R)*B) with H|H
  · rw [Nat.cast_sub H,max_eq_left]
    · push_cast; rfl
    · exact sub_nonneg.mpr (by exact_mod_cast H)
  · rw [Nat.sub_eq_zero_of_le H,Nat.cast_zero,max_eq_right]
    exact sub_nonpos.mpr (by exact_mod_cast H)

lemma auditPivot_sound (hw : 0 < W) (hr : r*W = R) (ha : 0 < A)
    (hd : h*W = D) (hz : max (z*W*A) 0 = B)
    (hc : auditPivot hi W R k D A B = true) : pencilVerdict hi z h r := by
  have hw' : (0:ℝ) < W := by exact_mod_cast hw
  induction k generalizing A B D z h with
  | zero => simp [audit_start] at hc
  | succ k ih =>
    rw [audit_next] at hc
    split at hc
    next hB =>
      subst B
      cases hi
      · intro H
        have zp := H.pos
        exact (show (0:ℝ) < max (z*W*A) 0 from lt_of_lt_of_le (by positivity)
          (le_max_left _ _)).ne' (by simpa using hz)
      · contradiction
    next ne =>
      have hb : 0 < B := Nat.pos_of_ne_zero ne
      have hb' : (0:ℝ) < B := by exact_mod_cast hb
      have ez : z*W*A = B := (max_eq_left (by
          exact (lt_of_not_ge (fun h => hb'.ne (by rw [← hz,max_eq_right h]))).le :
            (0:ℝ) ≤ z*W*A)).symm.trans hz
      have zpos : 0 < z := pos_of_mul_pos_left
        (pos_of_mul_pos_left (show 0 < z*W*A by rwa [ez]) (by positivity)) hw'.le
      split at hc
      next H =>
        cases hi
        · contradiction
        · refine pivot_safe ?_ ?_ ?_
          · apply le_of_mul_le_mul_right _ hw'
            apply le_of_mul_le_mul_right _ (show (0:ℝ) < A by positivity)
            rw [ez,one_mul]
            exact_mod_cast H.1
          · apply le_of_mul_le_mul_right _ hw'
            rw [add_mul,hd,hr]
            exact_mod_cast H.2
          · exact (le_of_mul_le_mul_right (by rw [hr,zero_mul];positivity) hw')
      next _ =>
        have H := ih hb (show (h+r)*W = ↑(D+R) by rw [add_mul,hd,hr,Nat.cast_add])
          (pivot_cast hb hd hr ez) hc
        cases hi
        · exact fun T => H (pivot_forward T)
        · exact pivot_backward zpos H

lemma audit_F (hw : 0 < W) (hr : r*W = R) (hd : h*W = D)
    (hc : auditPivot hi W R k D 1 D = true) : if hi then F r ≤ h else h ≤ F r := by
  have eb : max (h*W*(1:ℕ)) 0 = (D:ℝ) := by
    rw [hd,Nat.cast_one,mul_one,max_eq_left (by positivity)]
  have ha := auditPivot_sound hw hr one_pos hd eb hc
  cases hi
  · exact le_of_not_gt fun hl => ha (F_pencil
      (le_of_mul_le_mul_right (by rw [zero_mul,hr];positivity) (show (0:ℝ)< W by positivity)) hl)
  · exact pencil_F ha

end Dilation
