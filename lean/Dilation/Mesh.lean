import Dilation.Continuant

/-!
Enclose the profile at the cubes of j/16 by a single denominator computation. The upper
test at zero uses the bound two.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

/-- Cubic approximation on the mesh of cube roots. -/
def cubic (x : ℝ) := 2 - (237/100)*x^2 + (223/200)*x^3

def meshTest (j : ℕ) : Bool :=
  let R := 1000*j^3
  let Y := 8192000 + 1115*j^3 - 37920*j^2
  (auditPivot true 4096000 R 34 (Y+8192) 1 (Y+8192)) &&
    auditPivot false 4096000 R 34 (Y-12288) 1 (Y-12288)

lemma meshTable : ∀ i : Fin 17, meshTest (i.val + 1) = true := by
  decide +kernel

lemma meshBounds (j : ℕ) (hj : j ≤ 17) (hj' : 0 < j) :
    cubic (j/16) - 3/1000 ≤ F ((j/16:ℝ)^3) ∧ F ((j/16:ℝ)^3) ≤ cubic (j/16) + 2/1000 := by
  let Y := 8192000 + 1115*j^3 - 37920*j^2
  have bound : 37920*j^2 + 12288 ≤ 8192000 + 1115*j^3 := by
    interval_cases j <;> decide
  have y : (Y:ℝ) = 8192000 + 1115*(j:ℝ)^3 - 37920*(j:ℝ)^2 := by
    unfold Y
    rw [Nat.cast_sub (by omega)]
    push_cast
    rfl
  have h : meshTest j = true := by
    have h := meshTable ⟨j-1,by omega⟩
    simpa [Nat.sub_add_cancel hj'] using h
  unfold meshTest at h
  obtain ⟨u,l⟩ := Bool.and_eq_true_iff.mp h
  have hr : (j/16:ℝ)^3 * 4096000 = ↑(1000*j^3 : ℕ) := by push_cast;ring
  constructor
  · exact audit_F (by decide) (W := 4096000) (by exact hr)
      (h := cubic (j/16) - 3/1000) (D := Y-12288) (by
        rw [Nat.cast_sub (by unfold Y;omega),y];unfold cubic;push_cast;ring) l
  · exact audit_F (by decide) (W := 4096000) (by exact hr)
      (h := cubic (j/16) + 2/1000) (D := Y+8192) (by
        rw [Nat.cast_add,y];unfold cubic;push_cast;ring) u

lemma meshUpper (j : ℕ) (hj : j ≤ 17) :
    F ((j/16:ℝ)^3) ≤ cubic (j/16) + 2/1000 := by
  rcases Nat.eq_zero_or_pos j with h|h
  · subst j
    norm_num [cubic]
    linarith [F_le_two (le_refl 0)]
  · exact (meshBounds j hj h).2

lemma chord_F {x y z : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hyz : y ≤ z) :
    (z^3-x^3) * F (y^3) ≤ (z^3-y^3) * F (x^3) + (y^3-x^3) * F (z^3) := by
  have zn := hx.trans (hxy.trans hyz)
  have xy := pow_le_pow_left₀ hx hxy 3
  have yz := pow_le_pow_left₀ (hx.trans hxy) hyz 3
  rcases (xy.trans yz).eq_or_lt with he|he
  · rw [le_antisymm xy (yz.trans_eq he.symm),←he,sub_self,zero_mul,add_zero]
  apply (le_div_iff₀' (sub_pos.mpr he)).mp
  apply F_le
  intro k v hv
  rw [le_div_iff₀' (sub_pos.mpr he)]
  refine le_trans ?_ (add_le_add
    (mul_le_mul_of_nonneg_left (le_F hv (by positivity)) (sub_nonneg.mpr yz))
    (mul_le_mul_of_nonneg_left (le_F hv (by positivity)) (sub_nonneg.mpr xy)))
  unfold gain
  exact le_of_eq (by ring)

lemma gap_cubic (x y z : ℝ) :
    (z^3-y^3) * cubic x + (y^3-x^3) * cubic z - (z^3-x^3) * cubic y =
      237/100 * ((y-x)*(z-y)) * ((z-x) * (x*y+x*z+y*z)) := by
  unfold cubic
  ring

end Dilation
