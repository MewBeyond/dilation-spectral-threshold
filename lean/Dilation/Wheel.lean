import Dilation.Selection

/-!
Orthogonality on a finite cyclic group with an explicit no-wrap condition for integer
frequencies.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

open scoped ComplexConjugate

/-- Uniform parametrization of the D-th roots of unity. -/
def wheel {D : ℕ} [NeZero D] (u : ZMod D) : ℂ :=
  (ZMod.toAddCircle u).toCircle

variable {D : ℕ} [NeZero D]

lemma wheel_inj : Function.Injective (@wheel D _) :=
  Subtype.coe_injective.comp
    ((AddCircle.injective_toCircle one_ne_zero).comp (ZMod.toAddCircle_injective D))

@[simp] lemma wheel_norm (u : ZMod D) : ‖wheel u‖ = 1 := Circle.norm_coe _

@[simp] lemma wheel_zero : wheel (0 : ZMod D) = 1 := by simp [wheel]

lemma wheel_add (u v : ZMod D) : wheel (u+v) = wheel u * wheel v := by
  rw [wheel,map_add,AddCircle.toCircle_add,Circle.coe_mul]
  rfl

lemma unit_conj {z : ℂ} (h : ‖z‖ = 1) : z * conj z = 1 := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,h]
  simp

lemma orth_shift {α : Type} [AddCommGroup α] [Fintype α] (f g : α → ℂ)
    (hf : ∀ x y, f (x+y) = f x*f y) (hg : ∀ x y, g (x+y) = g x*g y)
    (hn : ∀ x, ‖g x‖ = 1) {v : α} (hd : f v ≠ g v) :
    (𝔼 x, f x * conj (g x)) = 0 := by
  let H := fun x => f x * conj (g x)
  have h : (𝔼 x, H x) = (𝔼 x, H x) * H v := by
    rw [expect_mul]
    symm
    refine Fintype.expect_equiv (Equiv.addRight v) (fun x => H x * H v) H
      (fun x => ?_)
    dsimp [H]
    rw [hf,hg,map_mul]
    ring
  have h₁ : H v ≠ 1 := by
    intro h'
    apply hd
    calc
      f v = (f v * conj (g v)) * g v := by
        rw [mul_assoc,mul_comm (conj _),unit_conj (hn _),mul_one]
      _ = g v := by change H v * _ = _; rw [h',one_mul]
  exact (mul_eq_zero.mp (show (𝔼 x, H x) * (1 - H v) = 0 by
    rw [mul_sub,mul_one,← h,sub_self])).resolve_right (sub_ne_zero.mpr h₁.symm)

lemma wheel_pow (u : ZMod D) (n : ℕ) : wheel u ^ n = wheel ((n:ZMod D) * u) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,ih, Nat.cast_succ,add_mul,one_mul,wheel_add]

lemma wheel_orth {m n : ℕ} (hm : m < D) (hn : n < D) (h : m ≠ n) :
    (𝔼 x : ZMod D, wheel x ^ m * conj (wheel x ^ n)) = 0 := by
  refine orth_shift (fun x => wheel x ^ m) (fun x => wheel x ^ n)
    (fun _ _ => by simp only [wheel_add,mul_pow]) (fun _ _ => by simp only [wheel_add,mul_pow])
    (fun _ => by simp) (v := 1) ?_
  dsimp only
  rw [wheel_pow,wheel_pow,mul_one,mul_one]
  intro he
  have hv := congrArg ZMod.val (wheel_inj he)
  simp only [ZMod.val_natCast,Nat.mod_eq_of_lt hm,Nat.mod_eq_of_lt hn] at hv
  exact h hv

end Dilation
