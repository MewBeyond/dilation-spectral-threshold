import Dilation.Join

/-!
Boundedness would force normalized differences to vanish. Even boundedness in norm would
imply almost everywhere decay on these blocks.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

def UnboundedL2 (f : Torus → ℝ) (a : ℕ → ℝ) :=
  ∀ M : ℝ, ∃ N : ℕ, M < ‖vec (series f a N)‖

def UnboundedBoth (f : Torus → ℝ) (a : ℕ → ℝ) :=
  UnboundedL2 f a ∧ ∀ᵐ x ∂haar, ∀ M : ℝ, ∃ N : ℕ, M < |series f a N x|

variable {V : ℕ → Lot} {R : ℕ → Residue} {f : Torus → ℝ}

lemma little_norm {g : Torus → ℝ} (h : Square g) {j : ℕ} (he : power g ≤ smallFee j) :
    ‖vec g‖ ≤ (1/4:ℝ)^j := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [vec_norm h,← pow_mul, mul_comm j,pow_mul]
  exact he.trans_eq (by rw [smallFee];norm_num)

lemma actual_hits (hf : Square f)
    (he : ∀ j, power (fun x => (V j).actual f x - (V j).proxy x) ≤ smallFee j)
    (hg : ∀ j, (R j).size^2 / 2048 ≤ (R j).gain (V j).proxy)
    (hr : ∀ j, R (j+1) = (R j).after (V j).cont) :
    ∀ᵐ x ∂haar, ¬ Tendsto (fun j => (V j).actual f x) atTop (𝓝 0) := by
  let g := fun j x => (V j).actual f x - (V j).proxy x
  have hh (j) : Square (g j) :=
    (combo_sq hf (V j).pos (V j).amp).sub (sq_cont (V j).cont)
  have hm : Summable fun j => ‖vec (g j)‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => little_norm (hh j) (he j))
      (summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/4) (by norm_num))
  filter_upwards [infinite_hits (fun j => (V j).cont) hg hr,ae_vanish hh hm] with x hx hy
  intro ht
  exact hx (by simpa [g] using ht.sub hy)

lemma Ordered.unbounded (ho : Ordered V) (hf : Square f)
    (h : ∀ᵐ x ∂haar, ¬ Tendsto (fun j => (V j).actual f x) atTop (𝓝 0)) :
    UnboundedBoth f (joined V) := by
  have hh : Summable (fun j : ℕ => (1/2:ℝ)^j) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  constructor
  · intro M
    by_contra! hm
    have ht : Summable fun j => ‖vec ((V j).actual f)‖ := by
      refine (hh.mul_left (M+M)).of_nonneg_of_le (fun _ => norm_nonneg _) fun j => ?_
      have h₁ := (norm_sub_le (vec (series f (joined V) (V j).hi))
        (vec (series f (joined V) (V j).lo))).trans (add_le_add (hm _) (hm _))
      rw [ho.norm_diff j hf,norm_smul,Real.norm_of_nonneg (by positivity)] at h₁
      rw [div_pow,one_pow,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),mul_comm]
      exact h₁
    have hs (j) : Square ((V j).actual f) := combo_sq hf (V j).pos _
    obtain ⟨x,hx,hy⟩ := (h.and (ae_vanish hs ht)).exists
    exact hx hy
  · filter_upwards [h] with x hx
    intro M
    by_contra! hm
    apply hx
    suffices Summable (fun j => (V j).actual f x) from this.tendsto_atTop_zero
    refine (hh.mul_left (M+M)).of_norm_bounded fun j => ?_
    have h₁ := (abs_sub (series f (joined V) (V j).hi x)
      (series f (joined V) (V j).lo x)).trans (add_le_add (hm _) (hm _))
    rw [ho.diff j,abs_mul,abs_of_pos (by positivity)] at h₁
    rw [Real.norm_eq_abs,div_pow,one_pow,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),mul_comm]
    exact h₁

end Dilation
