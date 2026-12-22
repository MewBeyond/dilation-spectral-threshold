import Dilation.Dyadic
import Dilation.Gap

/-!
Universal convergence under the strict and the favorable critical budgets.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

variable {s K : ℝ} {a : ℕ → ℝ} {f : Torus → ℝ}

lemma control_summable (hs : RangeOK s) (hK : 0 < K) (h : Saving s K)
    (hf : Admissible s f) (ha : Budget s K a) :
    Summable fun j => ‖vec (majorant f a j)‖ := by
  obtain ⟨Z,hZ,hg⟩ := gram_bound hs hf
  let Y := ∑' n, charge s K a n
  have hy : 0 ≤ Y := tsum_nonneg (fun _ => charge_nn ..)
  have hh : Summable (fun j : ℕ => 1 / ((j+1:ℕ) : ℝ)^3) :=
    (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide))
  refine Summable.of_norm_bounded_eventually (hh.mul_left (√(Z * Y))) ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [ha.dyadic hs hK h] with j hj
  rw [norm_norm,Nat.cast_add,Nat.cast_one,← mul_div_assoc,mul_one]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [div_pow,Real.sq_sqrt (by positivity),vec_norm (f := majorant f a j)
    (control_sq hf.1 a j (by positivity)),le_div_iff₀ (by positivity)]
  have hc := GramBound.maximal (f := f) hg hZ.le hf.1 (edge_pos hs.pos
    (by positivity : 0 < 2^(j+1))).le a j (by positivity : 0 < 2^j) (by rw [pow_succ];omega)
  rw [show 2^j + 2^j = (2:ℕ)^(j+1) by rw [pow_succ];omega] at hc
  refine (mul_le_mul_of_nonneg_right hc (sq_nonneg _)).trans ?_
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hj hZ.le)

theorem universal_strict (hs : RangeOK s) (h : PNT) (hK : C s < K)
    (hf : Admissible s f) (ha : Budget s K a) : Converges f a :=
  global_convergence hf.1 (control_summable hs ((C_pos hs).trans hK) (strict_saving hs h hK) hf ha)

theorem universal_critical (hs : RangeOK s) (h : QuantPNT) (hs₀ : s < s₀)
    (hf : Admissible s f) (ha : Budget s (C s) a) : Converges f a :=
  global_convergence hf.1 (control_summable hs (C_pos hs) (critical_saving hs h hs₀) hf ha)

end Dilation
