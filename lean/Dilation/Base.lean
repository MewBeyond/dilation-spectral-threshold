import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.NumberTheory.PrimeCounting

/-!
Global notation for the open parameter range, squared mass and a real quadratic form.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

/-- Every limit keeps this exponent fixed. -/
structure RangeOK (s : ℝ) : Prop where
  lower : 1 / 2 < s
  upper : s < 1

variable {s : ℝ}

lemma RangeOK.pos (h : RangeOK s) : 0 < s := lt_trans (by norm_num) h.lower

lemma RangeOK.twice (h : RangeOK s) : 1 < 2 * s := by linarith [h.lower]

/-- The square of the unweighted Euclidean norm. -/
def mass {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℝ := ∑ i, x i ^ 2

def form {ι : Type*} [Fintype ι] (A : ι → ι → ℝ) (x : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, x i * x j * A i j

lemma mass_nonneg {ι : Type*} [Fintype ι] (x : ι → ℝ) : 0 ≤ mass x :=
  sum_nonneg fun _ _ => sq_nonneg _

lemma mass_eq_zero {ι : Type*} [Fintype ι] {x : ι → ℝ} : mass x = 0 ↔ x = 0 := by
  simp [mass, sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (x i)), funext_iff]

lemma form_scale {ι : Type*} [Fintype ι] (A : ι → ι → ℝ) (x : ι → ℝ) (t : ℝ) :
    form A (fun i => t * x i) = t^2 * form A x := by
  unfold form
  simp only [mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

lemma mass_scale {ι : Type*} [Fintype ι] (x : ι → ℝ) (t : ℝ) :
    mass (fun i => t * x i) = t^2 * mass x := by simp [mass,mul_pow,mul_sum]

end Dilation
