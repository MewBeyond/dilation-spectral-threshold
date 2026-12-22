import Dilation.Rotation

/-!
Convert finite modulation orthogonality to pointwise and integrated second moments.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

open scoped ComplexConjugate

variable {ι Ω : Type} [Fintype ι] [Fintype Ω]

def synthC (w : ι → ℝ) (z : ι → ℂ) := ∑ a, (w a:ℂ) * z a

def testSum (w : ι → ℝ) (r : ι → ι → ℝ) := ∑ a, ∑ b, w a * w b * r a b

lemma synthC_expand (w : ι → ℝ) (z : ι → ℂ) :
    (↑(‖synthC w z‖^2) : ℂ) =
      ∑ a, ∑ b, ↑(w a) * ↑(w b) * (z a * conj (z b)) := by
  rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,synthC,map_sum,sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun b _ => by rw [map_mul,Complex.conj_ofReal];ring

lemma point_mean (w : ι → ℝ) (z : ι → Ω → ℂ) (r : ι → ι → ℝ)
    (h : ∀ a b, (𝔼 θ, z a θ * conj (z b θ)) = (r a b : ℂ)) :
    (𝔼 θ, ‖synthC w (fun a => z a θ)‖^2) = testSum w r := by
  apply Complex.ofReal_injective
  simp_rw [real_average,synthC_expand,expect_sum_comm,← mul_expect,h]
  simp [testSum]

lemma integral_mean (w : ι → ℝ) (z : ι → Ω → Torus → ℂ) (r : ι → ι → ℝ)
    (hc : ∀ a θ, Continuous (z a θ))
    (h : ∀ a b, (𝔼 θ, ∫ x, z a θ x * conj (z b θ x) ∂haar) = (r a b : ℂ)) :
    (𝔼 θ, ∫ x, ‖synthC w (fun a => z a θ x)‖^2 ∂haar) = testSum w r := by
  have hi (a b : ι) (θ : Ω) :
      Integrable (fun x => (↑(w a):ℂ) * w b * (z a θ x * conj (z b θ x))) haar :=
    int_cont (by fun_prop)
  have hj (a : ι) (θ : Ω) :
      Integrable (fun x => ∑ b, (↑(w a):ℂ) * w b * (z a θ x * conj (z b θ x))) haar :=
    integrable_finset_sum _ (fun b _ => hi a b θ)
  apply Complex.ofReal_injective
  simp_rw [real_average,← integral_complex_ofReal,synthC_expand,integral_finset_sum _
    (fun a _ => hj a _),integral_finset_sum _ (fun b _ => hi _ b _),integral_const_mul,
    expect_sum_comm,← mul_expect,h]
  simp [testSum]

end Dilation
