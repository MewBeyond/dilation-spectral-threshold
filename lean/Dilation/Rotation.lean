import Dilation.Wheel

/-!
Averaging over eighth roots of unity controls the real part of a complex amplitude
through degree four.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

open scoped ComplexConjugate

abbrev Spin := ZMod 8

lemma real_average {ι : Type} [Fintype ι] (f : ι → ℝ) :
    (↑(𝔼 i, f i) : ℂ) = 𝔼 i, (f i:ℂ) := by
  simp [expect_eq_sum_div_card]

lemma conj_average {ι : Type} [Fintype ι] (f : ι → ℂ) :
    conj (𝔼 i, f i) = 𝔼 i, conj (f i) := by simp [expect_eq_sum_div_card]

lemma spin_zero (z : ℂ) {m : ℕ} (hm : m < 8) (hm' : m ≠ 0) :
    (𝔼 u : Spin, (wheel u*z)^m) = 0 := by
  have ht := wheel_orth hm (by decide : 0 < 8) hm'
  simp only [pow_zero,map_one,mul_one] at ht
  simp_rw [mul_pow,← expect_mul,ht,zero_mul]

lemma spin_mod (z : ℂ) (u : Spin) :
    (wheel u*z) * conj (wheel u*z) = ↑(‖z‖ ^ 2) := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_mul,wheel_norm,one_mul]

lemma spin_two (z : ℂ) :
    (𝔼 u : Spin, ((wheel u*z).re)^2) = ‖z‖ ^ 2 / 2 := by
  have h (u : Spin) : (↑(((wheel u*z).re)^2) : ℂ) =
      ((wheel u*z)^2 + conj ((wheel u*z)^2) + 2*(↑(‖z‖^2) : ℂ))/4 := by
    rw [← spin_mod z u, map_pow, Complex.ofReal_pow]
    have he := Complex.add_conj (wheel u*z)
    push_cast at he
    linear_combination -(↑(wheel u*z).re/2 + ((wheel u*z) + conj (wheel u*z))/4) * he
  apply Complex.ofReal_injective
  simp_rw [real_average,h]
  rw [← expect_div,expect_add_distrib,expect_add_distrib,← conj_average,
    spin_zero z (by decide : 2 < 8) (by decide),expect_const univ_nonempty]
  push_cast
  simp only [map_zero]
  ring

lemma spin_four (z : ℂ) :
    (𝔼 u : Spin, ((wheel u*z).re)^4) = 3 * ‖z‖ ^ 4 / 8 := by
  have h (u : Spin) : (↑(((wheel u*z).re)^4) : ℂ) =
      ((wheel u*z)^4 + conj ((wheel u*z)^4) +
       4*(↑(‖z‖^2):ℂ) * ((wheel u*z)^2 + conj ((wheel u*z)^2)) +
       6*(↑(‖z‖^2):ℂ)^2)/16 := by
    rw [← spin_mod z u, map_pow,map_pow,Complex.ofReal_pow]
    have he := Complex.add_conj (wheel u*z)
    push_cast at he
    have hh := congrArg (fun x : ℂ => x^4) he
    dsimp only at hh
    linear_combination -1/16 * hh
  apply Complex.ofReal_injective
  simp_rw [real_average,h]
  rw [← expect_div,expect_add_distrib,expect_add_distrib,expect_add_distrib,← conj_average,
    ← mul_expect,expect_add_distrib,← conj_average,
    spin_zero z (by decide : 2 < 8) (by decide),spin_zero z (by decide : 4 < 8) (by decide),
    expect_const univ_nonempty]
  push_cast
  simp only [map_zero]
  ring

end Dilation
