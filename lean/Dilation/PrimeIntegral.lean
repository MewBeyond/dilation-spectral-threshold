import Dilation.PrimeWindow

/-!
Transform the prime integral to the logarithmic scale and estimate its lower endpoint
error.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

variable {s e b z : ℝ}

lemma core_scaled (hb : 0 < b) (hz : 0 < b+z) (s l : ℝ) :
    core s (priceRate s b l) (exp (b+z)) * (1/log (exp (b+z))) * exp (b+z) =
    tau s b * logKernel s b l z := by
  rw [core,priceRate,decay,log_exp]
  have h₁ : exp l/(exp (s*b)*b)*(b+z)/exp (-s*(b+z)) =
      exp (l+s*z)*(1+z/b) := by
    rw [exp_add l,show -s*(b+z)=-(s*b+s*z) by ring,exp_neg,exp_add]
    field_simp
  rw [h₁,tau,logKernel,show -s*(b+z)=-(s*b+s*z) by ring,exp_neg,exp_add,
      sub_mul,sub_mul (1:ℝ),one_mul,one_mul,exp_sub,exp_sub,exp_add b]
  have := shift_positive hb hz
  field_simp

lemma core_integral (s l : ℝ) (he : Narrow e) (hb : 0 < b) :
    (∫ x in xLo e b..xHi e b, core s (priceRate s b l) x * (1/log x)) =
      tau s b * mainIntegral s e b l := by
  let f := fun z : ℝ => exp (b+z)
  let g := fun x : ℝ => core s (priceRate s b l) x * (1/log x)
  let a := -(e*b)
  let c := e*b
  have hs : Set.uIcc a c = band e b := Set.uIcc_of_le (he.endpoint hb)
  have hf : ∀ z ∈ Set.uIcc a c, HasDerivAt f (f z) z := fun z _ => by
    simpa [f] using ((hasDerivAt_id' z).const_add b).exp
  have ht : f '' Set.uIcc a c ⊆ Set.Ioi (1:ℝ) := by
    rintro _ ⟨z,hz,rfl⟩
    rw [hs] at hz
    exact one_lt_exp_iff.mpr (he.band_pos hb hz)
  have hg : ContinuousOn g (f '' Set.uIcc a c) :=
    ((core_cont s (priceRate_pos s l hb)).mul continuous_li_density).mono ht
  change (∫ x in xLo e b..xHi e b, g x) = _
  rw [show xLo e b = f a by unfold xLo f a;ring_nf,
      show xHi e b = f c by unfold xHi f c;ring_nf,
      ← intervalIntegral.integral_comp_mul_deriv' hf (by unfold f;fun_prop) hg,
      mainIntegral,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro z hz
  rw [hs] at hz
  exact core_scaled hb (he.band_pos hb hz) s l

lemma boundary_cost (hs : RangeOK s) (he : Narrow e) (hb : 0 < b) (ha : 2 ≤ xLo e b)
    (hl : Li (xLo e b) ≤ 2*(xLo e b/log (xLo e b))) (l : ℝ) :
    2*Li (xLo e b)*core s (priceRate s b l) (xLo e b) ≤ 16*tau s b := by
  have hp := core_le s (priceRate_pos s l hb).le (by linarith : 1 ≤ xLo e b)
  have hn := core_nn s (priceRate_pos s l hb).le (by linarith : 1 ≤ xLo e b)
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℝ) ≤ 2))
    hp hn (mul_nonneg (by norm_num) ((Li_pos ha).trans hl))).trans ?_
  unfold xLo decay tau
  rw [log_exp]
  have h₁ : exp ((1-e)*b) * exp (-s*((1-e)*b)) ≤ exp ((1-s)*b) := by
    rw [← exp_add,exp_le_exp]
    nlinarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr hs.upper.le) he.pos.le) hb.le]
  have := he.gap
  have := he.le
  field_simp
  rw [mul_comm b (1-s),mul_comm ((1-e)*b) s,← neg_mul]
  nlinarith only [h₁,mul_le_mul_of_nonneg_right he.le (exp_pos ((1-s)*b)).le,
    exp_pos ((1-s)*b)]

end Dilation
