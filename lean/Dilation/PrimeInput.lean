import Dilation.LogIntegral
import Dilation.Spectrum

/-!
The only two prime-distribution inputs. Each gives a relative comparison with the
logarithmic integral at the required precision.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

def primesTo (x : ℝ) := primes ⌊x⌋₊
def primePi (x : ℝ) : ℝ := (primesTo x).card

/-- Classical prime number theorem. -/
def PNT : Prop := Tendsto (fun x => primePi x * log x / x) atTop (𝓝 1)

/-- Classical zero-free region form, with Li integrated from 2. -/
def QuantPNT : Prop := ∃ c > 0, ∃ D > 0, ∀ᶠ x : ℝ in atTop,
  |primePi x - Li x| ≤ D*x*exp (-c*√(log x))

def Precision (n : ℕ) : Prop := ∀ δ > 0, ∀ᶠ x : ℝ in atTop,
  |primePi x - Li x| * (log x)^n ≤ δ*Li x

variable {δ : ℝ}

lemma Li_bounds : ∀ᶠ x in atTop, (x/log x) ≤ 2*Li x ∧ Li x ≤ 2*(x/log x) := by
  filter_upwards [Li_relative (by norm_num : (0:ℝ) < 1/2)]
    with x h
  rw [abs_le] at h
  constructor <;> linarith

lemma PNT.relative (h : PNT) (hd : 0 < δ) :
    ∀ᶠ x in atTop, |primePi x - x/log x| ≤ δ*(x/log x) := by
  filter_upwards [Metric.tendsto_nhds.mp h δ hd, eventually_gt_atTop 1] with x he hx
  rw [Real.dist_eq] at he
  have hp := zero_lt_one.trans hx
  have hl := log_pos hx
  have hh := mul_le_mul_of_nonneg_right he.le (div_pos hp hl).le
  rw [← abs_of_pos (div_pos hp hl),← abs_mul] at hh
  rw [show (primePi x * log x / x - 1) * (x/log x) = primePi x - x/log x by field_simp,
    abs_of_pos (div_pos hp hl)] at hh
  exact hh

lemma PNT.precision (h : PNT) : Precision 0 := by
  intro δ hd
  have hp : 0 < δ/4 := by positivity
  filter_upwards [h.relative hp, Li_relative hp, Li_bounds] with x h₁ h₂ h₃
  rw [pow_zero,mul_one]
  rw [abs_sub_comm] at h₂
  nlinarith [abs_sub_le (primePi x) (x/log x) (Li x),h₃.1]

lemma QuantPNT.precision (h : QuantPNT) (n : ℕ) : Precision n := by
  obtain ⟨c,hc,D,hD,h⟩ := h
  intro δ hd
  filter_upwards [h,Li_bounds,eventually_gt_atTop 1,
    tendsto_log_atTop.eventually (exp_sqrt_wins hc (n+1) (2*D/δ))] with x hx hl ht hy
  have hp := zero_lt_one.trans ht
  have hg := log_pos ht
  refine (mul_le_mul_of_nonneg_right hx (pow_nonneg hg.le _)).trans ?_
  rw [neg_mul,exp_neg]
  apply le_trans _ (show δ/2*(x/log x) ≤ δ*Li x by nlinarith [hl.1])
  rw [pow_succ] at hy
  field_simp at hy ⊢
  nlinarith only [hy]

end Dilation
