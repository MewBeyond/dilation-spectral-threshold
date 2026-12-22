import Dilation.Model

/-!
Localize minimizers on a fixed compact interval, then absorb the cubic error at the
displaced price.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

/-- Fixed compact price interval in log coordinates. -/
def prices (s : ℝ) := Set.Icc (ell s-1) (ell s+1)

def trial (s t : ℝ) := ell s + shift s*t

variable {s : ℝ}

lemma centre_price (s : ℝ) : ell s ∈ prices s := by
  constructor <;> linarith

lemma model_cont (s : ℝ) : Continuous (fun p : ℝ × ℝ => model s p.1 p.2) := by
  unfold model mainTerm A₁ A₂ leadJ scaleJ pLin pQuad uMean
  fun_prop

@[fun_prop] lemma optimum_cont (s : ℝ) : Continuous (optimum s) := by
  unfold optimum;fun_prop

@[simp] lemma model_zero (s l : ℝ) : model s 0 l = mainTerm s l := by simp [model]
@[simp] lemma optimum_zero (s : ℝ) : optimum s 0 = C s := by simp [optimum]

lemma cubic_absorb {M D g d t : ℝ} (hm : 0 ≤ M) (hd : 0 < D) (ht : 0 < t)
    (hu : M*(|d|+t) ≤ D/8) :
    M*(|d|+t)^3 ≤ D/2*(d-g*t)^2 + M*(2*(|g|+1))^3*t^3 := by
  have hp : 0 < |g|+1 := by positivity
  rcases le_total (|d|+t) (2*(|g|+1)*t) with h|h
  · apply le_add_of_nonneg_of_le (by positivity)
    rw [mul_assoc,← mul_pow]
    gcongr
  · apply le_add_of_le_of_nonneg _ (by positivity)
    have h' := abs_sub_le d (g*t) 0
    rw [sub_zero,sub_zero,abs_mul,abs_of_pos ht] at h'
    have hx : (|d|+t)^2 ≤ 4*(d-g*t)^2 := by
      have he : |d|+t ≤ 2*|d-g*t| := by linarith
      have hv := pow_le_pow_left₀ (by positivity) he 2
      rw [mul_pow,sq_abs] at hv
      linarith
    nlinarith only [mul_le_mul_of_nonneg_right hu (sq_nonneg (|d|+t)),
      mul_le_mul_of_nonneg_left hx hd.le]

/-- The value expansion is used uniformly. No derivative of its error
is taken, even in a shrinking neighborhood of the optimum. -/
theorem model_min (hs : RangeOK s) :
    ∃ W > 0, ∀ᶠ t in 𝓝[>] (0:ℝ),
      (trial s t ∈ prices s ∧ model s t (trial s t) ≤ optimum s t + W*t^3) ∧
      ∀ l ∈ prices s, optimum s t - W*t^3 ≤ model s t l := by
  obtain ⟨M,hm,h⟩ := model_expansion hs
  let W := M*(2*(|shift s|+1))^3
  have hw : 0 < W := by unfold W;positivity
  refine ⟨W,hw,?_⟩
  have hlow : ∀ᶠ t in 𝓝 (0:ℝ), ∀ l ∈ prices s,
      0 < t → optimum s t - W*t^3 ≤ model s t l := by
    apply IsCompact.eventually_forall_of_forall_eventually
      (show IsCompact (prices s) from isCompact_Icc)
    intro l _
    rcases eq_or_ne l (ell s) with rfl | hn
    · let g := fun p : ℝ × ℝ => |p.2-ell s|+p.1
      have hg : Continuous g := by unfold g; fun_prop
      have ht : ∀ᶠ p in 𝓝 ((0:ℝ),ell s), g p < 1 :=
        hg.continuousAt.eventually_lt continuousAt_const (by simp [g])
      have hu : ∀ᶠ p in 𝓝 ((0:ℝ),ell s), M*g p < bend s/8 :=
        ((continuous_const (y := M)).mul hg).continuousAt.eventually_lt continuousAt_const
          (by simp only [g,sub_self,abs_zero,zero_add,mul_zero];exact div_pos (bend_pos hs) (by norm_num))
      filter_upwards [ht,hu] with p hp hu hp'
      have hh := (abs_le.mp (h (p.2-ell s) p.1 hp' hp.le)).1
      rw [add_sub_cancel] at hh
      have hv := cubic_absorb (g := shift s) hm.le (bend_pos hs) hp' hu.le
      unfold W
      linarith
    · have hc : Continuous (fun p : ℝ × ℝ => optimum s p.1 - W*p.1^3) := by fun_prop
      have hx := (hc.continuousAt (x := ((0:ℝ),l))).eventually_lt (model_cont s).continuousAt
        (by simpa using strict_main hs hn)
      exact hx.mono fun _ h _ => h.le
  have ht : ∀ᶠ t in 𝓝 (0:ℝ), |shift s*t| + t < 1 :=
    (by fun_prop : Continuous (fun t => |shift s*t| + t)).continuousAt.eventually_lt
      continuousAt_const (by simp)
  filter_upwards [hlow.filter_mono nhdsWithin_le_nhds,ht.filter_mono nhdsWithin_le_nhds,
    eventually_mem_nhdsWithin] with t hl hu ht'
  change 0 < t at ht'
  refine ⟨⟨?_,?_⟩,fun l hx => hl l hx ht'⟩
  · unfold prices trial
    constructor <;> linarith [le_abs_self (shift s*t),neg_le_abs (shift s*t)]
  · have hh := (abs_le.mp (h (shift s*t) t ht' hu.le)).2
    rw [sub_self,zero_pow (by norm_num : 2 ≠ 0),mul_zero,add_zero] at hh
    apply (sub_le_iff_le_add'.mp hh).trans
    apply add_le_add_left
    unfold W
    rw [mul_assoc M,← mul_pow]
    have : |shift s*t|+t ≤ 2*(|shift s|+1)*t := by
      rw [abs_mul,abs_of_pos ht']; nlinarith [abs_nonneg (shift s)]
    gcongr

end Dilation
