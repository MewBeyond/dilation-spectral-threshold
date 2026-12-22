import Dilation.Block
import Dilation.Mix

/-!
At an interior dual minimum one can find maximizing vectors on opposite sides of the
required cost.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

variable {d : ℕ} {P : Finset ℕ} {s t M : ℝ} {v : P → Vec d}

/-- The continuous dual objective for the finite product. -/
def dual (s : ℝ) (P : Finset ℕ) (d : ℕ) (M t : ℝ) : ℝ :=
  (∑ p ∈ P, decay s p * cap d (t*log p/decay s p)) + t*M

def score (s M t : ℝ) (v : P → Vec d) := profit s v + t*(M-logMean v)

lemma score_eq (s M t : ℝ) (v : P → Vec d) :
    score s M t v =
    (∑ p : P, decay s p.val * gain (t * log p.val / decay s p.val) (v p)) + t*M := by
  rw [score, profit, logMean, mul_sub, mul_sum, ← add_sub_assoc, add_sub_right_comm,
    ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun p _ => ?_
  unfold gain
  have := decay_pos s p.val
  field_simp

lemma score_le (s M : ℝ) (ht : 0 ≤ t) (hv : ∀ p, Ray (v p)) :
    score s M t v ≤ dual s P d M t := by
  rw [score_eq, dual, ← sum_coe_sort P (fun p => decay s p * cap d (t*log p/decay s p))]
  exact add_le_add_right (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (le_cap (hv i) (div_nonneg (mul_nonneg ht (log_natCast_nonneg _))
      (decay_pos _ _).le)) (decay_pos _ _).le) _

lemma dual_eq (s M : ℝ) (P : Finset ℕ) (d : ℕ) (ht : 0 ≤ t) :
    ∃ v : P → Vec d, (∀ p, Ray (v p)) ∧ dual s P d M t = score s M t v := by
  choose v hv he using fun p : P =>
    cap_attained d (div_nonneg (mul_nonneg ht (log_natCast_nonneg p.val))
      (decay_pos s p.val).le)
  refine ⟨v,hv,?_⟩
  rw [score_eq, dual, ← sum_coe_sort P (fun p => decay s p * cap d (t*log p/decay s p))]
  simp_rw [he]

lemma dual_cont (s : ℝ) (P : Finset ℕ) (d : ℕ) (M : ℝ) :
    ContinuousOn (dual s P d M) (Set.Ioi 0) := by
  refine ConvexOn.continuousOn isOpen_Ioi ?_
  refine ⟨convex_Ioi _, ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul]
  obtain ⟨v,hv,he⟩ := dual_eq s M P d (add_nonneg
    (mul_nonneg ha (Set.mem_Ioi.mp hx).le) (mul_nonneg hb (Set.mem_Ioi.mp hy).le))
  rw [he]
  refine le_trans ?_ (add_le_add
    (mul_le_mul_of_nonneg_left (score_le s M (Set.mem_Ioi.mp hx).le hv) ha)
    (mul_le_mul_of_nonneg_left (score_le s M (Set.mem_Ioi.mp hy).le hv) hb))
  unfold score
  nlinarith only [congrArg (· * profit s v) hab]

lemma logMean_nn (v : P → Vec d) : 0 ≤ logMean v :=
  sum_nonneg fun _ _ => mul_nonneg (log_natCast_nonneg _) (cost_nn _)

lemma logMean_le (hv : ∀ p, Ray (v p)) :
    logMean v ≤ ∑ p : P, log p.val * d := by
  refine sum_le_sum fun p _ => mul_le_mul_of_nonneg_left ?_ (log_natCast_nonneg _)
  simpa [(hv p).one] using cost_le (v p)

lemma balance (s M t A : ℝ) {u v : P → Vec d}
    (hu : ∀ p, Ray (u p)) (hv : ∀ p, Ray (v p))
    (h₁ : M ≤ logMean u) (h₂ : logMean v ≤ M)
    (h₃ : A ≤ score s M t u) (h₄ : A ≤ score s M t v) :
    ∃ w : P → Vec d, (∀ p, Ray (w p)) ∧ logMean w = M ∧ A ≤ profit s w := by
  rcases h₁.eq_or_lt with rfl | h₁
  · exact ⟨u,hu,rfl,by simpa [score] using h₃⟩
  let a := (M-logMean v)/(logMean u-logMean v)
  have hp := sub_pos.mpr (h₂.trans_lt h₁)
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr h₂) hp.le
  have hb : a ≤ 1 := (div_le_one hp).mpr (by linarith)
  have he : a * logMean u + (1-a) * logMean v = M := by
    nlinarith only [div_mul_cancel₀ (M-logMean v) hp.ne']
  let w (p : P) := mix a (u p) (v p)
  refine ⟨w,fun p => mix_ray ha hb (hu p) (hv p),?_,?_⟩
  · rw [← he]
    unfold logMean w
    rw [mul_sum,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun p _ => by rw [mix_cost ha hb]; ring
  · calc
      A ≤ a * profit s u + (1-a) * profit s v := by
        unfold score at h₃ h₄
        nlinarith only [mul_le_mul_of_nonneg_left h₃ ha,
          mul_le_mul_of_nonneg_left h₄ (sub_nonneg.mpr hb), congrArg (t*·) he]
      _ ≤ profit s w := by
        unfold profit w
        rw [mul_sum,mul_sum,← sum_add_distrib]
        exact sum_le_sum fun p _ => by
          rw [mul_left_comm a,mul_left_comm (1-a), ← mul_add]
          exact mul_le_mul_of_nonneg_left (mix_step ha hb _ _) (decay_pos _ _).le

lemma dual_min {lo hi mid : ℝ} (h0 : 0 < lo) (ha : lo < mid) (hb : mid < hi)
    (h₁ : dual s P d M mid < dual s P d M lo)
    (h₂ : dual s P d M mid < dual s P d M hi) :
    ∃ t ∈ Set.Ioo lo hi, IsMinOn (dual s P d M) (Set.Icc lo hi) t := by
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr (ha.trans hb).le)
    ((dual_cont s P d M).mono (fun _ hx => h0.trans_le hx.1))
  have h : dual s P d M t ≤ dual s P d M mid := hm (show mid ∈ Set.Icc lo hi from ⟨ha.le,hb.le⟩)
  exact ⟨t, ⟨ht.1.lt_of_ne (by rintro rfl; linarith),ht.2.lt_of_ne (by rintro rfl; linarith)⟩,hm⟩

end Dilation
