import Dilation.Endpoint

/-!
Nonnegative coefficients in the fixed cosine system dominate the tailored example in
norm.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

variable {s K : ℝ} {f g : Torus → ℝ} {a : ℕ → ℝ}

lemma Budget.absolute (ha : Budget s K a) : Budget s K (fun i => |a i|) := by
  unfold Budget charge at *
  simpa only [sq_abs] using ha

lemma majorized_series (hs : RangeOK s) (hf : Admissible s f) (hg : IsCosine s g)
    (a : ℕ → ℝ) : ∃ Z > 0, ∀ N, power (series f a N) ≤
      Z * power (series g (fun i => |a i|) N) := by
  obtain ⟨Z,hZ,h⟩ := gram_bound hs hf
  refine ⟨Z,hZ,fun N => ?_⟩
  rw [series,series,chunk_eq,chunk_eq,combo_power hg.1 (fun i : Idx N => idx_pos i)]
  refine (GramBound.test h hf.1 (fun i : Idx N => idx_pos i) _).trans
    (mul_le_mul_of_nonneg_left ?_ hZ.le)
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
    (hg.corr_lower (idx_pos i) (idx_pos j)) (by positivity)

theorem cosine_comparison (hs : RangeOK s) (hf : Admissible s f) (hg : IsCosine s g)
    (hu : UnboundedL2 f a) : UnboundedL2 g (fun i => |a i|) := by
  obtain ⟨Z,hZ,h⟩ := majorized_series hs hf hg a
  intro M
  by_contra! hm
  obtain ⟨N,hN⟩ := hu (√(Z*M^2))
  have hh := h N
  rw [← vec_norm (series_sq hf.1 _ _),← vec_norm (series_sq hg.1 _ _)] at hh
  have h' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hm N) 2) hZ.le
  exact hN.not_ge (le_sqrt_of_sq_le (hh.trans h'))

theorem cosine_critical (hs : RangeOK s) (h : QuantPNT) (hs₀ : s₀ ≤ s) :
    ∃ a, Budget s (C s) a ∧ (∀ n, 0 ≤ a n) ∧ ∀ g, IsCosine s g → UnboundedL2 g a := by
  obtain ⟨f,a,hf,ha,hu⟩ := adaptive_critical hs h hs₀
  exact ⟨fun n => |a n|,ha.absolute,fun _ => abs_nonneg _,
    fun _ hg => cosine_comparison hs hf hg hu.1⟩

end Dilation
