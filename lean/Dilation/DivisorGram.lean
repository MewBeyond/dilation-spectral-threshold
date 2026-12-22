import Dilation.Divisor

/-!
Sum over the multiples to estimate the truncated Gram matrix and identify which pairs
can be lost.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

def zetaBound (s : ℝ) := 1 + squareCost s
variable {s : ℝ} {N m n : ℕ}

lemma zetaBound_pos (hs : RangeOK s) : 0 < zetaBound s := add_pos zero_lt_one (squareCost_pos hs)

lemma decay_total (hs : RangeOK s) (S : Finset ℕ) (h : ∀ i ∈ S, 0 < i) :
    ∑ i ∈ S, decay (2*s) i ≤ zetaBound s := by
  classical
  rw [← sum_filter_add_sum_filter_not S (· = 1)]
  refine add_le_add ?_ (tail_decay hs.twice le_rfl (fun i hi => ?_))
  · rw [sum_filter]
    by_cases h : 1 ∈ S <;> simp [h,decay]
  · obtain ⟨hi,hi'⟩ := mem_filter.mp hi
    exact_mod_cast (show 1 < i by have := h i hi;omega)

lemma divWeight_total (hs : RangeOK s) (N : ℕ) (hm : 0 < m) :
    ∑ k : Idx N, divWeight (2*s) m k.val ≤ zetaBound s := by
  let S := univ.filter (fun k : Idx N => m ∣ k.val)
  let f := fun k : Idx N => k.val / m
  have hp (i : Idx N) (hi : i ∈ S) : 0 < f i :=
    Nat.div_pos (Nat.le_of_dvd (idx_pos i) (mem_filter.mp hi).2) hm
  have he (i : Idx N) (hi : i ∈ S) : m*f i = i.val := Nat.mul_div_cancel' (mem_filter.mp hi).2
  have hi : Set.InjOn f S := fun i h₁ j h₂ hh =>
    Subtype.ext ((he i h₁).symm.trans ((congrArg (m*·) hh).trans (he j h₂)))
  have H := decay_total hs (S.image f) (fun j hj => by
    obtain ⟨i,hu,rfl⟩ := mem_image.mp hj
    exact hp i hu)
  rw [sum_image hi] at H
  refine le_trans (le_of_eq ?_) H
  refine Eq.trans (sum_subset (subset_univ S) (fun i _ h => ?_)).symm ?_
  · have hh : ¬m ∣ i.val := fun hx => h (mem_filter.mpr ⟨mem_univ _,hx⟩)
    rw [divWeight,if_neg hh]
  · refine sum_congr rfl fun k hk => ?_
    exact (congrArg (divWeight (2*s) m) (he k hk)).symm.trans (divWeight_mul _ hm (hp k hk))

lemma divGram_upper (hs : RangeOK s) (N : ℕ) (hm : 0 < m) (hn : 0 < n) :
    divGram s N m n ≤ G s m n * zetaBound s := by
  unfold divGram
  simp_rw [divWeight_product _ hm hn, ← mul_sum]
  exact mul_le_mul_of_nonneg_left (divWeight_total hs N (Nat.lcm_pos hm hn)) (G_pos _ _ _).le

lemma divGram_gap (hs : RangeOK s) (hN : 0 < N) {L : ℝ}
    (hm : 0 < m) (hn : 0 < n) (hm' : log m ≤ L) (hn' : log n ≤ L) :
    G s m n ≤ divGram s N m n + exp (-2*s*(log N-L)) := by
  by_cases h : Nat.lcm m n ≤ N
  · exact le_add_of_le_of_nonneg (divGram_lower s hm hn h) (exp_pos _).le
  apply le_add_of_nonneg_of_le (divGram_nn _ _ _ _)
  rw [G_lcm s hm hn,exp_le_exp]
  have hv := log_le_log (Nat.cast_pos.mpr hN)
    (Nat.cast_le.mpr (le_of_not_ge h))
  nlinarith [hs.pos]

end Dilation
