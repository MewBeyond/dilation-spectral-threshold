import Dilation.Counting

/-!
Match the ordered list with the characteristic polynomial and express the count by a
power with a vanishing error.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

lemma size_idx (N : ℕ) : Fintype.card (Idx N) = N := by
  simp [Idx,segment,Nat.card_Icc]

def position (N : ℕ) : Idx N ≃ Fin N :=
  (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Idx N)))).symm.trans
    (Fin.castOrderIso (size_idx N)).toEquiv

/-- The paper list in decreasing order, with position zero denoting the first place. -/
def ordered (s : ℝ) (N : ℕ) (i : Fin N) :=
  (matrix_symm s N).eigenvalues₀ ((Fin.castOrderIso (size_idx N)).symm i)

variable {s : ℝ} {N : ℕ}

lemma eigen_ordered (s : ℝ) (i : Idx N) :
    eigen s N i = ordered s N (position N i) := by
  unfold eigen ordered Matrix.IsHermitian.eigenvalues position
  simp

theorem ordered_decreasing (s : ℝ) (N : ℕ) : Antitone (ordered s N) :=
  (matrix_symm s N).eigenvalues₀_antitone.comp_monotone (Fin.castOrderIso (size_idx N)).symm.monotone

theorem ordered_positive (hs : RangeOK s) (i : Fin N) : 0 < ordered s N i := by
  obtain ⟨j,rfl⟩ := (position N).surjective i
  rw [←eigen_ordered]
  exact eigen_pos hs.pos j

theorem matrix_definite (hs : RangeOK s) (N : ℕ) : (matrix s N).PosDef :=
  (matrix_symm s N).posDef_iff_eigenvalues_pos.mpr (eigen_pos hs.pos)

theorem ordered_charpoly (s : ℝ) (N : ℕ) :
    (matrix s N).charpoly = ∏ i : Fin N, (Polynomial.X - Polynomial.C (ordered s N i)) := by
  rw [(matrix_symm s N).charpoly_eq,←(position N).prod_comp]
  exact prod_congr rfl fun i _ => by
    simp only [RCLike.ofReal_real_eq_id,id_eq,←eigen_ordered];rfl

lemma ordered_top (s : ℝ) (hN : 0 < N) :
    edge s N = ordered s N ⟨0,hN⟩ := by
  letI := seg_nonempty hN
  obtain ⟨i,hi⟩ := top_attained (matrix_symm s N)
  change eigen s N i = edge s N at hi
  rw [eigen_ordered] at hi
  apply le_antisymm
  · rw [←hi]
    exact ordered_decreasing s N (Nat.zero_le _)
  · obtain ⟨j,e⟩ := (position N).surjective ⟨0,hN⟩
    rw [←e,←eigen_ordered]
    exact top_ge (matrix_symm s N) j

def levelCount (s u : ℝ) (N : ℕ) :=
  #{i : Fin N | u * T s N ≤ log (ordered s N i)}

lemma levelCount_eq (hs : RangeOK s) (u : ℝ) (N : ℕ) :
    levelCount s u N = countAt s N (u * T s N) := by
  rw [levelCount,eigen_count hs.pos,card_filter,card_filter,←(position N).sum_comp]
  exact sum_congr rfl fun i _ => by rw [eigen_ordered]

/-- The exponential notation for the multiplicity, with an actual vanishing error. -/
theorem count_power {u : ℝ} (hs : RangeOK s) (h : PNT) (hu : 0 < u) (hl : u < C s) :
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
      ∀ᶠ N in atTop, (levelCount s u N : ℝ) =
        (N:ℝ)^(1-(u/C s)^(1/(1-s))+δ N) := by
  let a := 1-depth s u
  refine ⟨fun N => log (countAt s N (u*T s N)) / log N - a,?_,?_⟩
  · simpa [a] using (count_limit hs h hu hl).sub_const a
  filter_upwards [count_positive hs h hu hl,eventually_gt_atTop 1] with N he hn
  have hx : (1:ℝ) < N := by exact_mod_cast hn
  have hp := zero_lt_one.trans hx
  have hlog := log_pos hx
  rw [levelCount_eq hs, rpow_def_of_pos hp]
  change _ = exp (log N * (a + (_ - a)))
  rw [add_sub_cancel, mul_div_cancel₀ _ hlog.ne',exp_log (by positivity)]

lemma standard_pi (x : ℝ) : primePi x = (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
  unfold Nat.primeCounting Nat.primeCounting'
  rw [Nat.count_eq_card_filter_range]
  rfl

end Dilation
