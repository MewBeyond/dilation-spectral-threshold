import Dilation.Mirror
import Dilation.Overlap
import Dilation.Block

/-!
The divisor pool includes all least-common-multiple ratios and one. Its grouped squared
amplitude dominates the original test energy.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace Block

variable (V : Block) {s : ℝ} {P : Finset ℕ}

/-- All positive divisors of active indices, with 1 included just once. -/
def pool := insert 1 (univ.biUnion fun i => (V.idx i).divisors)

lemma pool_one : 1 ∈ V.pool := mem_insert_self ..

lemma pool_cases {m : ℕ} (h : m ∈ V.pool) : m = 1 ∨ ∃ i, m ∣ V.idx i := by
  simpa [pool,Nat.mem_divisors,(V.pos _).ne'] using h

lemma pool_pos {m : ℕ} (h : m ∈ V.pool) : 0 < m := by
  rcases V.pool_cases h with rfl|⟨i,hi⟩
  · exact one_pos
  · exact Nat.pos_of_dvd_of_pos hi (V.pos _)

lemma support (h : V.based P) (i : V.I) : Supported P (V.idx i) := ⟨V.pos i,h i⟩

lemma modes_supported (h : V.based P) {m : ℕ} (hm : m ∈ V.pool) : Supported P m := by
  rcases V.pool_cases hm with rfl|⟨i,hi⟩
  · exact ⟨one_pos,by simp⟩
  · exact (V.support h i).divisor hi

lemma pool_ratio (i j : V.I) : (V.idx i).lcm (V.idx j) / V.idx i ∈ V.pool := by
  apply mem_insert_of_mem
  refine mem_biUnion.mpr ⟨j,mem_univ _,Nat.mem_divisors.mpr ⟨?_,(V.pos j).ne'⟩⟩
  rw [← Nat.mul_dvd_mul_iff_left (V.pos i),Nat.mul_div_cancel' (Nat.dvd_lcm_left ..)]
  exact Nat.lcm_dvd_mul ..

abbrev Cells := V.I × V.pool
def rowN (p : V.Cells) := V.idx p.1
def colM (p : V.Cells) := p.2.val
def label (p : V.Cells) := V.rowN p * V.colM p
def amp (s : ℝ) (p : V.Cells) := V.coeff p.1 * decay s (V.colM p)
def load (s : ℝ) := testSum (V.amp s) (matchesAt V.label)

lemma amp_nn (s : ℝ) (p : V.Cells) : 0 ≤ V.amp s p :=
  mul_nonneg (V.nn _) (decay_pos ..).le

lemma label_supported (h : V.based P) (p : V.Cells) : Supported P (V.label p) :=
  (V.support h p.1).mul (V.modes_supported h p.2.property)

lemma cell_inj : Function.Injective (fun p => (V.rowN p,V.colM p)) :=
  fun _ _ h => Prod.ext (V.inj (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))

lemma cell_mass (hs : RangeOK s) : (∑ p, V.amp s p ^ 2) ≤ zetaBound s := by
  have hh := decay_total hs V.pool (fun _ h => V.pool_pos h)
  rw [← sum_attach] at hh
  rw [Fintype.sum_prod_type]
  simp only [amp,colM,mul_pow,decay_sq,← mul_sum,← sum_mul]
  exact (mul_le_mul_of_nonneg_left hh (mass_nonneg V.coeff)).trans
    (mul_le_of_le_one_left (zetaBound_pos hs).le V.unit)

lemma load_eq (s : ℝ) :
    V.load s = ∑ i, ∑ j, V.coeff i * V.coeff j * overlap s V.pool (V.idx i) (V.idx j) := by
  have ho (i j : V.I) : overlap s V.pool (V.idx i) (V.idx j) =
      ∑ m : V.pool, ∑ k : V.pool, if V.idx i*m.val = V.idx j*k.val
        then decay s m.val * decay s k.val else 0 := by
    rw [overlap,← sum_attach]
    exact sum_congr rfl fun m _ => (sum_attach _ _).symm
  rw [load,testSum,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  simp_rw [Fintype.sum_prod_type,ho]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  simp only [amp,rowN,colM,matchesAt,label]
  split <;> ring

lemma energy_le_load (s : ℝ) : V.energy s ≤ V.load s := by
  rw [V.load_eq,energy,form]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left
      (overlap_lower s (V.pos _) (V.pos _) (V.pool_ratio i j) (V.pool_ratio j i))
      (mul_nonneg (V.nn i) (V.nn j))

end Block

end Dilation
