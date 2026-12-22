import Dilation.Active

/-!
A finite period larger than every compared integer rules out modular aliasing for all
the moment computations.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace Block

variable (V : Block)

/-- A deterministic common order for the phase tests. -/
def height := 1 + ∑ i, V.idx i

def period := V.height^4

lemma height_pos : 0 < V.height := Nat.add_pos_left one_pos _

instance period_nonzero : NeZero V.period := ⟨(pow_pos V.height_pos 4).ne'⟩

lemma row_le (p : V.Cells) : V.rowN p ≤ V.height :=
  (single_le_sum (f := V.idx) (fun _ _ => Nat.zero_le _) (mem_univ p.1)).trans
    (Nat.le_add_left _ _)

lemma col_le (p : V.Cells) : V.colM p ≤ V.height := by
  rcases V.pool_cases p.2.property with h|⟨i,hi⟩
  · exact h.trans_le V.height_pos
  · exact (Nat.le_of_dvd (V.pos _) hi).trans (V.row_le (i,p.2))

lemma label_le (p : V.Cells) : V.label p ≤ V.height^2 := by
  rw [sq]
  exact Nat.mul_le_mul (V.row_le _) (V.col_le _)

lemma pair_le (p q : V.Cells) : V.label p * V.label q ≤ V.period := by
  rw [period,show (4:ℕ) = 2+2 by decide,pow_add]
  exact Nat.mul_le_mul (V.label_le _) (V.label_le _)

lemma single_le (p : V.Cells) : V.label p ≤ V.period :=
  (V.label_le p).trans (Nat.pow_le_pow_right V.height_pos (by decide : 2 ≤ 4))

lemma mirror_le (p q : V.Cells) : V.colM p * V.rowN q ≤ V.period := by
  refine (Nat.mul_le_mul (V.col_le p) (V.row_le q)).trans ?_
  rw [← sq]
  exact Nat.pow_le_pow_right V.height_pos (by decide : 2 ≤ 4)

abbrev Code (P : Finset ℕ) := Assign P V.period
abbrev Menu (P : Finset ℕ) := V.Code P × Spin

variable {P : Finset ℕ} {s : ℝ}

def primary (s : ℝ) (χ : V.Code P) := mainP (V.amp s) V.label χ
def mirror (s : ℝ) (χ : V.Code P) := mirrorQ (V.amp s) V.rowN V.colM χ
def mirrorLoss (s : ℝ) (χ : V.Code P) := ∫ x, ‖V.mirror s χ x‖^2 ∂haar

lemma primary_cont (s : ℝ) (χ : V.Code P) : Continuous (V.primary s χ) := main_cont ..
lemma mirror_continuous (s : ℝ) (χ : V.Code P) : Continuous (V.mirror s χ) := mirror_cont ..

lemma primary_second (s : ℝ) (h : V.based P) (x : Torus) :
    (𝔼 χ : V.Code P, ‖V.primary s χ x‖^2) = V.load s :=
  main_second _ (V.label_supported h) V.single_le x

lemma primary_fourth (s : ℝ) (h : V.based P) :
    (𝔼 χ : V.Code P, ∫ x, ‖V.primary s χ x‖^4 ∂haar) ≤ 2*(V.load s)^2 :=
  main_fourth_le (V.amp_nn _) (V.label_supported h) V.pair_le

lemma mirror_small (hs : RangeOK s) (h : V.based P) :
    (𝔼 χ : V.Code P, V.mirrorLoss s χ) ≤ zetaBound s :=
  (mirror_exact (V.amp s) (fun i => V.support h i.1)
    (fun i => V.modes_supported h i.2.property) V.mirror_le V.cell_inj).trans_le (V.cell_mass hs)

end Block

end Dilation
