import Dilation.Rankin

/-!
Choose the window narrow enough for a prescribed small power bound on its admissible
indices.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

variable {e b : ℝ}

lemma choose_narrow {δ : ℝ} (hd : 0 < δ) : ∃ e, Narrow e ∧ 3*e ≤ δ :=
  ⟨min (1/10) (δ/3),⟨lt_min (by norm_num) (by positivity),min_le_left _ _⟩,
    by linarith [min_le_right ((1:ℝ)/10) (δ/3)]⟩

lemma rankin_cost (he : Narrow e) :
    ∀ᶠ b in atTop, rowCost (2*e) * (∑ p ∈ primesTo (xHi e b), decay (2*e) p) ≤
      e*exp b := by
  have hp : 0 < 2*e := by linarith [he.pos]
  have hu : 2*e < 1 := by linarith [he.le]
  have hx : (1-2*e)*(1+e) < 1 := by nlinarith [he.pos]
  filter_upwards [he.xHi_top.eventually (eventually_ge_atTop 1),
    exp_compare hx (rowCost (2*e)/(1-2*e)/e) 0 0] with b hb h
  have hh := head_decay hp hu hb (S := primesTo (xHi e b)) (fun i hi =>
    ⟨(primesTo_ok _ _ hi).one_lt,((mem_to (xHi_pos e b).le).mp hi).1⟩)
  rw [xHi,log_exp,← mul_assoc] at hh
  refine (mul_le_mul_of_nonneg_left hh (rowCost_pos hp).le).trans ?_
  rw [pow_zero,mul_one,div_one,one_mul] at h
  have hv := mul_le_mul_of_nonneg_right h he.pos.le
  have := he.pos
  exact le_trans (le_of_eq (by field_simp)) (hv.trans_eq (mul_comm _ _))

def friable (X L : ℝ) (n : ℕ) : Prop :=
  0 < n ∧ n.primeFactors ⊆ primesTo X ∧ log n ≤ L

def scarce (e b : ℝ) : Prop :=
  ∀ {ι : Type} [Fintype ι] (f : ι → ℕ), Function.Injective f →
    ∀ L ≥ exp b, (∀ i, friable (xHi e b) L (f i)) →
      (Fintype.card ι : ℝ) ≤ exp (3*e*L)

theorem sparse_bound (he : Narrow e) : ∀ᶠ b in atTop, scarce e b := by
  filter_upwards [rankin_cost he] with b hb
  intro ι inst f hi L hl h
  have h₀ := he.pos
  refine ((primesTo_ok (xHi e b)).rankin (show 0 < 2*e by positivity)
    f hi (fun i => (h i).1) (fun i => (h i).2.1) (fun i => (h i).2.2)).trans ?_
  exact exp_le_exp.mpr (by nlinarith)

lemma Block.window_friable (V : Block) (hc : V.capped (exp b)) (hd : V.based (window e b)) :
    ∀ i, friable (xHi e b) (exp b) (V.idx i) := fun i =>
  ⟨V.pos i, fun _ hp => (mem_sdiff.mp (hd i hp)).1,hc i⟩

lemma Block.sparse (V : Block) (h : scarce e b)
    (hc : V.capped (exp b)) (hd : V.based (window e b)) :
    (Fintype.card V.I : ℝ) ≤ exp (3*e*exp b) :=
  h V.idx V.inj _ le_rfl (V.window_friable hc hd)

end Dilation
