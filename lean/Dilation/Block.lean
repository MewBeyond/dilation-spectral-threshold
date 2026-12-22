import Dilation.KernelForm
import Dilation.Embed
import Dilation.Projection

/-!
Project a tensor onto positive integers above one under the log budget. The surviving
vector has mass at most one.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

/-- A finite nonnegative test vector on distinct indices bigger than one.
The norm may decrease under projection. -/
structure Block where
  I : Type
  [finiteI : Fintype I]
  idx : I → ℕ
  inj : Function.Injective idx
  large : ∀ i, 1 < idx i
  coeff : I → ℝ
  nn : ∀ i, 0 ≤ coeff i
  unit : mass coeff ≤ 1

attribute [instance] Block.finiteI

def Block.energy (V : Block) (s : ℝ) :=
  form (fun i j => G s (V.idx i) (V.idx j)) V.coeff

def Block.capped (V : Block) (L : ℝ) := ∀ i, log (V.idx i) ≤ L

def Block.based (V : Block) (P : Finset ℕ) := ∀ i, (V.idx i).primeFactors ⊆ P

lemma Block.pos (V : Block) (i : V.I) : 0 < V.idx i := Nat.zero_lt_of_lt (V.large i)

lemma Block.energy_nn (V : Block) (s : ℝ) : 0 ≤ V.energy s :=
  form_nn (fun _ _ => (G_pos s _ _).le) V.nn

lemma pad_keep {ι : Type*} (S : ι → Prop) [DecidablePred S] (x : ι → ℝ) :
    pad (fun i : Subtype S => i.val) (fun i => x i.val) = keep S x := by
  funext i
  by_cases h : S i
  · rw [keep, if_pos h]
    exact pad_apply Subtype.val_injective (fun i : Subtype S => x i.val) ⟨i,h⟩
  · rw [keep, if_neg h]
    exact pad_out _ _ _ (by rintro ⟨j,rfl⟩; exact h j.property)

variable {d : ℕ} {P : Finset ℕ} {s L : ℝ}

def windowOK (d : ℕ) (P : Finset ℕ) (L : ℝ) (a : Box P d) :=
  0 < log (value a) ∧ log (value a) ≤ L

open scoped Classical in
def makeBlock (h : Primes P) (L : ℝ) {v : P → Vec d} (hv : ∀ p, Ray (v p)) : Block where
  I := Subtype (windowOK d P L)
  idx i := value i.val
  inj := (h.value_inj d).comp Subtype.val_injective
  large i := by
    have hh : 1 < (value i.val : ℝ) :=
      by simpa only [Real.exp_zero,Real.exp_log (Nat.cast_pos.mpr (h.value_pos i.val))] using
        Real.exp_lt_exp.mpr (show 0 < log (value i.val) from i.property.1)
    exact_mod_cast hh
  coeff i := joint v i.val
  nn _ := prod_nonneg fun i _ => (hv i).nn _
  unit := by
    rw [← pad_mass (Subtype.val_injective (p:=windowOK d P L)), pad_keep]
    exact (mass_keep _ _).trans_eq (mass_joint hv)

variable {v : P → Vec d}

lemma makeBlock_capped (h : Primes P) (hv : ∀ p, Ray (v p)) :
    (makeBlock h L hv).capped L := fun i => i.property.2

lemma makeBlock_based (h : Primes P) (hv : ∀ p, Ray (v p)) :
    (makeBlock h L hv).based P := fun i => h.support i.val

open scoped Classical in
lemma makeBlock_eq (h : Primes P) (hv : ∀ p, Ray (v p)) (L s : ℝ) :
    (makeBlock h L hv).energy s =
      form (tensor (fun p : P => chain d (decay s p.val)))
        (keep (windowOK d P L) (joint v)) := by
  rw [← pad_keep, pad_form Subtype.val_injective]
  change form (fun i j : Subtype (windowOK d P L) => G s (value i.val) (value j.val))
    (fun i => joint v i.val) = _
  simp_rw [h.kernel]

def logMean (v : P → Vec d) := ∑ p : P, log p.val * cost (v p)
def profit (s : ℝ) (v : P → Vec d) := ∑ p : P, decay s p.val * step (v p)
def shiftBudget (s : ℝ) (P : Finset ℕ) (d : ℕ) :=
  ∑ p ∈ P, log p * (d * (2 * decay s p / (1 - decay s p)))
def varBudget (P : Finset ℕ) (d : ℕ) := ∑ p ∈ P, (log p * d)^2
def lossBudget (s : ℝ) (P : Finset ℕ) := 4 * ∑ p ∈ P, (decay s p)^2

open scoped Classical in
theorem block_retention (h : Primes P) (hs : 0 < s) (hv : ∀ p, Ray (v p))
    {r : ℝ} (hr : 0 < r) (hd : 4*r ≤ L)
    (hm : logMean v = L - 2*r)
    (hc : shiftBudget s P d ≤ r)
    {u : ℝ} (hσ : 2 * varBudget P d ≤ u*r^2) :
    (1-u) * jointPrice (fun p : P => decay s p.val) v ≤ (makeBlock h L hv).energy s := by
  let l (p : P) := log p.val
  let z (p : P) := decay s p.val
  have hl : ∀ i, 0 ≤ l i := fun i => log_natCast_nonneg _
  have hz : ∀ i, 0 ≤ z i := fun i => (decay_pos _ _).le
  have hz1 : ∀ i, z i < 1 := fun i => decay_lt_one hs
    (by exact_mod_cast (h _ i.property).one_lt)
  have H : |centre l z v - logMean v| ≤ r := by
    refine (centre_gap hv hz hz1 l hl).trans ?_
    unfold l z
    rw [sum_coe_sort P (fun p => log p * (d * (2 * decay s p / (1 - decay s p))))]
    exact hc
  unfold varBudget at hσ
  rw [← sum_coe_sort P (fun p => (log p * d)^2)] at hσ
  rw [makeBlock_eq]
  refine pair_projection hv hz hz1 l hl hr hσ (windowOK d P L) ?_
  intro a ha
  have hh : log (value a) = tax l a := h.log_value a
  unfold windowOK
  rw [hh]
  rw [abs_lt] at ha
  rw [abs_le] at H
  constructor <;> linarith

open scoped Classical in
theorem block_profit (h : Primes P) (hs : 0 < s) (hv : ∀ p, Ray (v p))
    {r : ℝ} (hr : 0 < r) (hd : 4*r ≤ L)
    (hm : logMean v = L - 2*r)
    (hc : shiftBudget s P d ≤ r)
    (hσ : 4 * varBudget P d ≤ r^2) :
    exp (profit s v - lossBudget s P - log 2) ≤ (makeBlock h L hv).energy s := by
  have hz (p : P) := (decay_pos s p.val).le
  have hz1 : ∀ p : P, decay s p.val < 1 := fun p => decay_lt_one hs
    (by exact_mod_cast (h _ p.property).one_lt)
  refine le_trans ?_ (block_retention h hs hv hr hd hm hc (u := 1/2) (by linarith))
  rw [exp_sub,exp_log (by norm_num : (0:ℝ)<2),show (1-(1:ℝ)/2) = 1/2 by norm_num,
    one_div,inv_mul_eq_div]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  rw [← le_log_iff_exp_le (price_pos hv hz hz1)]
  unfold lossBudget
  rw [← sum_coe_sort P (fun p => (decay s p)^2)]
  exact log_price hv hz hz1

end Dilation
