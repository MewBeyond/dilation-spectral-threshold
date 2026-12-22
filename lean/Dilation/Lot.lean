import Dilation.Hits
import Dilation.Weight
import Dilation.Cosine

/-!
Specify a finite block, a polynomial proxy and the error required of every compatible
completion of the Fourier assignments.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

inductive Rule
  | cosine
  | adaptive

/-- A finite generation. Both the coefficient indices and the new
prime support lie in the open-closed interval from lo to hi. -/
structure Lot where
  lo : ℕ
  hi : ℕ
  lt : lo < hi
  I : Type
  [fin : Fintype I]
  idx : I → ℕ
  inj : Function.Injective idx
  loc : ∀ i, idx i ∈ Ioc lo hi
  amp : I → ℝ
  proxy : Torus → ℝ
  cont : Continuous proxy
  modes : Finset ℕ
  freq : ℕ → ℂ

attribute [instance] Lot.fin

namespace Lot

variable (U : Lot)

lemma pos (i : U.I) : 0 < U.idx i := Nat.zero_lt_of_lt (mem_Ioc.mp (U.loc i)).1

def actual (f : Torus → ℝ) := combo f U.idx U.amp
def fee (s K : ℝ) := ∑ i, U.amp i ^ 2 * exp (K * T s (U.idx i))

/-- The shared mode 1 gets the same coefficient on every script. -/
def Coherent (s : ℝ) : Prop :=
  1 ∈ U.modes ∧ U.freq 1 = 1 ∧ ∀ m ∈ U.modes, 0 < m ∧
    ‖U.freq m‖ ≤ 1 * decay s m ∧ m.primeFactors ⊆ Ioc U.lo U.hi

def Compatible (s : ℝ) (c : ℕ → ℂ) : Prop :=
  Envelope s 1 c ∧ (∀ m ∈ U.modes, c m = U.freq m) ∧
    ∀ m : ℕ, 0 < m → m ∉ U.modes → c m ≠ 0 → ∀ i, m.Coprime (U.idx i)

def Accept (s η : ℝ) (r : Rule) : Prop :=
  match r with
  | .cosine => ∀ f, IsCosine s f → power (fun x => U.actual f x - U.proxy x) ≤ η
  | .adaptive => U.Coherent s ∧ (∀ i, (U.idx i).primeFactors ⊆ Ioc U.lo U.hi) ∧
      ∀ c f, U.Compatible s c → Synth c f → power (fun x => U.actual f x - U.proxy x) ≤ η

def Meets (s K η : ℝ) (r : Rule) (R : Residue) (lo : ℕ) :=
  U.lo = lo ∧ U.fee s K ≤ η ∧ R.size^2 / 2048 ≤ R.gain U.proxy ∧ U.Accept s η r

end Lot

def Feasible (s K : ℝ) (r : Rule) := ∀ (R : Residue) (lo : ℕ) (η : ℝ),
  0 < η → ∃ U : Lot, U.Meets s K η r R lo

def Ordered (V : ℕ → Lot) := ∀ j, (V j).hi = (V (j+1)).lo

variable {V : ℕ → Lot} {i j : ℕ}

lemma Ordered.sep (h : Ordered V) (hij : i < j) : (V i).hi ≤ (V j).lo := by
  have hm : StrictMono fun n => (V n).lo := strictMono_nat_of_lt_succ fun n =>
    (V n).lt.trans_eq (h n)
  exact (h i).trans_le (hm.monotone hij)

lemma Ordered.unique (h : Ordered V) {n : ℕ} (hi : n ∈ Ioc (V i).lo (V i).hi)
    (hj : n ∈ Ioc (V j).lo (V j).hi) : i = j := by
  obtain ⟨hi₁,hi₂⟩ := mem_Ioc.mp hi
  obtain ⟨hj₁,hj₂⟩ := mem_Ioc.mp hj
  exact le_antisymm (le_of_not_gt fun h' => (not_le.mpr hi₁) (hj₂.trans (h.sep h')))
    (le_of_not_gt fun h' => (not_le.mpr hj₁) (hi₂.trans (h.sep h')))

end Dilation
