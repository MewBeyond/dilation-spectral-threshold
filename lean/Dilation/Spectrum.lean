import Dilation.Definite
import Dilation.MinMax

/-!
The segment is inclusive and starts at one. The spectrum uses one entry per basis
vector, including multiplicities.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

/-- The natural truncation, with neither thinning nor reordering. -/
def segment (N : ℕ) := Finset.Icc 1 N

abbrev Idx (N : ℕ) := ↥(segment N)

variable {N n : ℕ} {s : ℝ}

@[simp] lemma mem_segment : n ∈ segment N ↔ 0 < n ∧ n ≤ N :=
  Finset.mem_Icc

@[simp] lemma card_segment (N : ℕ) : (segment N).card = N := by
  simp [segment,Nat.card_Icc]

lemma seg_nonempty (h : 0 < N) : Nonempty (Idx N) :=
  ⟨⟨1,mem_segment.mpr ⟨by decide,h⟩⟩⟩

lemma idx_pos (i : Idx N) : 0 < i.val := (mem_segment.mp i.property).1
lemma idx_le (i : Idx N) : i.val ≤ N := (mem_segment.mp i.property).2

def primes (N : ℕ) := (N+1).primesBelow

@[simp] lemma mem_primes : n ∈ primes N ↔ n ≤ N ∧ Nat.Prime n := by
  rw [primes,Nat.mem_primesBelow,Nat.lt_succ_iff]

lemma primes_ok (N : ℕ) : Primes (primes N) := fun _ hp => (mem_primes.mp hp).2

lemma factors_le {n : ℕ} (hn : n ≤ N) : n.primeFactors ⊆ primes N := by
  intro p hp
  have h := Nat.mem_primeFactors.mp hp
  exact mem_primes.mpr ⟨(Nat.le_of_dvd (Nat.pos_of_ne_zero h.2.2) h.2.1).trans hn, h.1⟩

def matrix (s : ℝ) (N : ℕ) : Matrix (Idx N) (Idx N) ℝ :=
  Matrix.of fun i j => G s i.val j.val

lemma matrix_symm (s : ℝ) (N : ℕ) : (matrix s N).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply,star_trivial,matrix,Matrix.of_apply]
  exact G_symm _ _ _

lemma definite (hs : 0 < s) (x : Idx N → ℝ) (hx : x ≠ 0) : 0 < form (matrix s N) x :=
  (primes_ok N).positive hs Subtype.val Subtype.val_injective idx_pos
    (fun i => factors_le (idx_le i)) x hx

def eigen (s : ℝ) (N : ℕ) := (matrix_symm s N).eigenvalues
def edge (s : ℝ) (N : ℕ) := top (matrix_symm s N)
def countAt (s : ℝ) (N : ℕ) (u : ℝ) := nHigh (matrix_symm s N) (exp u)

theorem eigen_pos (hs : 0 < s) (i : Idx N) : 0 < eigen s N i := by
  obtain ⟨x,hx,hf⟩ := eigenvector_test (matrix_symm s N) i
  rw [eigen,← hf]
  exact definite hs x (mt mass_eq_zero.mpr (by linarith))

lemma edge_pos (hs : 0 < s) (hN : 0 < N) : 0 < edge s N := by
  obtain ⟨i⟩ := seg_nonempty hN
  exact (eigen_pos hs i).trans_le (top_ge (matrix_symm s N) i)

lemma eigen_count (hs : 0 < s) (N : ℕ) (u : ℝ) :
    countAt s N u = (univ.filter fun i : Idx N => u ≤ log (eigen s N i)).card := by
  unfold countAt nHigh high
  apply congrArg Finset.card
  apply filter_congr
  intro i _
  exact (le_log_iff_exp_le (eigen_pos hs i)).symm

lemma matrix_bound (s : ℝ) (N : ℕ) : bound (matrix s N) (edge s N) :=
  top_bound (matrix_symm s N)

lemma edge_le (hN : 0 < N) {b : ℝ} (h : bound (matrix s N) b) : edge s N ≤ b := by
  haveI := seg_nonempty hN
  exact bound_top (matrix_symm s N) h

lemma nat_upper (hs : 0 < s) (hN : 0 < N) {t : ℝ} (ht : 0 ≤ t) :
    edge s N ≤ exp ((∑ p ∈ primes N, primeBound (decay s p) (t * log p))+t*log N) :=
  edge_le hN ((primes_ok N).uniform hs Subtype.val Subtype.val_injective idx_pos
    (fun i => factors_le (idx_le i)) ht
    (fun i => log_le_log (Nat.cast_pos.mpr (idx_pos i)) (by exact_mod_cast idx_le i)))

end Dilation
