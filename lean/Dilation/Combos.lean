import Dilation.Cosine

/-!
Expand finite sums of dilates and apply the Gram bound to any subset of a segment.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

def combo {ι : Type} [Fintype ι] (f : Torus → ℝ) (i : ι → ℕ) (a : ι → ℝ) (x : Torus) :=
  ∑ j, a j * f (i j • x)

def chunk (f : Torus → ℝ) (a : ℕ → ℝ) (S : Finset ℕ) (x : Torus) :=
  ∑ n ∈ S, a n * f (n • x)

def series (f : Torus → ℝ) (a : ℕ → ℝ) (N : ℕ) := chunk f a (segment N)

variable {ι : Type} [Fintype ι] {f : Torus → ℝ} {i : ι → ℕ} {s Z : ℝ}

lemma combo_sq (hf : Square f) (hi : ∀ j, 0 < i j) (a : ι → ℝ) :
    Square (combo f i a) := memLp_finset_sum _ fun j _ => (hf.dilate (hi j)).const_mul _

lemma combo_vec (hf : Square f) (hi : ∀ j, 0 < i j) (a : ι → ℝ) :
    vec (combo f i a) = ∑ j, a j • vec (fun x => f (i j • x)) := by
  unfold combo
  rw [vec_sum _ (F := fun j x => a j * f (i j • x)) (fun j _ => (hf.dilate (hi j)).const_mul _)]
  exact sum_congr rfl fun j _ => vec_mul (hf.dilate (hi j)) (a j)

lemma combo_power (hf : Square f) (hi : ∀ j, 0 < i j) (a : ι → ℝ) :
    power (combo f i a) = form (fun j k => correlation f (i j) (i k)) a := by
  rw [← vec_norm (combo_sq hf hi a),← real_inner_self_eq_norm_sq,combo_vec hf hi,sum_inner]
  unfold form correlation
  refine sum_congr rfl fun j _ => ?_
  rw [inner_sum]
  exact sum_congr rfl fun k _ => by rw [real_inner_smul_left,real_inner_smul_right,mul_assoc]

lemma Block.cosine_power (V : Block) (hf : IsCosine s f) :
    V.energy s ≤ power (combo f V.idx V.coeff) := by
  rw [combo_power hf.1 V.pos,Block.energy,form,form]
  exact sum_le_sum fun j _ => sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
    (hf.corr_lower (V.pos j) (V.pos k)) (mul_nonneg (V.nn j) (V.nn k))

def GramBound (f : Torus → ℝ) (s Z : ℝ) :=
  ∀ m n : ℕ, 0 < m → 0 < n → |correlation f m n| ≤ Z * G s m n

lemma GramBound.test (h : GramBound f s Z) (hf : Square f) (hi : ∀ j, 0 < i j)
    (a : ι → ℝ) :
    power (combo f i a) ≤ Z * form (fun j k => G s (i j) (i k)) (fun j => |a j|) := by
  rw [combo_power hf hi,form,form,mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun k _ => (le_abs_self _).trans ?_
  rw [abs_mul,abs_mul]
  exact (mul_le_mul_of_nonneg_left (h _ _ (hi j) (hi k)) (by positivity :
    0 ≤ |a j| * |a k|)).trans_eq (by ring)

variable {N : ℕ} {S : Finset ℕ}

lemma chunk_eq (f : Torus → ℝ) (a : ℕ → ℝ) (S : Finset ℕ) :
    chunk f a S = combo f (fun i : S => i.val) (fun i => a i.val) := by
  funext x
  exact (sum_attach S (fun n => a n * f (n • x))).symm

lemma chunk_sq (hf : Square f) (a : ℕ → ℝ) (h : S ⊆ segment N) : Square (chunk f a S) :=
  memLp_finset_sum _ fun _ hi => (hf.dilate (mem_segment.mp (h hi)).1).const_mul _

lemma series_sq (hf : Square f) (a : ℕ → ℝ) (N : ℕ) : Square (series f a N) :=
  chunk_sq hf a (Subset.refl _)

lemma GramBound.chunks (h : GramBound f s Z) (hz : 0 ≤ Z) (hf : Square f)
    (a : ℕ → ℝ) (hS : S ⊆ segment N) :
    power (chunk f a S) ≤ Z * edge s N * ∑ n ∈ S, a n^2 := by
  let e : S → Idx N := fun j => ⟨j.val,hS j.property⟩
  have he : Function.Injective e := fun _ _ he => Subtype.ext (congrArg (fun k : Idx N => k.val) he)
  have h' := matrix_bound s N (pad e (fun j => |a j.val|))
  rw [pad_mass he,pad_form he,mass] at h'
  simp_rw [sq_abs] at h'
  rw [chunk_eq,mul_assoc,← sum_attach S (fun n => a n^2)]
  exact (h.test hf (fun j : S => idx_pos (e j)) _).trans (mul_le_mul_of_nonneg_left h' hz)

end Dilation
