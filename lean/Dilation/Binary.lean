import Dilation.Combos

/-!
Bound every prefix of a binary interval by the sums on its binary subintervals, keeping
the last endpoint.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

def spanSum (f : Torus → ℝ) (a : ℕ → ℝ) (t n : ℕ) := chunk f a (Ico t n)

/-- A pointwise majorant of all prefixes of the interval starting at t
and having length 2^j. -/
def control (f : Torus → ℝ) (a : ℕ → ℝ) : ℕ → ℕ → Torus → ℝ :=
  Nat.rec (motive := fun _ => ℕ → Torus → ℝ) (fun t x => |spanSum f a t (t+1) x|)
    fun j prev t x => |spanSum f a t (t+2^j) x| + max (prev t x) (prev (t+2^j) x)

lemma control_start (f : Torus → ℝ) (a : ℕ → ℝ) (t : ℕ) :
    control f a 0 t = fun x => |spanSum f a t (t+1) x| := rfl

lemma control_next (f : Torus → ℝ) (a : ℕ → ℝ) (j t : ℕ) :
    control f a (j+1) t = fun x => |spanSum f a t (t+2^j) x| +
      max (control f a j t x) (control f a j (t+2^j) x) := rfl

variable {t n j N : ℕ} {f : Torus → ℝ}

lemma prefix_split (f : Torus → ℝ) (a : ℕ → ℝ) {m : ℕ} (h : t ≤ m) (h' : m ≤ n) (x : Torus) :
    spanSum f a t n x = spanSum f a t m x + spanSum f a m n x :=
  (sum_Ico_consecutive _ h h').symm

lemma prefix_le (f : Torus → ℝ) (a : ℕ → ℝ) (x : Torus) (j : ℕ)
    (h : t ≤ n) (h' : n ≤ t+2^j) :
    |spanSum f a t n x| ≤ control f a j t x := by
  induction j generalizing t with
  | zero =>
    rw [control_start]
    rcases eq_or_lt_of_le h with he|hl
    · subst n; simp [spanSum,chunk];positivity
    · rw [show n = t+1 by simp at h';omega]
  | succ j ih =>
    rw [control_next]
    rcases le_total n (t+2^j) with hl|hr
    · exact le_add_of_nonneg_of_le (abs_nonneg _) ((ih h hl).trans (le_max_left ..))
    · rw [prefix_split f a (Nat.le_add_right t (2^j)) hr]
      rw [pow_succ] at h'
      exact (abs_add_le ..).trans (add_le_add le_rfl
        ((ih hr (by omega)).trans (le_max_right ..)))

lemma control_nn (f : Torus → ℝ) (a : ℕ → ℝ) (j t : ℕ) (x : Torus) :
    0 ≤ control f a j t x :=
  le_trans (abs_nonneg _) (prefix_le f a x j le_rfl (Nat.le_add_right t _))

lemma prefix_set (ht : 0 < t) (hn : n ≤ N) : Ico t n ⊆ segment N := by
  intro i hi
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp hi
  exact mem_segment.mpr ⟨ht.trans_le h₁,h₂.le.trans hn⟩

lemma prefix_sq (hf : Square f) (a : ℕ → ℝ) (ht : 0 < t) (n : ℕ) :
    Square (spanSum f a t n) := chunk_sq hf a (prefix_set ht le_rfl)

lemma control_sq (hf : Square f) (a : ℕ → ℝ) (j : ℕ) (ht : 0 < t) :
    Square (control f a j t) := by
  induction j generalizing t with
  | zero => rw [control_start]; exact (prefix_sq hf a ht _).abs
  | succ j ih =>
    rw [control_next]
    exact (prefix_sq hf a ht _).abs.add ((ih ht).sup (ih (by positivity)))

lemma vec_abs {g : Torus → ℝ} (hg : Square g) :
    ‖vec (fun x => |g x|)‖^2 = power g := by
  rw [vec_norm (f := fun x => |g x|) hg.abs]
  simp [power]

lemma power_max {g : Torus → ℝ} (hf : Square f) (hg : Square g) :
    power (fun x => max (f x) (g x)) ≤ power f + power g := by
  unfold power
  rw [← integral_add hf.integrable_sq hg.integrable_sq]
  apply integral_mono (show Square (fun x => max (f x) (g x)) from hf.sup hg).integrable_sq
    (hf.integrable_sq.add hg.integrable_sq)
  intro x
  simp only [Pi.add_apply]
  rcases max_choice (f x) (g x) with h|h <;> rw [h] <;> nlinarith [sq_nonneg (f x),sq_nonneg (g x)]

end Dilation
