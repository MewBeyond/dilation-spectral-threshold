import Dilation.Diverge

/-!
Assemble infinitely many selected blocks. Scale their amplitudes after selection and
retain summability of errors and costs.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

variable {s : ℝ} {prices : ℕ → ℝ} {r : Rule}

lemma concatenate (h : ∀ j, Feasible s (prices j) r) :
    ∃ (V : ℕ → Lot) (R : ℕ → Residue), Ordered V ∧
      (∀ j, (V j).fee s (prices j) ≤ smallFee j) ∧
      (∀ j, (R j).size^2 / 2048 ≤ (R j).gain (V j).proxy) ∧
      (∀ j, R (j+1) = (R j).after (V j).cont) ∧
      (∀ j, (V j).Accept s (smallFee j) r) := by
  let S := Residue × ℕ
  have hex (j : ℕ) (x : S) := h j x.1 x.2 (smallFee j) (smallFee_pos j)
  let pick := fun j x => (hex j x).choose
  let state : ℕ → S := Nat.rec (motive := fun _ => S) (full,0)
    (fun j x => (x.1.after (pick j x).cont, (pick j x).hi))
  let V := fun j => pick j (state j)
  have hu (j) : (V j).Meets s (prices j) (smallFee j) r (state j).1 (state j).2 :=
    (hex j (state j)).choose_spec
  exact ⟨V,fun j => (state j).1,fun j => (hu (j+1)).1.symm,fun j => (hu j).2.1,
    fun j => (hu j).2.2.1,fun _ => rfl,fun j => (hu j).2.2.2⟩

theorem generations (hs : RangeOK s) (h : ∀ j, Feasible s (prices j) r) :
    ∃ f a, Admissible s f ∧ (r = .cosine → IsCosine s f) ∧
      (∀ K : ℝ, (∀ᶠ j in atTop, K ≤ prices j) → Budget s K a) ∧ UnboundedBoth f a := by
  obtain ⟨V,R,ho,hb,hg,hr,hc⟩ := concatenate h
  obtain ⟨f,hf,hd,he⟩ := ho.realization hs r hc
  exact ⟨f,joined V,hf,hd,fun _ => ho.budget hb,ho.unbounded hf.1 (actual_hits hf.1 he hg hr)⟩

def Headroom (s : ℝ) (j : ℕ) := C s * (1 - 1/(j+1:ℝ))

lemma headroom_limits (hs : RangeOK s) :
    (∀ j, 0 ≤ Headroom s j ∧ Headroom s j < C s) ∧
      Tendsto (Headroom s) atTop (𝓝 (C s)) := by
  have h := C_pos hs
  refine ⟨fun j => ⟨mul_nonneg h.le (sub_nonneg.mpr
    ((div_le_one (by positivity)).mpr (by simp))),mul_lt_of_lt_one_right h (by
    linarith [show 0 < 1 / (j+1:ℝ) by positivity])⟩,?_⟩
  have ht : Tendsto (fun j : ℕ => (1:ℝ)/(j+1:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono
      (fun j : ℕ => show (j:ℝ) ≤ j+1 by simp) tendsto_natCast_atTop_atTop)
  unfold Headroom
  simpa using (ht.const_sub 1).const_mul (C s)

end Dilation
