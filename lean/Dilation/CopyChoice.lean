import Dilation.Replica

/-!
Select the signs at the prescribed cost and remainder, with the fixed cosine function
throughout.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

variable {s K η : ℝ} {V : Block} {P : Finset ℕ} {lo D : ℕ}

lemma cosine_lot [Nonempty P] (hs : RangeOK s) (R : Residue) (hη : 0 < η)
    (hp : Fresh V P) (hd : 0 < D) (hl : ∀ j, lo < replica V P j)
    (hb : Cheap s K η (V.energy s / 4) (replica V P))
    (hx : 4 ≤ V.energy s) (hr : 2 ≤ R.size * (V.energy s / 4))
    (ht : 1 ≤ tolerance R η * (V.energy s / 4))
    (hg : Fintype.card V.I * packetTail s 1 D ≤ 1)
    (hj : 16 * (Fintype.card V.I:ℝ)^2 * D^4 ≤ Fintype.card P) :
    ∃ U : Lot, U.Meets s K η .cosine R lo := by
  obtain ⟨f,hf⟩ := cosine_exists hs
  let E := power (V.poly s D)
  have hd' := (V.drift_power hs hf hd).trans hg
  have he : V.energy s / 4 ≤ E := V.poly_large hf D hx hd'
  have he₁ : 1 ≤ E := by linarith
  have he₂ := hr.trans (mul_le_mul_of_nonneg_left he R.size_pos.le)
  have hq := hd'.trans (ht.trans (mul_le_mul_of_nonneg_left he (tolerance_pos R hη).le))
  have hpos (p : P) := (hp.prime _ p.property).pos
  have hsc := (V.poly_scatter (i := fun p : P => p.val)
    Subtype.val_injective hpos hs D).trans
    ((div_le_one (by exact_mod_cast (Fintype.card_pos (α := P)) :
      0 < (Fintype.card P:ℝ))).mpr hj)
  obtain ⟨ε,hh,hw⟩ := toss_select hpos R hη (V.poly_cont s D) rfl he₁ he₂ hsc
    (V.drift_sq hf.1 s D) hq
  obtain ⟨hi,hh₁,hhi⟩ := finite_ceiling _ hl
  let U : Lot := {
    lo := lo, hi := hi, lt := hh₁, I := P × V.I, idx := replica V P
    inj := hp.inj, loc := hhi, amp := copyAmp V P E ε
    proxy := toss Subtype.val (V.poly s D) E ε
    cont := toss_cont _ (V.poly_cont s D) _ _
    modes := ∅, freq := 0 }
  have hc : Cheap s K η E U.idx := fun j =>
    (hb j).trans (mul_le_mul_of_nonneg_left he hη.le)
  refine ⟨U,rfl,hc.fee U hη (copy_mass V (by linarith) ε),hh,?_⟩
  intro g hgf
  refine le_trans (combo_same U.pos U.amp hgf hf (sq_cont U.cont)).le ?_
  change power (fun x => combo f (replica V P) (copyAmp V P E ε) x -
    toss Subtype.val (V.poly s D) E ε x) ≤ η
  simp_rw [copy_drift]
  exact hw

end Dilation
