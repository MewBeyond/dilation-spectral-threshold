import Dilation.Completion
import Dilation.Fee

/-!
The selected block uses the original input indices. The enlarged frequency pool carries
no coefficient-index cost.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

variable {s η : ℝ} {V : Block} {P : Finset ℕ} {lo : ℕ}

lemma phase_lot (hs : RangeOK s) (R : Residue) (hη : 0 < η)
    (h : V.based P) (hl : ∀ p ∈ P, lo < p)
    (hb : Cheap s (C s) η (V.energy s) V.idx)
    (hx : 0 < V.energy s) (ht : 6*zetaBound s ≤ tolerance R η * V.energy s) :
    ∃ U : Lot, U.Meets s (C s) η .adaptive R lo := by
  have he := V.energy_le_load s
  obtain ⟨θ,hg,hq⟩ := V.phase_choice hs h R hη (hx.trans_le he)
    (ht.trans (mul_le_mul_of_nonneg_left he (tolerance_pos R hη).le))
  have hix (j : V.I) : lo < V.idx j := by
    obtain ⟨p,hp⟩ := Nat.nonempty_primeFactors.mpr (V.large j)
    exact (hl _ (h j hp)).trans_le (Nat.le_of_dvd (V.pos _) (Nat.mem_primeFactors.mp hp).2.1)
  obtain ⟨hi,hh,hh'⟩ := finite_ceiling _ hix
  have ha : V.based (Ioc lo hi) := by
    intro i p hp
    exact mem_Ioc.mpr ⟨hl _ (h i hp),(Nat.le_of_dvd (V.pos _)
      (Nat.mem_primeFactors.mp hp).2.1).trans (mem_Ioc.mp (hh' i)).2⟩
  let U : Lot := {
    lo := lo, hi := hi, lt := hh, I := V.I, idx := V.idx, inj := V.inj
    loc := hh', amp := V.realAmp s θ, proxy := V.signal s θ
    cont := V.signal_cont s θ, modes := V.pool, freq := V.script s θ.1 }
  have hc : Cheap s (C s) η (V.load s) U.idx := fun j =>
    (hb j).trans (mul_le_mul_of_nonneg_left he hη.le)
  refine ⟨U,rfl,hc.fee U hη (V.real_mass (hx.trans_le he) θ),hg,?_,ha,?_⟩
  · refine ⟨V.pool_one,V.script_one s θ.1,fun m hm =>
      ⟨V.pool_pos hm,?_,(V.modes_supported ha hm).2⟩⟩
    change ‖V.script s θ.1 m‖ ≤ 1 * decay s m
    rw [V.script_norm,one_mul]
  · intro c f hcc hf
    exact (V.completion_loss hs θ (hx.trans_le he) hf hcc.1 hcc.2.1 hcc.2.2).trans hq

end Dilation
