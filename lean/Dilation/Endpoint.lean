import Dilation.CriticalPrice
import Dilation.Generations

/-!
The compatible finite choices give one real admissible function and one sequence at the
exact critical price.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

variable {s : ℝ}

lemma adaptive_feasible (hs : RangeOK s) (h : QuantPNT) (hs₀ : s₀ ≤ s) :
    Feasible s (C s) .adaptive := by
  intro R lo η hη
  obtain ⟨M,hm,hM⟩ := finite_price (lo := lo) hs
  obtain ⟨r,hr,hw⟩ := sharp_window hs tenth h
  obtain ⟨c,hc,he⟩ := eventual_correction hs hs₀ r hr
  obtain ⟨b,hh,hh',h₁,h₂,h₃⟩ := (hw.and (he.and ((eventually_gt_atTop 0).and
    ((tenth.xLo_top.eventually (eventually_ge_atTop (M:ℝ))).and
    (phase_price hs hc hη (6*zetaBound s / tolerance R η)))))).exists
  obtain ⟨V,hv,hd,hq⟩ := hh.lower
  obtain ⟨hx,hl,hp⟩ := h₃ (V.energy s)
    ((exp_le_exp.mpr (mul_le_mul_of_nonneg_left hh' (tau_pos s h₁).le)).trans hq)
  have hi (p : ℕ) (h : p ∈ window (1/10) b) : M < p := by
    exact_mod_cast h₂.trans_lt (mem_window.mp h).1.1
  have hv' (j : V.I) : M < V.idx j := by
    obtain ⟨p,hp⟩ := Nat.nonempty_primeFactors.mpr (V.large j)
    exact (hi _ (hd j hp)).trans_le (Nat.le_of_dvd (V.pos _) (Nat.mem_primeFactors.mp hp).2.1)
  exact phase_lot hs R hη hd (fun p h => hm.trans_lt (hi p h))
    (Cheap.of_log (C_pos hs).le hv (fun j => hM _ (hv' j)) hp) hx
    (by linarith [(div_le_iff₀ (tolerance_pos R hη)).mp hl])

theorem adaptive_critical (hs : RangeOK s) (h : QuantPNT) (hs₀ : s₀ ≤ s) :
    ∃ f a, Admissible s f ∧ Budget s (C s) a ∧ UnboundedBoth f a := by
  obtain ⟨f,a,hf,_,hb,hu⟩ := generations (prices := fun _ => C s) hs
    (fun _ => adaptive_feasible hs h hs₀)
  exact ⟨f,a,hf,hb _ (.of_forall fun _ => le_rfl),hu⟩

end Dilation
