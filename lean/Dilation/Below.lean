import Dilation.CopyPrice
import Dilation.CopyChoice
import Dilation.Generations

/-!
A single sequence of prices tending up to the threshold gives a simultaneous
counterexample at every strictly smaller price.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

variable {s K : ℝ}

lemma cosine_feasible (hs : RangeOK s) (h : PNT) (hK : 0 ≤ K) (hk : K < C s) :
    Feasible s K .cosine := by
  intro R lo η hη
  obtain ⟨δ,u,hδ,hu,ha⟩ := copy_room hk hK
  obtain ⟨v,e,hv,he,hv₁,hv₂⟩ := choose_scales hs hu
  obtain ⟨m,hm,hM⟩ := finite_price (lo := lo) hs
  have h₁ : 0 < C s - δ := lt_of_le_of_lt (by positivity) ha
  have hu' : Tendsto (fun b => exp (u*exp b)/2) atTop atTop :=
    ((exp_linear_top hu).comp tendsto_exp_atTop).atTop_div_const (by norm_num)
  have hex : ∀ᶠ _b : ℝ in atTop, ∃ U : Lot, U.Meets s K η .cosine R lo := by
    filter_upwards [leading_window hs he h hδ, sparse_bound he,
      tendsto_exp_atTop.eventually (supply_size h hu (show u/2 < u by linarith)),
      tendsto_exp_atTop.eventually (copy_tail hs hv hv₁),
      tendsto_exp_atTop.eventually (copy_card hv hv₂),supply_far e hu,
      hu'.eventually (eventually_ge_atTop (m:ℝ)),copy_price hs hK hu ha hη,
      copy_high hs h₁ R hη] with b H hsp hsize htail hcard hfar hm' hprice hlarge
    obtain ⟨V,hc,hd,hV⟩ := H.lower
    let P := supply u (exp b)
    let D := cutD v (exp b)
    have hf : Fresh V P := fresh_window hd (supply_ok _ _) (fun _ hp =>
      lt_of_le_of_lt hfar (mem_supply hp).1)
    have hh : ∀ j, m < replica V P j := by
      intro j
      have hv' : m < j.1.val := by exact_mod_cast hm'.trans_lt (mem_supply j.1.property).1
      exact hv'.trans_le (Nat.le_mul_of_pos_right _ (V.pos _))
    have hp : 0 < P.card := by
      exact_mod_cast (exp_pos _).trans_le hsize
    haveI : Nonempty P := card_pos.mp hp |>.to_subtype
    have hlog (j : P × V.I) : log (replica V P j) ≤ exp (b+log (1+u)) := by
      have hp' := (hf.prime _ j.1.property).pos
      rw [replica,Nat.cast_mul,log_mul (by positivity) (Nat.cast_pos.mpr (V.pos j.2)).ne',
        exp_add,exp_log (by positivity)]
      linarith [(supply_log j.1.property).2,hc j.2]
    have hb := Cheap.of_log hK hlog (fun j => hM _ (hh j))
      (hprice.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hV (by norm_num)) hη.le))
    obtain ⟨hx,hr,ht⟩ := hlarge _ hV
    have ha' := V.sparse hsp hc hd
    refine cosine_lot hs R hη hf (cutD_pos v (exp b)) (fun j => hm.trans_lt (hh j)) hb
      hx hr ht ?_ ?_
    · refine le_trans (mul_le_mul_of_nonneg_right ha' ?_) htail
      have hi : 0 < 2*s-1 := by linarith [hs.twice]
      exact mul_nonneg (by positivity) (div_nonneg (decay_pos ..).le hi.le)
    · rw [Fintype.card_coe]
      refine le_trans ?_ (hcard.trans hsize)
      gcongr
  exact hex.exists.choose_spec

theorem simultaneous_cosine (hs : RangeOK s) (h : PNT) :
    ∃ f a, IsCosine s f ∧ Admissible s f ∧
      (∀ K : ℝ, K < C s → Budget s K a) ∧ UnboundedBoth f a := by
  obtain ⟨hl,ht⟩ := headroom_limits hs
  obtain ⟨f,a,hf,hc,hb,hu⟩ := generations (prices := Headroom s) hs
    (fun j => cosine_feasible hs h (hl j).1 (hl j).2)
  exact ⟨f,a,hc rfl,hf,fun _ hK => hb _ (ht.eventually (le_mem_nhds hK)),hu⟩

end Dilation
