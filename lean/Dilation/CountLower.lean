import Dilation.Supply
import Dilation.CopyForm

/-!
Populate the subspace using fresh primes and a test just above the required level.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

variable {s d v u e b L : ℝ} {V : Block} {P : Finset ℕ}

lemma fresh_supply (h : V.based (window e b)) (hu : xHi e b ≤ exp (v*L)/2) :
    Fresh V (supply v L) := fresh_window h (supply_ok _ _)
      fun _ hp => hu.trans_lt (mem_supply hp).1

lemma replica_log (h : Primes P) (i : P × V.I) :
    log (replica V P i) = log i.1.val + log (V.idx i.2) := by
  rw [replica,Nat.cast_mul,log_mul (Nat.cast_ne_zero.mpr (h.pos i.1).ne')
    (Nat.cast_ne_zero.mpr (V.pos i.2).ne')]

lemma count_replica (hs : RangeOK s) {N : ℕ} (hn : 1 < N)
    (hd : 0 < d) (hv : Attain s e (place d N) v)
    (hh : xHi e (place d N) ≤ exp ((1-d)*log N)/2)
    (ht : u*T s N ≤ log (gap s) + tau s (place d N)*v) :
    (supply (1-d) (log N)).card ≤ countAt s N (u*T s N) := by
  obtain ⟨V,hc,hb,hE⟩ := hv
  have H := fresh_supply hb hh
  refine lifted_count H hs.pos (fun i => ?_) ?_
  · have hl := hc i.2
    rw [exp_place hd hn] at hl
    have hh' : log (replica V (supply (1-d) (log N)) i) ≤ log N := by
      rw [replica_log (supply_ok _ _)]
      linarith [(supply_log i.1.property).2]
    have := (log_le_log_iff (Nat.cast_pos.mpr (H.replicaPos i))
      (Nat.cast_pos.mpr (Nat.zero_lt_of_lt hn))).mp hh'
    exact_mod_cast this
  · refine (exp_le_exp.mpr ht).trans ?_
    rw [exp_add,exp_log (gap_pos hs.pos)]
    exact mul_le_mul_of_nonneg_left hE (gap_pos hs.pos).le

theorem count_lower (hs : RangeOK s) (h : PNT)
    (hd : 0 < d) (hd' : d < 1) (hu : u < d^(1-s)*C s) {w : ℝ} (hw : w < 1-d) :
    ∀ᶠ N : ℕ in atTop, exp (w*log N) ≤ (countAt s N (u*T s N) : ℝ) := by
  have hp := sub_pos.mpr hd'
  have hp' := Real.rpow_pos_of_pos hd (1-s)
  obtain ⟨ε,hε,hu'⟩ : ∃ ε > 0, u < d^(1-s)*(C s-ε) := by
    refine ⟨(d^(1-s)*C s-u)/(2*d^(1-s)),div_pos (sub_pos.mpr hu) (by positivity),?_⟩
    field_simp
    linarith
  have hv := ((T_top hs).const_div_atTop (log (gap s))).add
    ((T_ratio s hd).mul_const (C s-ε))
  rw [zero_add] at hv
  filter_upwards [eventually_gt_atTop 1,hv.eventually_const_lt hu',
    log_nat_top.eventually (supply_size h hp hw),
    (place_top d).eventually (leading_window hs tenth h hε),
    (place_top d).eventually (supply_far (1/10) hp)] with N hn ht hS hg hF
  refine hS.trans (Nat.cast_le.mpr (count_replica hs hn hd hg.lower ?_ ?_))
  · rw [exp_place hd hn] at hF
    refine hF.trans ?_
    gcongr
    exact mul_le_of_le_one_left (log_natCast_nonneg N) hd'.le
  · rw [div_mul_eq_mul_div,← add_div,lt_div_iff₀ (T_pos s N)] at ht
    exact ht.le

end Dilation
