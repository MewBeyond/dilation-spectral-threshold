import Dilation.CutRows
import Dilation.Scale

/-!
The compression estimate and the upper dimension bound control the multiplicity above a
fixed interior level.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

variable {s e b d u : ℝ} {N : ℕ}

def cutCost (s e d b : ℝ) :=
  proxy s e b (ell s) + 3/b^3 + (exp (ell s)/d)/b^4

lemma cutCost_limit (hs : RangeOK s) (he : Narrow e) (h : PNT) (d : ℝ) :
    Tendsto (cutCost s e d) atTop (𝓝 (C s)) := by
  have hv := ((proxy_tends hs he h.precision (centre_price s)).add (cube_vanish 3)).add
    ((tendsto_pow_atTop (by decide : 4 ≠ 0)).const_div_atTop (exp (ell s)/d))
  rw [add_zero,add_zero] at hv
  exact hv

lemma cutCost_eq (s e : ℝ) (hd : 0 < d) (hb : 0 < b) (hN : exp b = d*log N) :
    primeMain s e b (ell s) + 3*(tau s b/b^3) +
      (priceRate s b (ell s)*exp b + (priceRate s b (ell s)/b^4)*log N) =
      tau s b * cutCost s e d b := by
  have hv : (priceRate s b (ell s)/b^4)*log N =
      tau s b * ((exp (ell s)/d)/b^4) := by
    have he : log N = exp b/d := ((div_eq_iff hd.ne').mpr (hN.trans (mul_comm d (log N)))).symm
    rw [he]
    rw [show (priceRate s b (ell s)/b^4)*(exp b/d) = priceRate s b (ell s)*exp b / d / b^4 by ring,priceRate_scale]
    ring
  rw [priceRate_scale,hv,cutCost,proxy]
  have := tau_pos s hb
  field_simp
  ring

theorem count_upper (hs : RangeOK s) (he : Narrow e) (h : PNT)
    (hd : 0 < d) (hd' : d < 1) (hu : d^(1-s)*C s < u) :
    ∀ᶠ N : ℕ in atTop, (countAt s N (u*T s N) : ℝ) ≤ exp ((1-d+3*e)*log N) := by
  have H := (T_ratio s hd).mul ((cutCost_limit hs he h d).comp (place_top d))
  filter_upwards [H.eventually_lt_const hu,eventually_gt_atTop 1,
    (place_top d).eventually (sparse_bound he),(place_top d).eventually (upper_primes hs he),
    (place_top d).eventually (eventually_gt_atTop 0)] with N hN hn hv hp hb
  let b := place d N
  let t := priceRate s b (ell s)/b^4
  have hn' : 0 < log N := log_pos (by exact_mod_cast hn)
  have hL := exp_place hd hn
  have hm := discard_estimate (N := N) hv
    (hL.le.trans (mul_le_of_le_one_left hn'.le hd'.le))
  rw [show 3*e*log N+(log N-exp (place d N)) = (1-d+3*e)*log N by rw [hL];ring] at hm
  refine le_trans ?_ hm
  apply Nat.cast_le.mpr
  refine count_cut (l := ell s) hs hb
    (div_pos (priceRate_pos s (ell s) hb) (pow_pos hb 4)).le ?_
  have hi := hp _ (primes_ok N) _ (centre_price s) t le_rfl
  refine lt_of_le_of_lt (add_le_add_right hi _) ?_
  rw [cutCost_eq s e hd hb hL]
  change tau s b/T s N * cutCost s e d b < u at hN
  rw [div_mul_eq_mul_div,div_lt_iff₀ (T_pos s N)] at hN
  exact hN

end Dilation
