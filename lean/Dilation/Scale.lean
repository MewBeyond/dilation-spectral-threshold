import Dilation.Edge

/-!
A fixed fraction of the log-index budget changes the main scale by its power one minus
s.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

def place (d : ℝ) (N : ℕ) := loglog N + log d

def depth (s u : ℝ) := (u/C s)^(1/(1-s))

variable {N : ℕ} {s d u b : ℝ}

lemma place_top (d : ℝ) : Tendsto (place d) atTop atTop :=
  tendsto_atTop_add_const_right _ _ loglog_top

lemma exp_place (hd : 0 < d) (hN : 1 < N) : exp (place d N) = d*log N := by
  rw [place,exp_add,exp_loglog hN,exp_log hd,mul_comm]

lemma tau_add (s : ℝ) (hb : 0 < b) (hd : 0 < d) :
    tau s (b + log d) = tau s b*d^(1-s)*(b/(b+log d)) := by
  unfold tau
  rw [mul_add,exp_add,rpow_def_of_pos hd,mul_comm (log d)]
  field_simp

lemma offset_ratio (c : ℝ) : Tendsto (fun b : ℝ => b/(b+c)) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := (1:ℝ))).sub
    ((tendsto_atTop_add_const_right (atTop : Filter ℝ) c tendsto_id).const_div_atTop c)
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (-c)] with b hb
  have hp : 0 < b+c := by linarith
  dsimp only [id_eq]
  field_simp
  ring

lemma tau_ratio (s : ℝ) (hd : 0 < d) :
    Tendsto (fun b => tau s (b+log d)/tau s b) atTop (𝓝 (d^(1-s))) := by
  have h := (offset_ratio (log d)).const_mul (d^(1-s))
  rw [mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with b hb
  rw [tau_add s hb hd]
  have := tau_pos s hb
  field_simp

lemma T_ratio (s : ℝ) (hd : 0 < d) :
    Tendsto (fun N => tau s (place d N)/T s N) atTop (𝓝 (d^(1-s))) := by
  refine ((tau_ratio s hd).comp loglog_top).congr' ?_
  filter_upwards [eventually_ge_atTop 16] with N hn
  rw [T_eq s hn]
  rfl

lemma depth_pos (hs : RangeOK s) (hu : 0 < u) : 0 < depth s u :=
  Real.rpow_pos_of_pos (div_pos hu (C_pos hs)) _

lemma depth_eq (hs : RangeOK s) (hu : 0 < u) :
    (depth s u)^(1-s) * C s = u := by
  have hp := C_pos hs
  rw [depth, ← Real.rpow_mul (div_pos hu hp).le, one_div,
    inv_mul_cancel₀ (sub_pos.mpr hs.upper).ne',rpow_one,div_mul_cancel₀ _ hp.ne']

lemma depth_lt (hs : RangeOK s) (hu : 0 < u) (h : u < C s) : depth s u < 1 :=
  Real.rpow_lt_one (div_pos hu (C_pos hs)).le ((div_lt_one (C_pos hs)).mpr h)
    (one_div_pos.mpr (sub_pos.mpr hs.upper))

end Dilation
