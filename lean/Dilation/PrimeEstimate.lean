import Dilation.PrimeIntegral

/-!
Uniform comparison across the price interval, separating the required prime precision
from the deterministic change of variables.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

variable {s e b δ : ℝ} {n : ℕ}

lemma Precision.window (h : Precision n) (he : Narrow e) (hd : 0 < δ) :
    ∀ᶠ b in atTop, ∀ x ∈ Set.Icc (xLo e b) (xHi e b),
      |primePi x - Li x| ≤ δ/b^n*Li x := by
  have hv := he.gap
  obtain ⟨X,hX⟩ := eventually_atTop.mp (h (δ*(1-e)^n) (by positivity))
  filter_upwards [he.xLo_top.eventually (eventually_ge_atTop X),
    eventually_gt_atTop 0] with b hb hb' x hx
  have hz : (1-e)*b ≤ log x := (le_log_iff_exp_le
    ((xLo_pos _ _).trans_le hx.1)).mpr hx.1
  have hw := hX x (hb.trans hx.1)
  have hh := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hz n)
    (abs_nonneg (primePi x - Li x))).trans hw
  rw [mul_pow] at hh
  field_simp at hh ⊢
  linarith

lemma mainIntegral_bound (hs : RangeOK s) (he : Narrow e) :
    ∃ M > 0, ∀ b ≥ 10, ∀ l ∈ prices s, mainIntegral s e b l + 16 ≤ M := by
  obtain ⟨B,h⟩ := ((isCompact_Icc (a := (0:ℝ)) (b := 1)).prod
    (show IsCompact (prices s) from isCompact_Icc)).exists_bound_of_continuousOn
    (model_cont s).continuousOn
  have hn := intError_nn s he
  refine ⟨|B|+intError s e+16,by positivity,fun b hb l hl => ?_⟩
  have hv := h (1/b,l) ⟨⟨by dsimp; exact one_div_nonneg.mpr (by linarith),
    by dsimp;rw [div_le_one (by linarith : 0 < b)];linarith⟩,hl⟩
  rw [Real.norm_eq_abs] at hv
  have hw := (abs_le.mp (integral_cubic hs he hb hl)).2
  have ht := div_le_self hn (one_le_pow₀ (by linarith : 1 ≤ b) (n := 3))
  linarith [le_abs_self (model s (1/b) l),le_abs_self B,exp_pos l]

lemma prime_compare (hs : RangeOK s) (he : Narrow e) (h : Precision n) (hd : 0 < δ) :
    ∀ᶠ b in atTop, ∀ l ∈ prices s,
      |primeMain s e b l / tau s b - mainIntegral s e b l| ≤ δ/b^n := by
  obtain ⟨M,hM,hB⟩ := mainIntegral_bound hs he
  filter_upwards [eventually_ge_atTop 10, he.xLo_top.eventually (eventually_ge_atTop 2),
    he.xLo_top.eventually Li_bounds,h.window he (div_pos hd hM)] with b hb ha hv hx l hl
  have hp : 0 < b := by linarith
  have ht := priceRate_pos s l hp
  have hi : Set.Icc (xLo e b) (xHi e b) ⊆ Set.Ioi (1:ℝ) := fun _ hz =>
    (show 1 < xLo e b by linarith).trans_le hz.1
  have H := prime_abel ha (he.loHi hp) ((core_cont s ht).mono hi)
    ((core_anti hs.pos ht.le).mono hi) (fun _ hz => core_nn s ht.le (Set.mem_Ioi.mp (hi hz)).le) hx
  rw [core_integral s l he hp] at H
  have hc := boundary_cost hs he hp ha hv.2 l
  have hτ := tau_pos s hp
  have hg : tau s b*mainIntegral s e b l +
      2*Li (xLo e b)*core s (priceRate s b l) (xLo e b) ≤ tau s b*M :=
    by nlinarith only [hc,mul_le_mul_of_nonneg_left (hB b hb l hl) hτ.le]
  rw [div_sub' hτ.ne',abs_div,abs_of_pos hτ,div_le_iff₀ hτ]
  refine H.trans ((mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ δ/M/b^n)).trans_eq ?_)
  field_simp

def proxy (s e b l : ℝ) := exp l + primeMain s e b l / tau s b

theorem proxy_estimate (hs : RangeOK s) (he : Narrow e) (h : Precision n) (hd : 0 < δ) :
    ∀ᶠ b in atTop, ∀ l ∈ prices s,
      |proxy s e b l - model s (1/b) l| ≤ δ/b^n + intError s e/b^3 := by
  filter_upwards [prime_compare hs he h hd,eventually_ge_atTop 10] with b hc hb l hl
  unfold proxy
  rw [add_comm,← sub_sub_eq_add_sub]
  exact (abs_sub_le _ _ _).trans (add_le_add (hc l hl) (integral_cubic hs he hb hl))

end Dilation
