import Dilation.Witness

/-!
Quantitative and qualitative versions of the same comparison with the scalar minimum.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

structure Enclose (s e b m r : ℝ) : Prop where
  lower : Attain s e b (m-r)
  upper : ∀ N : ℕ, 0 < N → log N ≤ exp b →
    log (edge s N) ≤ tau s b * (m+r)

variable {e b s m r : ℝ}

lemma Enclose.edge_error (h : Enclose s e b m r) (hb : 0 < b)
    {N : ℕ} (hn : 0 < N) (hN : log N = exp b) :
    |log (edge s N) / tau s b - m| ≤ r := by
  have hv := (le_div_iff₀ (tau_pos s hb)).mpr
    (by rw [mul_comm];exact h.lower.edge hN.ge : (m-r)*tau s b ≤ log (edge s N))
  have hu := (div_le_iff₀ (tau_pos s hb)).mpr
    ((h.upper N hn hN.le).trans_eq (mul_comm _ _))
  rw [abs_le]
  constructor <;> linarith

theorem sandwich (hs : RangeOK s) (he : Narrow e) {n : ℕ} (h : Precision n) :
    ∃ R > 0, ∀ δ > 0, ∀ᶠ b in atTop,
      Enclose s e b (optimum s (1/b)) (δ/b^n+R/b^3) := by
  obtain ⟨W,hw,hW⟩ := model_min hs
  have hI := intError_nn s he
  refine ⟨W+intError s e+3,by positivity,fun δ hδ => ?_⟩
  filter_upwards [finite_lower hs he h.zero,finite_upper hs he,
    proxy_estimate hs he h hδ,one_over_top.eventually hW,eventually_gt_atTop 0]
    with b h₁ h₂ h₃ h₄ hb
  obtain ⟨⟨hl,hu⟩,hd⟩ := h₄
  rw [one_div,inv_pow] at hu
  constructor
  · have hv : ∀ l ∈ prices s, optimum s (1/b) - (δ/b^n+(W+intError s e)/b^3)
        ≤ proxy s e b l := by
      intro l ht
      have hm := hd l ht
      have hp := (abs_le.mp (h₃ l ht)).1
      rw [one_div b,inv_pow] at hm
      simp only [one_div b, div_eq_mul_inv] at hp hm ⊢
      linarith
    refine (h₁ _ hv).weaken hb (le_of_eq ?_)
    ring
  · intro N hn hN
    refine (h₂ _ hl N hn hN).trans (mul_le_mul_of_nonneg_left ?_ (tau_pos s hb).le)
    have hp := (abs_le.mp (h₃ _ hl)).2
    simp only [one_div b, div_eq_mul_inv] at hp hu ⊢
    linarith

theorem leading_window (hs : RangeOK s) (he : Narrow e) (h : PNT) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ b in atTop, Enclose s e b (C s) δ := by
  obtain ⟨R,_,h⟩ := sandwich hs he h.precision
  have hp : 0 < δ/3 := by positivity
  filter_upwards [h _ hp,Metric.tendsto_nhds.mp (optimum_tends s) _ hp,
    (cube_vanish R).eventually (gt_mem_nhds hp),eventually_gt_atTop 0] with b hv hm he' hb
  rw [pow_zero,div_one] at hv
  rw [Real.dist_eq,abs_lt] at hm
  exact ⟨hv.lower.weaken hb (by linarith),fun N hn hN =>
    (hv.upper N hn hN).trans (mul_le_mul_of_nonneg_left (by linarith) (tau_pos _ hb).le)⟩

theorem sharp_window (hs : RangeOK s) (he : Narrow e) (h : QuantPNT) :
    ∃ R > 0, ∀ᶠ b in atTop, Enclose s e b (optimum s (1/b)) (R/b^3) := by
  obtain ⟨R,hR,h⟩ := sandwich hs he (h.precision 3)
  refine ⟨1+R,by positivity,?_⟩
  simpa only [add_div] using h 1 zero_lt_one

end Dilation
