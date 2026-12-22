import Dilation.EnvelopeIntegral

/-!
The omitted ends of the transformed interval contribute exponentially little in the log-
log variable.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

structure Narrow (e : ℝ) : Prop where
  pos : 0 < e
  le : e ≤ 1/10

def major (s : ℝ) := ∫ u, envelope s u

variable {e s b l u m : ℝ}

lemma major_nn (s : ℝ) : 0 ≤ major s := integral_nonneg (envelope_nn s)

lemma tail_weight (hs : RangeOK s) (hl : l ∈ prices s) (hb : 1 ≤ b)
    (hm : 0 < m) (hu : m ≤ |u|) :
    |weight s b u * density s l u| ≤ (20/m^3) * envelope s u := by
  rw [abs_mul, abs_of_pos (density_pos _ _ _)]
  apply le_trans (mul_le_mul_of_nonneg_right (weight_bound hs hb u) (density_pos _ _ _).le)
  unfold envelope
  rw [← mul_assoc]
  refine mul_le_mul ?_ (density_anti s u hl.1) (density_pos _ _ _).le (by positivity)
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  have h : m ≤ 1+|u| := by linarith
  calc
    _ ≤ 20*(1+|u|)^2*(1+|u|)^3 := by gcongr
    _ = _ := by ring

lemma outside_integral {f g : ℝ → ℝ} {x y D : ℝ} (hf : Integrable f)
    (hg : Integrable g) (hn : ∀ t, 0 ≤ g t) (hd : 0 ≤ D) (hxy : x ≤ y)
    (hb : ∀ t ∉ Set.Ioc x y, |f t| ≤ D*g t) :
    |(∫ t in x..y, f t) - ∫ t, f t| ≤ D * ∫ t, g t := by
  rw [intervalIntegral.integral_of_le hxy,← integral_add_compl measurableSet_Ioc hf,
    sub_add_cancel_left,abs_neg]
  refine abs_integral_le_integral_abs.trans ?_
  refine le_trans (setIntegral_mono_on hf.abs.integrableOn (hg.const_mul D).integrableOn
    measurableSet_Ioc.compl hb) ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (setIntegral_le_integral hg (ae_of_all _ hn)) hd

def band (e b : ℝ) := Set.Icc (-(e*b)) (e*b)

lemma Narrow.in_band (he : Narrow e) (hb : 0 < b) (hz : u ∈ band e b) :
    |u| ≤ b/10 := by
  have h : |u| ≤ e*b := abs_le.mpr hz
  nlinarith [he.le]

lemma Narrow.band_pos (he : Narrow e) (hb : 0 < b) (hz : u ∈ band e b) :
    0 < b+u := by
  linarith [he.in_band hb hz,neg_le_abs u]

lemma Narrow.endpoint (he : Narrow e) (hb : 0 < b) : -(e*b) ≤ e*b :=
  neg_le_self (mul_pos he.pos hb).le

lemma warped_band (hs : RangeOK s) (he : Narrow e) (hb : 0 < b) :
    U s b (-(e*b)) ≤ -(e*b) ∧ e*b ≤ U s b (e*b) :=
  ⟨U_left hs hb (he.band_pos hb ⟨le_rfl,he.endpoint hb⟩) (neg_nonpos.mpr (mul_pos he.pos hb).le),
    U_right hs hb (mul_pos he.pos hb).le⟩

lemma weight_tail_bound (hs : RangeOK s) (hl : l ∈ prices s) (he : Narrow e) (hb : 1 ≤ b) :
    |(∫ u in U s b (-(e*b))..U s b (e*b), weight s b u * density s l u) -
      (model s (1/b) l - exp l)| ≤ (20/e^3 * major s)/b^3 := by
  obtain ⟨hi,hv⟩ := weight_value hs b l
  have hp : 0 < b := by linarith
  have h := warped_band hs he hp
  have hm := mul_pos he.pos hp
  rw [← hv,show 20/e^3*major s/b^3 = 20/(e*b)^3*major s by ring]
  refine outside_integral hi (envelope_integrable hs) (envelope_nn s) (by positivity)
    (h.1.trans ((he.endpoint hp).trans h.2)) fun t hn => tail_weight hs hl hb hm ?_
  by_contra! ht
  have ha := abs_lt.mp ht
  exact hn ⟨h.1.trans_lt ha.1,ha.2.le.trans h.2⟩

end Dilation
