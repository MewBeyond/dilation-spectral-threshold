import Dilation.Base

/-!
Slice a decreasing function at horizontal levels. Endpoint choices at jumps are handled
before integration.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

variable {A B T z : ℝ} {g : ℝ → ℝ}

lemma level_cut (hab : A ≤ B) (hc : ContinuousOn g (Set.Icc A B))
    (hd : AntitoneOn g (Set.Icc A B)) (hz : z ≤ g A) :
    ∃ t ∈ Set.Icc A B, ∀ x ∈ Set.Icc A B, z ≤ g x ↔ x ≤ t := by
  have hk : IsCompact {x : Set.Icc A B | z ≤ g x} :=
    (isClosed_le continuous_const (continuousOn_iff_continuous_restrict.mp hc)).isCompact
  obtain ⟨t,ht,hm⟩ := hk.exists_isMaxOn ⟨⟨A,le_rfl,hab⟩,hz⟩ continuous_subtype_val.continuousOn
  exact ⟨t,t.property,fun x hx => ⟨fun h => hm (a := (⟨x,hx⟩ : Set.Icc A B)) h,fun h =>
    (show z ≤ g t from ht).trans (hd hx t.property h)⟩⟩

lemma layer_height (a : ℝ) (hz : 0 ≤ z) (ht : z ≤ T) :
    (∫ y in Set.Ioc (0:ℝ) T, if y ≤ z then a else 0) = z*a := by
  have he : (fun y => if y ≤ z then a else 0) = (Set.Iic z).indicator (fun _ => a) := by
    ext y
    simp [Set.indicator]
  rw [he,setIntegral_indicator measurableSet_Iic,Set.Ioc_inter_Iic,inf_eq_right.mpr ht,
    setIntegral_const,Real.volume_real_Ioc_of_le hz,sub_zero,smul_eq_mul]

def slice (g w : ℝ → ℝ) (A B z : ℝ) :=
  ∫ x in Set.Ioc A B, if z ≤ g x then w x else 0

lemma slice_integral {w : ℝ → ℝ} (hc : ContinuousOn g (Set.Icc A B))
    (hb : ∀ x ∈ Set.Ioc A B, 0 ≤ g x ∧ g x ≤ T)
    (hw : IntegrableOn w (Set.Ioc A B)) :
    IntegrableOn (slice g w A B) (Set.Ioc 0 T) ∧
      (∫ z in Set.Ioc 0 T, slice g w A B z) = ∫ x in Set.Ioc A B, g x*w x := by
  classical
  let S := Set.Icc A B
  let f := S.piecewise g (fun _ => 0)
  have hf : Measurable f := hc.measurable_piecewise continuousOn_const measurableSet_Icc
  have he : ∀ x ∈ Set.Ioc A B, f x = g x := fun _ h =>
    Set.piecewise_eq_of_mem _ _ _ (Set.Ioc_subset_Icc_self h)
  let ν := (volume : Measure ℝ).restrict (Set.Ioc (0:ℝ) T)
  let μ := (volume : Measure ℝ).restrict (Set.Ioc A B)
  let k := fun x y => if y ≤ f x then w x else 0
  have hi : Integrable (Function.uncurry k) (μ.prod ν) := by
    have hu := (hw.integrable.comp_fst ν).indicator
      (measurableSet_le measurable_snd (hf.comp measurable_fst))
    exact hu.congr (ae_of_all _ fun p => by simp [Function.uncurry,k,Set.indicator])
  have hv : (fun y => ∫ x, k x y ∂μ) = slice g w A B := by
    funext y
    refine setIntegral_congr_fun measurableSet_Ioc ?_
    intro x hx
    simp only [k,he x hx]
  rw [← hv]
  refine ⟨hi.integral_prod_right,?_⟩
  rw [← integral_integral_swap hi]
  refine setIntegral_congr_fun measurableSet_Ioc ?_
  intro x hx
  simp only [k,he x hx]
  exact layer_height _ (hb _ hx).1 (hb _ hx).2

end Dilation
