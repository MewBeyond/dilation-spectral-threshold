import Dilation.PrimeSlice

/-!
Monotonicity turns the counting error into a relative integral error plus a lower
endpoint term.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

/-- Stieltjes comparison by slicing at every height. No derivative of g
is required, and a jump at either endpoint uses the indicated half-open
convention. -/
theorem prime_abel {A B δ : ℝ} {g : ℝ → ℝ}
    (ha : 2 ≤ A) (hab : A ≤ B) (hc : ContinuousOn g (Set.Icc A B))
    (hd : AntitoneOn g (Set.Icc A B)) (hn : ∀ x ∈ Set.Icc A B, 0 ≤ g x)
    (he : ∀ x ∈ Set.Icc A B, |primePi x - Li x| ≤ δ*Li x) :
    |(∑ p ∈ primeBand A B, g p) - ∫ x in A..B, g x * (1/log x)| ≤
      δ*((∫ x in A..B, g x * (1/log x)) + 2*Li A*g A) := by
  have hp : 1 < A := by linarith
  have h₀ : 0 ≤ A := by linarith
  have hh : A ∈ Set.Icc A B := ⟨le_rfl,hab⟩
  have hi : ∀ x ∈ Set.Ioc A B, 0 ≤ g x ∧ g x ≤ g A := fun _ hx =>
    ⟨hn _ (Set.Ioc_subset_Icc_self hx),hd hh (Set.Ioc_subset_Icc_self hx) hx.1.le⟩
  obtain ⟨h₁,e₁⟩ := heads_integral h₀ hab hd hn
  obtain ⟨h₂,e₂⟩ := slice_integral hc hi (interval_li hp (hp.trans_le hab)).1
  let j := heads A B g
  let k := slice g (fun x => 1/log x) A B
  let S := Set.Ioc 0 (g A)
  have hb : ∀ z ∈ S, |j z - k z| ≤ δ*(k z + 2*Li A) := by
    intro z hz
    obtain ⟨t,ht,h⟩ := level_cut hab hc hd hz.2
    unfold j k
    rw [heads_value h₀ ht h,slice_value ha ht h,sub_sub_sub_comm]
    have hh' := abs_sub_le (primePi t-Li t) 0 (primePi A-Li A)
    rw [sub_zero,zero_sub,abs_neg] at hh'
    exact hh'.trans ((add_le_add (he t ht) (he A hh)).trans_eq (by ring))
  rw [intervalIntegral.integral_of_le hab,← e₁,← e₂,← integral_sub h₁ h₂]
  refine abs_integral_le_integral_abs.trans ?_
  have hv : IntegrableOn (fun z => k z + 2*Li A) S :=
    h₂.integrable.add (integrable_const (μ := volume.restrict (Set.Ioc 0 (g A))) (2*Li A))
  refine (setIntegral_mono_on (h₁.integrable.sub' h₂).abs
    (hv.integrable.const_mul δ) measurableSet_Ioc hb).trans_eq ?_
  rw [integral_const_mul,integral_add h₂ (integrable_const (μ := volume.restrict (Set.Ioc 0 (g A))) (2*Li A)),
      setIntegral_const,Real.volume_real_Ioc_of_le (hn A hh),sub_zero,smul_eq_mul]
  ring

end Dilation
