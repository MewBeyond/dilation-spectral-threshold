import Dilation.LayerCDF
import Dilation.PrimeInput

/-!
Exact layer identities for a prime sum and an integral on a half-open interval.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

def primeBand (A B : ℝ) := primesTo B \ primesTo A

variable {A B t z : ℝ} {n : ℕ} {g : ℝ → ℝ}

lemma mem_to (ha : 0 ≤ A) : n ∈ primesTo A ↔ (n:ℝ) ≤ A ∧ Nat.Prime n := by
  rw [primesTo,mem_primes,Nat.le_floor_iff ha]

lemma primesTo_ok (x : ℝ) : Primes (primesTo x) := primes_ok _

lemma band_ok (A B : ℝ) : Primes (primeBand A B) := by
  intro n hn
  exact primesTo_ok _ _ (mem_sdiff.mp hn).1

lemma mem_band (ha : 0 ≤ A) (hb : 0 ≤ B) :
    n ∈ primeBand A B ↔ (n:ℝ) ∈ Set.Ioc A B ∧ Nat.Prime n := by
  rw [primeBand,mem_sdiff,mem_to ha,mem_to hb,Set.mem_Ioc]
  constructor
  · rintro ⟨⟨h,p⟩,hn⟩
    exact ⟨⟨lt_of_not_ge fun hx => hn ⟨hx,p⟩,h⟩,p⟩
  · exact fun h => ⟨⟨h.1.2,h.2⟩,fun hx => h.1.1.not_ge hx.1⟩

lemma primeBand_card (ha : 0 ≤ A) (hab : A ≤ B) :
    ((primeBand A B).card : ℝ) = primePi B - primePi A := by
  have h : primesTo A ⊆ primesTo B := by
    intro n hn
    obtain ⟨h,p⟩ := (mem_to ha).mp hn
    exact (mem_to (ha.trans hab)).mpr ⟨h.trans hab,p⟩
  rw [primeBand,card_sdiff_of_subset h,Nat.cast_sub (card_le_card h)]
  rfl

def heads (A B : ℝ) (g : ℝ → ℝ) (z : ℝ) :=
  ∑ p ∈ primeBand A B, if z ≤ g p then (1:ℝ) else 0

lemma heads_integral (ha : 0 ≤ A) (hab : A ≤ B)
    (hd : AntitoneOn g (Set.Icc A B)) (hn : ∀ x ∈ Set.Icc A B, 0 ≤ g x) :
    IntegrableOn (heads A B g) (Set.Ioc 0 (g A)) ∧
    (∫ z in Set.Ioc 0 (g A), heads A B g z) = ∑ p ∈ primeBand A B, g p := by
  have hi (p : ℕ) (_ : p ∈ primeBand A B) :
      Integrable (fun z => if z ≤ g p then (1:ℝ) else 0)
        (volume.restrict (Set.Ioc 0 (g A))) := by
    simpa [Set.indicator] using (integrable_const (μ := volume.restrict (Set.Ioc 0 (g A)))
      (1:ℝ)).indicator (measurableSet_Iic (a := g p))
  refine ⟨integrable_finset_sum _ hi,?_⟩
  unfold heads
  rw [integral_finset_sum _ hi]
  refine sum_congr rfl fun p hp => ?_
  have h := Set.Ioc_subset_Icc_self ((mem_band ha (ha.trans hab)).mp hp).1
  rw [layer_height 1 (hn _ h) (hd ⟨le_rfl,hab⟩ h h.1),mul_one]

lemma heads_value (ha : 0 ≤ A) (ht : t ∈ Set.Icc A B)
    (h : ∀ x ∈ Set.Icc A B, z ≤ g x ↔ x ≤ t) :
    heads A B g z = primePi t - primePi A := by
  rw [heads, sum_boole,← primeBand_card ha ht.1]
  congr 2
  ext p
  rw [mem_filter,mem_band ha (ha.trans (ht.1.trans ht.2)),mem_band ha (ha.trans ht.1)]
  constructor
  · exact fun k => ⟨⟨k.1.1.1,(h _ (Set.Ioc_subset_Icc_self k.1.1)).mp k.2⟩,k.1.2⟩
  · intro k
    have hh : (p:ℝ) ∈ Set.Ioc A B := ⟨k.1.1,k.1.2.trans ht.2⟩
    exact ⟨⟨hh,k.2⟩,(h _ (Set.Ioc_subset_Icc_self hh)).mpr k.1.2⟩

lemma slice_value (ha : 2 ≤ A) (ht : t ∈ Set.Icc A B)
    (h : ∀ x ∈ Set.Icc A B, z ≤ g x ↔ x ≤ t) :
    slice g (fun x => 1/log x) A B z = Li t - Li A := by
  have he : slice g (fun x => 1/log x) A B z =
      ∫ x in Set.Ioc A B, (Set.Iic t).indicator (fun x => 1/log x) x := by
    refine setIntegral_congr_fun measurableSet_Ioc ?_
    intro x hx
    simp [Set.indicator,h _ (Set.Ioc_subset_Icc_self hx)]
  have hp : 1 < A := by linarith
  rw [he,setIntegral_indicator measurableSet_Iic,Set.Ioc_inter_Iic,inf_eq_right.mpr ht.2,
    ← intervalIntegral.integral_of_le ht.1,eq_sub_iff_add_eq,Li,Li,add_comm]
  exact intervalIntegral.integral_add_adjacent_intervals
    (interval_li (by norm_num) hp) (interval_li hp (hp.trans_le ht.1))

end Dilation
