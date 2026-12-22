import Dilation.Lot

/-!
Ordered frequency assignments agree on overlaps and determine a single admissible
function with a uniform Fourier bound.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

variable {V : ℕ → Lot} {s : ℝ}

lemma Ordered.complete (ho : Ordered V) (hc : ∀ j, (V j).Coherent s)
    (hi : ∀ j i, ((V j).idx i).primeFactors ⊆ Ioc (V j).lo (V j).hi) :
    ∃ c, ∀ j, (V j).Compatible s c := by
  classical
  let c := fun m : ℕ => if h : ∃ j, m ∈ (V j).modes then (V h.choose).freq m else 0
  have he : Envelope s 1 c := by
    intro m _
    unfold c
    split
    · next h => exact ((hc h.choose).2.2 m h.choose_spec).2.1
    · simp [le_of_lt (decay_pos _ _)]
  refine ⟨c,fun j => ⟨he,?_,?_⟩⟩
  · intro m hm
    have h : ∃ j, m ∈ (V j).modes := ⟨j,hm⟩
    rw [show c m = (V h.choose).freq m by exact dif_pos h]
    by_cases h₁ : m = 1
    · subst m;rw [(hc _).2.1,(hc _).2.1]
    have hp := ((hc j).2.2 m hm).1
    obtain ⟨p,pp⟩ := Nat.nonempty_primeFactors.mpr (by omega : 1 < m)
    rw [ho.unique (((hc h.choose).2.2 m h.choose_spec).2.2 pp) (((hc j).2.2 m hm).2.2 pp)]
  · intro m hp hm hn i
    have h : ∃ j, m ∈ (V j).modes := by
      by_contra h
      exact hn (dif_neg h)
    obtain ⟨k,hk⟩ := h
    refine Nat.coprime_of_dvd fun p pp hd hd' => ?_
    have heq := ho.unique (((hc k).2.2 m hk).2.2
      (Nat.mem_primeFactors.mpr ⟨pp,hd,hp.ne'⟩))
      (hi j i (Nat.mem_primeFactors.mpr ⟨pp,hd',((V j).pos i).ne'⟩))
    exact hm (heq ▸ hk)

def smallFee (j : ℕ) : ℝ := (1/16)^j

lemma smallFee_pos (j : ℕ) : 0 < smallFee j := by unfold smallFee;positivity

lemma Ordered.realization (ho : Ordered V) (hs : RangeOK s) (r : Rule)
    (h : ∀ j, (V j).Accept s (smallFee j) r) :
    ∃ f, Admissible s f ∧ (r = .cosine → IsCosine s f) ∧
      ∀ j, power (fun x => (V j).actual f x - (V j).proxy x) ≤ smallFee j := by
  cases r with
  | cosine =>
    obtain ⟨f,hf⟩ := cosine_exists hs
    exact ⟨f,hf.admissible,fun _ => hf, fun j => h j f hf⟩
  | adaptive =>
    obtain ⟨c,hc⟩ := ho.complete (fun j => (h j).1) (fun j => (h j).2.1)
    obtain ⟨f,hf⟩ := (hc 0).1.synth hs
    exact ⟨f,hf.admissible zero_le_one (hc 0).1,(by intro he;cases he),
      fun j => (h j).2.2 c f (hc j) hf⟩

end Dilation
