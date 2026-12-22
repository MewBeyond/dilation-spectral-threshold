import Dilation.DivisorGram

/-!
Bound the finite Fourier overlap by summing over common multiples and retain the least
common multiple for the reverse test.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

def overlap (s : ℝ) (S : Finset ℕ) (m n : ℕ) :=
  ∑ j ∈ S, ∑ k ∈ S, if m*j = n*k then decay s j * decay s k else 0

variable {s : ℝ} {m n N : ℕ}

lemma overlap_upper (hs : RangeOK s) (N : ℕ) (hm : 0 < m) (hn : 0 < n) :
    overlap s (segment N) m n ≤ G s m n * zetaBound s := by
  let S := ((segment N) ×ˢ (segment N)).filter (fun p => m*p.1 = n*p.2)
  let g := fun p : ℕ × ℕ => m*p.1
  have e (p) (hp : p ∈ S) : g p = n*p.2 := (mem_filter.mp hp).2
  have h : Set.InjOn g S := by
    intro p hp q hq he
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left hm he)
      (Nat.eq_of_mul_eq_mul_left hn ((e p hp).symm.trans (he.trans (e q hq))))
  have h' (p) (hp : p ∈ S) : p.1 ∈ segment N ∧ p.2 ∈ segment N :=
    mem_product.mp (mem_filter.mp hp).1
  have hk : S.image g ⊆ segment (m*N) := by
    intro k h'
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h'
    obtain ⟨hp₁,hp₂⟩ := mem_segment.mp (mem_product.mp (mem_filter.mp hp).1).1
    exact mem_segment.mpr ⟨Nat.mul_pos hm hp₁,Nat.mul_le_mul_left _ hp₂⟩
  let w := fun k => divWeight s m k * divWeight s n k
  calc
    overlap s (segment N) m n = ∑ k ∈ S.image g, w k := by
      rw [overlap,← sum_product',sum_image h,← sum_filter]
      refine sum_congr rfl fun p hp => ?_
      change _ = divWeight s m (m*p.1) * divWeight s n (g p)
      rw [e p hp, divWeight_mul s hm (mem_segment.mp (h' p hp).1).1,
        divWeight_mul s hn (mem_segment.mp (h' p hp).2).1]
    _ ≤ ∑ k ∈ segment (m*N), w k := sum_le_sum_of_subset_of_nonneg hk
        (fun _ _ _ => mul_nonneg (divWeight_nn ..) (divWeight_nn ..))
    _ = divGram s (m*N) m n := (sum_attach _ w).symm
    _ ≤ _ := divGram_upper hs _ hm hn

lemma lcm_index (hm : 0 < m) (hn : 0 < n) :
    0 < m.lcm n / m ∧ m.lcm n / m ≤ n :=
  ⟨Nat.div_pos (Nat.le_of_dvd (Nat.lcm_pos hm hn) (Nat.dvd_lcm_left ..)) hm,
    Nat.div_le_of_le_mul (Nat.le_of_dvd (Nat.mul_pos hm hn) (Nat.lcm_dvd_mul ..))⟩

lemma overlap_lower (s : ℝ) (hm : 0 < m) (hn : 0 < n) {S : Finset ℕ}
    (h : m.lcm n / m ∈ S) (h' : n.lcm m / n ∈ S) :
    G s m n ≤ overlap s S m n := by
  have ha (j k : ℕ) : 0 ≤ if m*j = n*k then decay s j * decay s k else 0 :=
    ite_nonneg (mul_nonneg (decay_pos ..).le (decay_pos ..).le) le_rfl
  have he : m*(m.lcm n / m) = m.lcm n := Nat.mul_div_cancel' (Nat.dvd_lcm_left ..)
  have he' : n*(n.lcm m / n) = m.lcm n :=
    (Nat.mul_div_cancel' (Nat.dvd_lcm_left ..)).trans (Nat.lcm_comm ..)
  unfold overlap
  refine le_trans ?_ (single_le_sum (fun j _ => sum_nonneg fun k _ => ha j k) h)
  refine le_trans ?_ (single_le_sum (fun k _ => ha _ k) h')
  rw [if_pos (he.trans he'.symm),← divWeight_mul s hm (lcm_index hm hn).1,
    ← divWeight_mul s hn (lcm_index hn hm).1,he,he',divWeight_product s hm hn,divWeight_diag,mul_one]

end Dilation
