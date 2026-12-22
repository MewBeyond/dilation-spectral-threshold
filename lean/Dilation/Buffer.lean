import Dilation.Triangle
import Dilation.Copies

/-!
A missed least common multiple forces a large ratio. Compare its kernel with one at a
smaller fixed exponent.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

variable {s a L : ℝ} {m n N : ℕ}

/-- Sacrifice part of the exponent to pay for a common multiple outside
the triangular cutoff. This keeps the loss at bounded log cost. -/
lemma missed_pair (ha : 0 < s-a) (hN : 0 < N)
    (hm : 0 < m) (hn : 0 < n) (hu : log m ≤ L) (hv : log n ≤ L) :
    G s m n ≤ divGram s N m n + exp (-2*(s-a)*(log N-L)) * G a m n := by
  by_cases h : Nat.lcm m n ≤ N
  · exact le_add_of_le_of_nonneg (divGram_lower s hm hn h)
      (mul_pos (exp_pos _) (G_pos _ _ _)).le
  apply le_add_of_nonneg_of_le (divGram_nn _ _ _ _)
  rw [G_lcm s hm hn,G_lcm a hm hn,← exp_add,exp_le_exp]
  have hc := log_le_log (Nat.cast_pos.mpr hN) (Nat.cast_le.mpr (le_of_not_ge h))
  nlinarith only [mul_nonneg ha.le
    (show 0 ≤ 2*(log (Nat.lcm m n) - log N)+(L-log m)+(L-log n) by linarith)]

lemma Block.le_edge (V : Block) (hs : 0 < s) (hN : 0 < N) (hc : V.capped (log N)) :
    V.energy s ≤ edge s N := by
  let j (i : V.I) : Idx N := ⟨V.idx i,mem_segment.mpr ⟨V.pos i,by
    have hw := (log_le_log_iff (Nat.cast_pos.mpr (V.pos i)) (Nat.cast_pos.mpr hN)).mp (hc i)
    exact_mod_cast hw⟩⟩
  have hj : Function.Injective j := fun _ _ he => V.inj (congrArg Subtype.val he)
  have h := matrix_bound s N (pad j V.coeff)
  rw [pad_form hj,pad_mass hj] at h
  exact h.trans (mul_le_of_le_one_right (edge_pos hs hN).le V.unit)

lemma buffer_block (ha : 0 < a) (hsa : a < s) (hN : 0 < N) (hL : L ≤ log N)
    (hb : log (edge a N) ≤ 2*(s-a)*(log N-L)) (V : Block) (hc : V.capped L) :
    V.energy s ≤ ‖D s N‖^2 + 1 := by
  have hc' : V.capped (log N) := fun i => (hc i).trans hL
  let x := exp (-2*(s-a)*(log N-L))
  have h' : x * V.energy a ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left ((V.le_edge ha hN hc').trans
      ((log_le_iff_le_exp (edge_pos ha hN)).mp hb)) (exp_pos _).le).trans ?_
    rw [← exp_add,exp_le_one_iff]
    linarith
  apply le_trans _ (add_le_add (D_block V s hc' hN) h')
  unfold Block.energy form
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [mul_left_comm x,← mul_add]
  exact mul_le_mul_of_nonneg_left
    (missed_pair (sub_pos.mpr hsa) hN (V.pos i) (V.pos j) (hc i) (hc j))
      (mul_nonneg (V.nn i) (V.nn j))

lemma D_one (s : ℝ) (hN : 0 < N) : 1 ≤ ‖D s N‖ := by
  let j : Idx N := ⟨1,mem_segment.mpr ⟨by decide,hN⟩⟩
  let x := fun i => if i = j then (1:ℝ) else 0
  have h := divGram_apply s x
  have hu : 1 ≤ divGram s N j.val j.val := by
    simpa only [G_self] using divGram_lower (N := N) s (idx_pos j) (idx_pos j) (by
      rw [Nat.lcm_self]; exact idx_le j)
  have hx : form (fun i k : Idx N => divGram s N i.val k.val) x = divGram s N j.val j.val := by
    simp [form,x]
  rw [hx,show mass x = 1 by simp [mass,x],mul_one] at h
  nlinarith [norm_nonneg (D s N)]

end Dilation
