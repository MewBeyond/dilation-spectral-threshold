import Dilation.Independent
import Dilation.Pencil

/-!
Normalize each local double sum to a law on pairs. The marginal mean differs
controllably from that under squared coordinates.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

variable {d : ℕ} {v : Vec d} {z : ℝ}

abbrev Pair (d : ℕ) := Fin (d+1) × Fin (d+1)

def pairLaw (z : ℝ) (v : Vec d) (ij : Pair d) :=
  v ij.1 * v ij.2 * chain d z ij.1 ij.2 / form (chain d z) v

def pairMean (z : ℝ) (v : Vec d) := ∑ u : Pair d, pairLaw z v u * u.1.val

lemma Ray.pair (hv : Ray v) (hz : 0 ≤ z) (hz1 : z < 1) : Law (pairLaw z v) := by
  have p : 0 < form (chain d z) v := zero_lt_one.trans_le (hv.chain_first hz hz1).1
  constructor
  · exact fun u => div_nonneg (mul_nonneg (mul_nonneg (hv.nn _) (hv.nn _))
      (chain_nn hz _ _)) p.le
  · simp only [pairLaw, Fintype.sum_prod_type, ← sum_div]
    exact div_self p.ne'

lemma pairMean_swap (z : ℝ) (v : Vec d) :
    ∑ u : Pair d, pairLaw z v u * u.2.val = pairMean z v := by
  rw [← (Equiv.prodComm _ _).sum_comp]
  unfold pairMean
  apply sum_congr rfl
  intro i _
  simp only [pairLaw,Equiv.prodComm_apply,Prod.fst_swap,Prod.snd_swap]
  rw [mul_comm (v i.2), chain_symm]

lemma law_shift {ι : Type*} [Fintype ι] {m : ι → ℝ} (h : Law m)
    (a : ι → ℝ) (c : ℝ) :
    ∑ i, m i * (a i - c) = (∑ i, m i * a i) - c := by
  simp only [mul_sub,sum_sub_distrib,← sum_mul,h.one,one_mul]

lemma pairMean_gap (hv : Ray v) (hz : 0 ≤ z) (hz1 : z < 1) :
    |pairMean z v - cost v| ≤ d * (2*z/(1-z)) := by
  let Q := form (chain d z) v
  have q0 : 1 ≤ Q := (hv.chain_first hz hz1).1
  have q1 : 0 < Q := by linarith
  let f (ij : Pair d) := v ij.1 * v ij.2 * chain d z ij.1 ij.2
  let g (ij : Pair d) := if ij.1=ij.2 then v ij.1 ^ 2 else 0
  have hg (ij) : g ij ≤ f ij := by
    unfold g f
    split
    next h => rw [h,chain_diag,mul_one,sq]
    next => exact mul_nonneg (mul_nonneg (hv.nn _) (hv.nn _)) (chain_nn hz _ _)
  have hf : ∑ ij, f ij = Q := by rw [Fintype.sum_prod_type]; rfl
  have h1 : ∑ ij, g ij = 1 := by simpa [g,Fintype.sum_prod_type] using hv.one
  have h2 : ∑ ij, g ij * ((ij.1.val:ℝ)-cost v) = 0 := by
    rw [law_shift (m:=g) ⟨fun ij => by unfold g;split <;> positivity,h1⟩ (fun ij => ij.1.val)]
    simp [g,Fintype.sum_prod_type,cost,mul_comm]
  have H : pairMean z v - cost v =
      (∑ ij, (f ij-g ij) * ((ij.1.val:ℝ)-cost v)) / Q := by
    simp only [sub_mul, sum_sub_distrib, h2, sub_zero]
    rw [pairMean,← law_shift (hv.pair hz hz1) (fun ij => (ij.1.val:ℝ)) (cost v)]
    simp only [pairLaw,f,Q,div_mul_eq_mul_div, sum_div]
  have hc := cost_le v
  rw [hv.one,mul_one] at hc
  rw [H,abs_div,abs_of_pos q1,div_le_iff₀ q1]
  refine le_trans (abs_sum_le_sum_abs _ _) ?_
  calc
    _ ≤ ∑ ij, (f ij-g ij) * d := by
      apply sum_le_sum
      intro ij _
      rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr (hg ij))]
      apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (hg ij))
      have hh : (ij.1.val:ℝ) ≤ d := by exact_mod_cast Nat.le_of_lt_succ ij.1.isLt
      have hl : 0 ≤ (ij.1.val:ℝ) := by positivity
      exact abs_le.mpr ⟨by linarith, by linarith [cost_nn v]⟩
    _ ≤ _ := by
      rw [← sum_mul,sum_sub_distrib,hf,h1,mul_comm (Q-1),mul_assoc]
      have hh : Q ≤ 1+2*z/(1-z) := (hv.chain_first hz hz1).2
      have : 0 < 1-z := sub_pos.mpr hz1
      exact mul_le_mul_of_nonneg_left
        ((show Q-1 ≤ 2*z/(1-z) by linarith).trans
          (le_mul_of_one_le_right (by positivity) q0)) (by positivity)

end Dilation
