import Dilation.Joint
import Dilation.Tensor

/-!
Both log indices must survive the cut. Separate bounds for the two marginals suffice
even though the two indices are dependent.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}

/-- Identify an array of exponent pairs with the pair of arrays. -/
abbrev splitPair (ι : Type*) (d : ℕ) :
    (ι → Pair d) ≃ (ι → Fin (d+1)) × (ι → Fin (d+1)) :=
  Equiv.arrowProdEquivProdArrow ι _ _

def tax (l : ι → ℝ) (a : ι → Fin (d+1)) := ∑ i, l i * (a i).val

def centre (l z : ι → ℝ) (v : ι → Vec d) := ∑ i, l i * pairMean (z i) (v i)

def jointPair (z : ι → ℝ) (v : ι → Vec d) :=
  joint (fun i => pairLaw (z i) (v i))

variable {v : ι → Vec d} {z : ι → ℝ}

lemma pair_variance (hv : ∀ i, Ray (v i)) (hz : ∀ i, 0 ≤ z i) (hz1 : ∀ i, z i < 1)
    (l : ι → ℝ) (hl : ∀ i, 0 ≤ l i)
    (p : Pair d → Fin (d+1))
    (hp : ∀ i, ∑ j, pairLaw (z i) (v i) j * (p j).val = pairMean (z i) (v i)) :
    ∑ a, jointPair z v a * (tax l (fun i => p (a i)) - centre l z v)^2 ≤
      ∑ i, (l i * d)^2 := by
  refine variance_le (fun i => (hv i).pair (hz i) (hz1 i))
    (fun i j => l i * (p j).val) (fun i => l i * pairMean (z i) (v i)) _ ?_ ?_
  · intro i
    dsimp only
    rw [← hp i, mul_sum]
    exact sum_congr rfl fun j _ => by ring
  · intro i j
    dsimp only
    rw [abs_of_nonneg (mul_nonneg (hl i) (by positivity))]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_of_lt_succ (p j).isLt) (hl i)

def jointPrice (z : ι → ℝ) (v : ι → Vec d) := ∏ i, form (chain d (z i)) (v i)

omit [DecidableEq ι] in
lemma price_pos (hv : ∀ i, Ray (v i)) (hz : ∀ i, 0 ≤ z i) (hz1 : ∀ i, z i < 1) :
    0 < jointPrice z v :=
  prod_pos fun i _ => zero_lt_one.trans_le ((hv i).chain_first (hz i) (hz1 i)).1

def keep {α : Type*} (S : α → Prop) [DecidablePred S] (x : α → ℝ) (a : α) :=
  if S a then x a else 0

lemma keep_pair (z : ι → ℝ) (v : ι → Vec d)
    (S : (ι → Fin (d+1)) → Prop) [DecidablePred S] :
    form (tensor fun i => chain d (z i)) (keep S (joint v)) / jointPrice z v =
      ∑ a, if S ((splitPair ι d a).1) ∧ S ((splitPair ι d a).2) then jointPair z v a else 0 := by
  rw [← (splitPair ι d).symm.sum_comp,Fintype.sum_prod_type]
  simp only [Equiv.apply_symm_apply,form,sum_div]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  rw [keep,keep]
  by_cases ha : S a <;> by_cases hb : S b <;> simp [ha,hb]
  simp only [tensor,jointPrice,jointPair,joint,pairLaw,prod_div_distrib,prod_mul_distrib]
  rfl

omit [DecidableEq ι] in
lemma two_tails {W : ι → ℝ} (h : Law W) (X Y : ι → ℝ)
    {r : ℝ} (hr : 0 < r) {u : ℝ}
    (hx : 2 * (∑ i, W i * (X i)^2) ≤ u*r^2)
    (hy : 2 * (∑ i, W i * (Y i)^2) ≤ u*r^2)
    (S : ι → Prop) [DecidablePred S]
    (hs : ∀ i, |X i| < r → |Y i| < r → S i) :
    1-u ≤ ∑ i, if S i then W i else 0 := by
  have H : (1 - (∑ i, if S i then W i else 0)) * r^2 ≤
      (∑ i, W i * (X i)^2) + (∑ i, W i * (Y i)^2) := by
    rw [← h.one, ← sum_sub_distrib,sum_mul,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    rw [← mul_add]
    split
    next => rw [sub_self,zero_mul];exact mul_nonneg (h.nn i) (by positivity)
    next h0 =>
      rw [sub_zero]
      apply mul_le_mul_of_nonneg_left _ (h.nn i)
      have H' {a : ℝ} (h : r ≤ |a|) : r^2 ≤ a^2 :=
        (pow_le_pow_left₀ hr.le h 2).trans_eq (sq_abs _)
      rcases lt_or_ge |X i| r with hxi|hxi
      · exact (H' (not_lt.mp (fun p => h0 (hs i hxi p)))).trans
          (le_add_of_nonneg_left (sq_nonneg _))
      · exact (H' hxi).trans (le_add_of_nonneg_right (sq_nonneg _))
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hr)
  linarith only [H,hx,hy]

theorem pair_projection (hv : ∀ i, Ray (v i)) (hz : ∀ i, 0 ≤ z i) (hz1 : ∀ i, z i < 1)
    (l : ι → ℝ) (hl : ∀ i, 0 ≤ l i) {r : ℝ} (hr : 0 < r)
    {u : ℝ} (hσ : 2 * ∑ i, (l i * d)^2 ≤ u*r^2)
    (S : (ι → Fin (d+1)) → Prop) [DecidablePred S]
    (hs : ∀ a, |tax l a - centre l z v| < r → S a) :
    (1-u) * jointPrice z v ≤ form (tensor fun i => chain d (z i)) (keep S (joint v)) := by
  have h := two_tails (independent (fun i => (hv i).pair (hz i) (hz1 i)))
    (fun a => tax l (fun i => (a i).1) - centre l z v)
    (fun a => tax l (fun i => (a i).2) - centre l z v) hr
    ((mul_le_mul_of_nonneg_left (pair_variance hv hz hz1 l hl Prod.fst (fun _ => rfl))
      (by norm_num : (0:ℝ) ≤ 2)).trans hσ)
    ((mul_le_mul_of_nonneg_left (pair_variance hv hz hz1 l hl Prod.snd (fun i => pairMean_swap _ _))
      (by norm_num : (0:ℝ) ≤ 2)).trans hσ)
    (fun a => S ((splitPair ι d a).1) ∧ S ((splitPair ι d a).2))
    (fun _ hx hy => ⟨hs _ hx,hs _ hy⟩)
  have t := keep_pair z v S
  have c := h.trans_eq t.symm
  exact (le_div_iff₀ (price_pos hv hz hz1)).mp c

lemma mass_joint (hv : ∀ i, Ray (v i)) : mass (joint v) = 1 := by
  simpa only [mass,joint,← prod_pow] using
    (independent (w:=fun i a => (v i a)^2)
      (fun i => ⟨fun _ => sq_nonneg _,(hv i).one⟩)).one

omit [DecidableEq ι] in
lemma mass_keep (x : ι → ℝ) (S : ι → Prop) [DecidablePred S] :
    mass (keep S x) ≤ mass x := by
  apply sum_le_sum
  intro i _
  rw [keep]
  split
  · exact le_rfl
  · simp; positivity

omit [DecidableEq ι] in
lemma centre_gap (hv : ∀ i, Ray (v i)) (hz : ∀ i, 0 ≤ z i) (hz1 : ∀ i, z i < 1)
    (l : ι → ℝ) (hl : ∀ i, 0 ≤ l i) :
    |centre l z v - ∑ i, l i * cost (v i)| ≤
    ∑ i, l i * (d * (2 * z i / (1 - z i))) := by
  rw [centre,← sum_sub_distrib]
  refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun i _ => ?_)
  rw [← mul_sub,abs_mul,abs_of_nonneg (hl i)]
  exact mul_le_mul_of_nonneg_left (pairMean_gap (hv i) (hz i) (hz1 i)) (hl i)

omit [DecidableEq ι] in
lemma log_price (hv : ∀ i, Ray (v i)) (hz : ∀ i, 0 ≤ z i) (hz1 : ∀ i, z i < 1) :
    (∑ i, z i * step (v i)) - 4 * (∑ i, z i ^ 2) ≤ log (jointPrice z v) := by
  rw [jointPrice, log_prod _ _ (fun i _ =>
    (zero_lt_one.trans_le ((hv i).chain_first (hz i) (hz1 i)).1).ne'),mul_sum,
    ← sum_sub_distrib]
  exact sum_le_sum fun i _ => (hv i).chain_log (hz i) (hz1 i)

end Dilation
