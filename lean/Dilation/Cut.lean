import Dilation.Jacobi

/-!
Sliding windows count each retained site one more time than its adjacent edges. Moving
the window to zero only decreases the site moment.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

variable {d D : ℕ}

def piece (D t : ℕ) (x : Vec d) : Vec D := fun j =>
  if h : j.val + (t-D) ≤ d ∧ j.val + (t-D) ≤ t then
    x ⟨j.val + (t-D),by omega⟩ else 0

lemma piece_nn {x : Vec d} (h : Ray x) (D t : ℕ) : ∀ j, 0 ≤ piece D t x j := by
  intro j
  unfold piece
  split
  · exact h.nn _
  · exact le_rfl

lemma slide {a b z : ℕ} (t : ℕ) (hb : b + z = D+1)
    (u : Fin a → ℝ) (v : Fin b → ℝ)
    (inside : ∀ (j : Fin b) (hj : j.val+(t-D) < a) (_ : j.val+(t-D)+z ≤ t),
      v j = u ⟨j.val+(t-D),hj⟩)
    (outside : ∀ j : Fin b, ¬(j.val+(t-D) < a ∧ j.val+(t-D)+z ≤ t) → v j = 0) :
    ∑ j, v j = ∑ i : Fin a, if i.val+z ≤ t ∧ t ≤ i.val+D then u i else 0 := by
  rw [← sum_filter]
  let good (j : Fin b) := j.val+(t-D) < a ∧ j.val+(t-D)+z ≤ t
  haveI : DecidablePred good := fun _ => inferInstanceAs (Decidable (_ ∧ _))
  rw [← sum_filter_of_ne (s:=univ) (p:=good) (f:=v)
    (fun i _ hi => by by_contra h; exact hi (outside i h))]
  refine sum_bij' (fun j hj => (⟨j.val+(t-D),(mem_filter.mp hj).2.1⟩ : Fin a))
    (fun i hi => (⟨i.val-(t-D), by
      obtain ⟨_,h,h'⟩ := mem_filter.mp hi
      omega⟩ : Fin b)) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    obtain ⟨_,h,h'⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨mem_univ _,by dsimp; omega⟩
  · intro i hi
    obtain ⟨_,h,h'⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_univ _,by dsimp [good]; omega⟩
  · intro j _
    apply Fin.ext
    dsimp
    omega
  · intro i hi
    obtain ⟨_,h,h'⟩ := mem_filter.mp hi
    apply Fin.ext
    dsimp
    omega
  · intro j hj
    exact inside j _ (mem_filter.mp hj).2.2

lemma piece_mass (D t : ℕ) (x : Vec d) :
    mass (piece D t x) =
    ∑ i : Fin (d+1), if i.val+0 ≤ t ∧ t ≤ i.val+D then x i ^ 2 else 0 := by
  apply slide t (Nat.add_zero _)
  · intro j h h'
    simp only [piece,dif_pos (show j.val+(t-D) ≤ d ∧ j.val+(t-D) ≤ t by omega)]
  · intro j h
    simp only [piece,dif_neg (show ¬(j.val+(t-D) ≤ d ∧ j.val+(t-D) ≤ t) by omega), ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]

lemma piece_step (D t : ℕ) (x : Vec d) :
    step (piece D t x) = 2 *
      ∑ i : Fin d, if i.val+1 ≤ t ∧ t ≤ i.val+D then x i.castSucc * x i.succ else 0 := by
  unfold step
  congr 1
  apply slide t rfl
  · intro j h h'
    have h1 : j.castSucc.val+(t-D) ≤ d ∧ j.castSucc.val+(t-D) ≤ t := by simp; omega
    have h2 : j.succ.val+(t-D) ≤ d ∧ j.succ.val+(t-D) ≤ t := by simp; omega
    simp only [piece,dif_pos h1,dif_pos h2]
    congr 2
    apply Fin.ext
    simp
    omega
  · intro j h
    have h' : ¬(j.succ.val+(t-D) ≤ d ∧ j.succ.val+(t-D) ≤ t) := by simp; omega
    simp only [piece,dif_neg h',mul_zero]

lemma piece_cost (D t : ℕ) (x : Vec d) :
    cost (piece D t x) ≤
    ∑ i : Fin (d+1), if i.val+0 ≤ t ∧ t ≤ i.val+D then (i.val:ℝ) * x i ^ 2 else 0 := by
  let v (j : Fin (D+1)) := ((j.val+(t-D):ℕ):ℝ) * (piece D t x j)^2
  refine le_trans (b := ∑ j, v j) ?_ (le_of_eq ?_)
  · exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
      (by exact_mod_cast Nat.le_add_right j.val (t-D)) (sq_nonneg _)
  apply slide t (Nat.add_zero _)
  · intro j h h'
    simp only [v,piece,dif_pos (show j.val+(t-D) ≤ d ∧ j.val+(t-D) ≤ t by omega)]
  · intro j h
    simp [v,piece,dif_neg (show ¬(j.val+(t-D) ≤ d ∧ j.val+(t-D) ≤ t) by omega)]

lemma band_replicas (d D z : ℕ) (hz : z ≤ 1) {n : ℕ} (hn : n ≤ d+1)
    (f : Fin n → ℝ) :
    (∑ t ∈ range (d+D+1), ∑ i : Fin n,
      if i.val+z ≤ t ∧ t ≤ i.val+D then f i else 0) = (↑D+1-(z:ℝ)) * ∑ i, f i := by
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [← sum_filter, show {t ∈ range (d+D+1) | i.val+z ≤ t ∧ t ≤ i.val+D} =
      Icc (i.val+z) (i.val+D) by ext a; simp; omega,
    sum_const, nsmul_eq_mul,Nat.card_Icc]
  congr 1
  rw [show i.val + D + 1 - (i.val+z) = D+1-z by omega]
  rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]

theorem cap_cut (D : ℕ) {r : ℝ} (hr : 0 ≤ r) : F r ≤ cap D r + 2 / (D+1 : ℝ) := by
  apply F_le
  intro d x hx
  let B := range (d+D+1)
  have h₁ : ∑ t ∈ B, mass (piece D t x) = (D:ℝ)+1 := by
    simp only [piece_mass]
    refine (band_replicas d D 0 (by decide) (le_refl (d+1)) (fun i => x i ^ 2)).trans ?_
    change _ * mass x = _
    simp [hx.one]
  have h₂ : ∑ t ∈ B, cost (piece D t x) ≤ ((D:ℝ)+1) * cost x := by
    refine le_trans (sum_le_sum (fun t (_ : t ∈ B) => piece_cost D t x)) ?_
    exact le_of_eq (by simpa [B,cost] using band_replicas d D 0 (by decide) (le_refl (d+1)) (fun i => (i.val:ℝ)*x i ^ 2))
  have h₃ : ∑ t ∈ B, step (piece D t x) = D * step x := by
    simp only [B,piece_step,← mul_sum]
    rw [band_replicas d D 1 (by decide) (Nat.le_succ d)
      (fun i => x i.castSucc * x i.succ)]
    unfold step
    push_cast
    ring
  have g : ∑ t ∈ B, gain r (piece D t x) ≤ ∑ t ∈ B, cap D r * mass (piece D t x) :=
    sum_le_sum fun t _ => gain_bound (piece_nn hx D t) fun y hy => le_cap hy hr
  simp only [gain,sum_sub_distrib,← mul_sum,h₁,h₃] at g
  have h₄ := step_le x
  rw [hx.one] at h₄
  rw [gain,← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
  nlinarith only [g,h₄,mul_le_mul_of_nonneg_left h₂ hr]

end Dilation
