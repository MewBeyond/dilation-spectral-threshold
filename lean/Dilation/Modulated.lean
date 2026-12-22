import Dilation.Paired
import Dilation.Phases

/-!
Combine additive and multiplicative equalities to bound the fourth moment without
assuming independence of product frequencies.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

open scoped ComplexConjugate

variable {P : Finset ℕ} {D : ℕ} [NeZero D] {a b : ℕ}

def modulated (χ : Assign P D) (k : ℕ) (x : Torus) :=
  phase χ k * eChar k x

lemma modulation_mean (ha : Supported P a) (hb : Supported P b) (ha' : a ≤ D) (hb' : b ≤ D)
    (x : Torus) :
    (𝔼 χ : Assign P D, modulated χ a x * conj (modulated χ b x)) =
      if a = b then 1 else 0 := by
  simp only [modulated,map_mul]
  simp_rw [mul_mul_mul_comm (phase _ a) (eChar a x) _ _]
  rw [← expect_mul,phase_orth ha hb ha' hb']
  split
  · subst b;rw [unit_conj (eChar_norm _ _),one_mul]
  · rw [zero_mul]

lemma joint_orth (ha : Supported P a) (hb : Supported P b) (ha' : a ≤ D) (hb' : b ≤ D)
    (u v : ℕ) :
    (𝔼 χ : Assign P D, ∫ x, (phase χ a * conj (phase χ b)) *
       (eChar u x * conj (eChar v x)) ∂haar) =
      if u = v ∧ a = b then 1 else 0 := by
  simp_rw [integral_const_mul,eChar_orth]
  rw [← expect_mul,phase_orth ha hb ha' hb']
  simp only [Int.natCast_inj]
  split_ifs <;> simp_all

lemma modulation_mul (χ : Assign P D) (x : Torus) (ha : 0 < a) (hb : 0 < b) :
    modulated χ a x * modulated χ b x = phase χ (a*b) * eChar (a+b:ℕ) x := by
  rw [phase_mul χ ha hb,Nat.cast_add,eChar,fourier_add]
  unfold modulated eChar
  ring

variable {ι : Type} [Fintype ι] {k : ι → ℕ}

def mainP (w : ι → ℝ) (k : ι → ℕ) (χ : Assign P D) (x : Torus) :=
  synthC w (fun a => modulated χ (k a) x)

lemma main_cont (w : ι → ℝ) (k : ι → ℕ) (χ : Assign P D) : Continuous (mainP w k χ) := by
  unfold mainP synthC modulated eChar
  fun_prop

lemma main_second (w : ι → ℝ) (h : ∀ i, Supported P (k i)) (hd : ∀ i, k i ≤ D)
    (x : Torus) :
    (𝔼 χ : Assign P D, ‖mainP w k χ x‖^2) = testSum w (matchesAt k) := by
  apply point_mean w (fun i χ => modulated χ (k i) x)
  intro a b
  rw [modulation_mean (h a) (h b) (hd a) (hd b)]
  unfold matchesAt
  split <;> simp

lemma main_squared (w : ι → ℝ) (h : ∀ i, Supported P (k i)) (χ : Assign P D) (x : Torus) :
    (mainP w k χ x)^2 = synthC (squareW w)
      (fun p => phase χ (k p.1*k p.2) * eChar (k p.1+k p.2:ℕ) x) := by
  rw [mainP,synthC,synthC,sq,sum_mul,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_mul_mul_comm,modulation_mul χ x (h i).1 (h j).1,squareW,Complex.ofReal_mul]

theorem main_fourth (w : ι → ℝ) (h : ∀ i, Supported P (k i)) (hd : ∀ i j, k i * k j ≤ D) :
    (𝔼 χ : Assign P D, ∫ x, ‖mainP w k χ x‖^4 ∂haar) =
      2 * (testSum w (matchesAt k))^2 - testSum (squareW w) (allAt k) := by
  rw [← fourth_paired]
  have h₄ (z : ℂ) : ‖z‖^4 = ‖z^2‖^2 := by rw [norm_pow,← pow_mul]
  simp_rw [h₄,main_squared w h]
  refine integral_mean (squareW w) (fun (p : ι × ι) (χ : Assign P D) x => phase χ (k p.1*k p.2) * eChar (k p.1+k p.2:ℕ) x)
    _ (fun p χ => by unfold eChar; fun_prop) ?_
  intro a b
  simp only [map_mul]
  simp_rw [mul_mul_mul_comm (phase _ _) (eChar _ _) _ _]
  rw [joint_orth ((h a.1).mul (h a.2)) ((h b.1).mul (h b.2)) (hd _ _) (hd _ _)]
  unfold pairsAt
  split <;> simp

lemma main_fourth_le {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (h : ∀ i, Supported P (k i))
    (hd : ∀ i j, k i * k j ≤ D) :
    (𝔼 χ : Assign P D, ∫ x, ‖mainP w k χ x‖^4 ∂haar) ≤
      2 * (testSum w (matchesAt k))^2 := by
  rw [main_fourth w h hd]
  apply sub_le_self
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (mul_nonneg (mul_nonneg (hw _) (hw _)) (mul_nonneg (hw _) (hw _)))
      (ite_nonneg zero_le_one le_rfl)

end Dilation
