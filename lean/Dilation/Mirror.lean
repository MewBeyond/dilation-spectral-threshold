import Dilation.Modulated

/-!
The reflected phase uses a quotient. Equality of both the product and the quotient
identifies each pair.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

open scoped ComplexConjugate

lemma mirror_unique {m n a b : ℕ} (hm : 0 < m) (hn : 0 < n) (ha : 0 < a)
    (h : n*m = b*a) (h' : m*b = a*n) : m = a ∧ n = b := by
  have h₁ : n * m ^ 2 = n * a ^ 2 := by
    calc
      _ = n*m*m := by ring
      _ = (m*b)*a := by rw [h];ring
      _ = _ := by rw [h'];ring
  have h₂ := Nat.eq_of_mul_eq_mul_left hn h₁
  have he : m = a := by
    rcases lt_trichotomy m a with hh | hh | hh
    · nlinarith
    · exact hh
    · nlinarith
  exact ⟨he,Nat.eq_of_mul_eq_mul_right ha (he ▸ h)⟩

variable {P : Finset ℕ} {D : ℕ} [NeZero D] {ι : Type}

def reflected (χ : Assign P D) (n m : ℕ) (x : Torus) :=
  conj (phase χ n) * phase χ m * eChar (n*m:ℕ) x

lemma reflected_product {m n a b : ℕ} (hm : 0 < m) (hn : 0 < n)
    (ha : 0 < a) (hb : 0 < b) (χ : Assign P D) (x : Torus) :
    reflected χ n m x * conj (reflected χ b a x) =
      phase χ (m*b) * conj (phase χ (a*n)) *
      (eChar (n*m:ℕ) x * conj (eChar (b*a:ℕ) x)) := by
  simp only [reflected,phase_mul χ hm hb,phase_mul χ ha hn,map_mul,starRingEnd_self_apply]
  ring

variable [Fintype ι] {n m : ι → ℕ}

def mirrorQ (w : ι → ℝ) (n m : ι → ℕ) (χ : Assign P D) (x : Torus) :=
  synthC w (fun i => reflected χ (n i) (m i) x)

lemma mirror_cont (w : ι → ℝ) (n m : ι → ℕ) (χ : Assign P D) :
    Continuous (mirrorQ w n m χ) := by
  unfold mirrorQ synthC reflected eChar
  fun_prop

theorem mirror_exact (w : ι → ℝ) (hn : ∀ i, Supported P (n i)) (hm : ∀ i, Supported P (m i))
    (hd : ∀ i j, m i*n j ≤ D) (hi : Function.Injective (fun i => (n i,m i))) :
    (𝔼 χ : Assign P D, ∫ x, ‖mirrorQ w n m χ x‖^2 ∂haar) = ∑ i, w i^2 := by
  classical
  let R := fun i j : ι => if i = j then (1:ℝ) else 0
  have hh : testSum w R = ∑ i, w i^2 := by simp [testSum,R,mul_ite,sq]
  rw [← hh]
  refine integral_mean w (fun i (χ : Assign P D) => reflected χ (n i) (m i)) R
    (fun _ _ => by unfold reflected eChar; fun_prop) ?_
  intro i j
  simp_rw [reflected_product (hm i).1 (hn i).1 (hm j).1 (hn j).1]
  rw [joint_orth ((hm i).mul (hn j)) ((hm j).mul (hn i)) (hd i j) (hd j i)]
  by_cases he : i = j
  · subst j
    simp [R]
  have hne : ¬(n i*m i=n j*m j ∧ m i*n j=m j*n i) := by
    rintro ⟨h,h'⟩
    obtain ⟨he₁,he₂⟩ := mirror_unique (hm i).1 (hn i).1 (hm j).1 h h'
    exact he (hi (Prod.ext he₂ he₁))
  simp [R,he,hne]

end Dilation
