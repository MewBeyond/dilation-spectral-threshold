import Dilation.Copies

/-!
Superpose prime copies along an entire linear subspace. The prime factor has a uniform
lower bound as a quadratic form.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

variable {V : Block} {P : Finset ℕ} {s : ℝ}

def primeMatrix (s : ℝ) (P : Finset ℕ) := fun p r : P => G s p.val r.val

lemma primeMatrix_value (h : Primes P) (s : ℝ) (p r : P) :
    primeMatrix s P p r = (if p = r then 1-decay s p.val^2 else 0) +
      decay s p.val * decay s r.val := by
  unfold primeMatrix
  by_cases h₁ : p = r
  · subst r
    rw [G_self,if_pos rfl]
    ring
  · have hh := (Nat.coprime_primes (h _ p.property) (h _ r.property)).mpr
      (fun e => h₁ (Subtype.ext e))
    rw [if_neg h₁,zero_add,G,hh.gcd_eq_one,Nat.cast_one,log_one,mul_zero,
      sub_zero,decay,decay,← exp_add,mul_add]

lemma primeMatrix_form (h : Primes P) (s : ℝ) (x : P → ℝ) :
    form (primeMatrix s P) x =
      (∑ p : P, x p^2 * (1-decay s p.val^2)) + (∑ p : P, x p * decay s p.val)^2 := by
  rw [form,sq,sum_mul]
  simp_rw [primeMatrix_value h s, mul_add, mul_ite, mul_zero,sum_add_distrib,
    Finset.sum_ite_eq,mem_univ,if_true]
  congr 1
  · exact sum_congr rfl fun _ _ => by ring
  · refine sum_congr rfl fun _ _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring

def gap (s : ℝ) := 1-decay s 2^2

lemma gap_pos (hs : 0 < s) : 0 < gap s := by
  have h := decay_lt_one hs (by norm_num : (1:ℝ) < 2)
  unfold gap
  nlinarith [decay_pos s 2]

lemma primeMatrix_bound (h : Primes P) (hs : 0 < s) (x : P → ℝ) :
    mass x * gap s ≤ form (primeMatrix s P) x := by
  rw [primeMatrix_form h,mass,sum_mul]
  refine le_add_of_le_of_nonneg (sum_le_sum fun p _ =>
    mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) (sq_nonneg _)
  exact sub_le_sub_left (pow_le_pow_left₀ (decay_pos _ _).le
    (decay_anti hs.le (by norm_num : (0:ℝ)<2) (by exact_mod_cast (h _ p.property).two_le)) 2) _

def liftCopies (V : Block) (P : Finset ℕ) : (P → ℝ) →ₗ[ℝ] ((P × V.I) → ℝ) where
  toFun x i := x i.1 * V.coeff i.2
  map_add' _ _ := by ext; simp [add_mul]
  map_smul' _ _ := by ext; simp [mul_assoc]

lemma lift_mass (V : Block) (P : Finset ℕ) (x : P → ℝ) :
    mass (liftCopies V P x) = mass x * mass V.coeff := by
  simp only [mass,liftCopies,LinearMap.coe_mk,AddHom.coe_mk,
    Fintype.sum_prod_type,mul_pow,sum_mul,mul_sum]
  rw [sum_comm]

lemma Fresh.replicaForm (h : Fresh V P) (s : ℝ) (x : P → ℝ) :
    form (fun i j => G s (replica V P i) (replica V P j)) (liftCopies V P x) =
      form (primeMatrix s P) x * V.energy s := by
  have he : (fun i j => G s (replica V P i) (replica V P j)) =
      kron (primeMatrix s P) (fun i j => G s (V.idx i) (V.idx j)) :=
    funext fun i => funext fun j => h.kernel s i j
  rw [he,kron_eq,form,sum_mul]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun r _ => ?_
  rw [cross,Block.energy,form,sum_mul,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_mul,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [liftCopies,LinearMap.coe_mk,AddHom.coe_mk]
  ring

lemma Fresh.replicaPos (h : Fresh V P) (i : P × V.I) : 0 < replica V P i :=
  Nat.mul_pos (h.prime.pos i.1) (V.pos i.2)

lemma Block.mass_pos (V : Block) {s : ℝ} (hv : 0 < V.energy s) : 0 < mass V.coeff := by
  refine Dilation.mass_pos fun he => ?_
  simp [Block.energy,form,he] at hv

theorem lifted_count (h : Fresh V P) (hs : 0 < s) {N : ℕ} {u : ℝ}
    (hc : ∀ i, replica V P i ≤ N) (hg : exp u ≤ gap s * V.energy s) :
    P.card ≤ countAt s N u := by
  let j (i : P × V.I) : Idx N := ⟨replica V P i,mem_segment.mpr ⟨h.replicaPos i,hc i⟩⟩
  have hj : Function.Injective j := fun _ _ he => h.inj (congrArg Subtype.val he)
  rw [← Fintype.card_coe]
  refine minmax_lower (matrix_symm s N) (exp u) ((padLinear hj).comp (liftCopies V P)) ?_
  intro x hx
  change 0 < mass (pad j (liftCopies V P x)) ∧ exp u * mass (pad j (liftCopies V P x)) ≤
    form (matrix s N) (pad j (liftCopies V P x))
  rw [pad_mass hj,lift_mass,pad_form hj]
  change _ ∧ _ ≤ form (fun i k => G s (replica V P i) (replica V P k)) (liftCopies V P x)
  rw [h.replicaForm]
  have hv := pos_of_mul_pos_right ((exp_pos _).trans_le hg) (gap_pos hs).le
  refine ⟨mul_pos (mass_pos hx) (V.mass_pos hv),?_⟩
  calc
    _ ≤ exp u * mass x := mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (mass_pos hx).le V.unit) (exp_pos _).le
    _ ≤ mass x * gap s * V.energy s := by
      rw [mul_comm (exp u),mul_assoc]
      exact mul_le_mul_of_nonneg_left hg (mass_pos hx).le
    _ ≤ _ := mul_le_mul_of_nonneg_right (primeMatrix_bound h.prime hs x) hv.le

end Dilation
