import Dilation.DivisorGram

/-!
The divisor operator acts on the complex Euclidean space. Absolute values handle the
upper estimate and real test vectors the lower.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

abbrev Coordinates (N : ℕ) := EuclideanSpace ℂ (Idx N)

def D (s : ℝ) (N : ℕ) : Coordinates N →L[ℂ] Coordinates N :=
  LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin
    (Matrix.of (fun i j : Idx N => (divWeight s j.val i.val : ℂ))))

variable {N : ℕ} {s : ℝ}

lemma D_apply (s : ℝ) (x : Coordinates N) (i : Idx N) :
    D s N x i = ∑ j, (divWeight s j.val i.val : ℂ) * x j := by
  rfl

lemma divisor_formula (s : ℝ) (x : Coordinates N) (i : Idx N) :
    D s N x i = ∑ j ∈ univ.filter (fun j : Idx N => j.val ∣ i.val),
      ((((j.val:ℝ)/i.val)^s:ℝ) : ℂ) * x j := by
  rw [D_apply,sum_filter]
  apply sum_congr rfl
  intro j _
  rw [divWeight_rpow _ (idx_pos j) (idx_pos i)]
  split <;> simp

def convD {ι : Type*} [Fintype ι] (s : ℝ) (n : ι → ℕ) (x : ι → ℝ) (k : ℕ) :=
  ∑ i, divWeight s (n i) k * x i

lemma convD_eq {ι : Type*} [Fintype ι] (s : ℝ) (N : ℕ) (n : ι → ℕ) (x : ι → ℝ) :
    (∑ k : Idx N, convD s n x k.val ^ 2) =
      form (fun i j => divGram s N (n i) (n j)) x := by
  simp only [form,divGram,convD,sq,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring

lemma D_real (s : ℝ) (x : Idx N → ℝ) :
    ‖D s N (WithLp.toLp 2 (fun i => (x i : ℂ)))‖^2 =
      form (fun i j : Idx N => divGram s N i.val j.val) x := by
  rw [EuclideanSpace.norm_sq_eq,← convD_eq s N (fun i : Idx N => i.val) x]
  simp only [D_apply,PiLp.toLp_apply,← Complex.ofReal_mul,← Complex.ofReal_sum,
    Complex.norm_real, Real.norm_eq_abs,sq_abs,convD]

lemma D_abs (s : ℝ) (x : Coordinates N) :
    ‖D s N x‖^2 ≤ form (fun i j : Idx N => divGram s N i.val j.val) (fun i => ‖x i‖) := by
  rw [EuclideanSpace.norm_sq_eq,← convD_eq s N (fun i : Idx N => i.val)]
  apply sum_le_sum
  intro k _
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [D_apply]
  refine (norm_sum_le _ _).trans ?_
  unfold convD
  exact le_of_eq (sum_congr rfl fun j _ => by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (divWeight_nn _ _ _)])

lemma gram_apply_le {N : ℕ} {x : Idx N → ℝ} (hs : RangeOK s) (hx : ∀ i, 0 ≤ x i) :
    form (fun i j => divGram s N i.val j.val) x ≤
      edge s N * zetaBound s * mass x := by
  rw [mul_right_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (matrix_bound s N x) (zetaBound_pos hs).le)
  unfold form
  simp_rw [sum_mul]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => by
    rw [mul_assoc (x i*x j)]
    exact mul_le_mul_of_nonneg_left (divGram_upper hs N (idx_pos i) (idx_pos j))
      (mul_nonneg (hx _) (hx _))

lemma D_upper (hs : RangeOK s) (hN : 0 < N) : ‖D s N‖^2 ≤ edge s N * zetaBound s := by
  have hc := mul_pos (edge_pos hs.pos hN) (zetaBound_pos hs)
  refine le_trans ?_ (sq_sqrt hc.le).le
  apply pow_le_pow_left₀ (norm_nonneg _)
  apply ContinuousLinearMap.opNorm_le_bound _ (sqrt_nonneg _)
  intro x
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt hc.le,EuclideanSpace.norm_sq_eq x]
  exact (D_abs s x).trans (gram_apply_le hs (fun _ => norm_nonneg _))

lemma divGram_apply (s : ℝ) (x : Idx N → ℝ) :
    form (fun i j => divGram s N i.val j.val) x ≤ ‖D s N‖^2 * mass x := by
  rw [← D_real]
  have h := pow_le_pow_left₀ (norm_nonneg _) ((D s N).le_opNorm
    (WithLp.toLp 2 (fun i => (x i : ℂ)))) 2
  simpa only [mul_pow,EuclideanSpace.norm_sq_eq,PiLp.toLp_apply,Complex.norm_real,Real.norm_eq_abs,
    sq_abs,mass] using h

lemma D_block (V : Block) (s : ℝ) (hc : V.capped (log N)) (hn : 0 < N) :
    form (fun i j => divGram s N (V.idx i) (V.idx j)) V.coeff ≤ ‖D s N‖^2 := by
  let j (i : V.I) : Idx N := ⟨V.idx i,mem_segment.mpr ⟨V.pos i,by
    have hw := (log_le_log_iff (Nat.cast_pos.mpr (V.pos i)) (Nat.cast_pos.mpr hn)).mp (hc i)
    exact_mod_cast hw⟩⟩
  have hj : Function.Injective j := fun _ _ he => V.inj (congrArg Subtype.val he)
  have h := divGram_apply s (pad j V.coeff)
  rw [pad_form hj,pad_mass hj] at h
  exact h.trans (mul_le_of_le_one_right (sq_nonneg _) V.unit)

end Dilation
