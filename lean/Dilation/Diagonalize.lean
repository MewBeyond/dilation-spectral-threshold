import Dilation.Embed

/-!
Relate coordinate expansions in an orthonormal eigenbasis to quadratic forms and the
attained largest eigenvalue.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

open Matrix

variable {ι : Type*} [Fintype ι]

lemma form_dot (A : Matrix ι ι ℝ) (x : ι → ℝ) :
    form A x = x ⬝ᵥ A.mulVec x := by
  simp only [form, dotProduct, mulVec, mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

variable [DecidableEq ι]

lemma form_diag (B : Matrix ι ι ℝ) (w x : ι → ℝ) :
    form (B * diagonal w * B.transpose) x =
      ∑ i, w i * (B.transpose.mulVec x i)^2 := by
  rw [form_dot, ← mulVec_mulVec, ← mulVec_mulVec,dotProduct_mulVec,
    ← mulVec_transpose]
  unfold dotProduct
  exact sum_congr rfl fun i _ => by rw [mulVec_diagonal]; ring

/-- Real spectral coordinates, with the ordering and multiplicities of Mathlib. -/
def axes {A : Matrix ι ι ℝ} (h : A.IsHermitian) : Matrix ι ι ℝ :=
  h.eigenvectorUnitary.val

variable {A : Matrix ι ι ℝ}

lemma axes_mul (h : A.IsHermitian) : axes h * (axes h).transpose = 1 := by
  rw [← conjTranspose_eq_transpose_of_trivial,← star_eq_conjTranspose]
  exact h.eigenvectorUnitary.property.2

lemma mul_axes (h : A.IsHermitian) : (axes h).transpose * axes h = 1 := by
  rw [← conjTranspose_eq_transpose_of_trivial,← star_eq_conjTranspose]
  exact h.eigenvectorUnitary.property.1

lemma diag_form (h : A.IsHermitian) (x : ι → ℝ) :
    form A x = ∑ i, h.eigenvalues i * ((axes h).transpose.mulVec x i)^2 := by
  have e : A = axes h * diagonal h.eigenvalues * (axes h).transpose := by
    simpa [axes,star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial,
      Function.comp_def] using h.spectral_theorem
  exact (congrArg (fun M => form (ι:=ι) M x) e).trans (form_diag _ _ _)

lemma mass_axes (h : A.IsHermitian) (x : ι → ℝ) :
    mass x = mass ((axes h).transpose.mulVec x) := by
  have a := form_diag (axes h) (fun _ => 1) x
  rw [diagonal_one,mul_one,axes_mul,form_dot,one_mulVec] at a
  simpa [mass,sq,dotProduct] using a

lemma mass_from (h : A.IsHermitian) (x : ι → ℝ) :
    mass ((axes h).mulVec x) = mass x := by
  rw [mass_axes h, mulVec_mulVec,mul_axes,one_mulVec]

lemma form_from (h : A.IsHermitian) (x : ι → ℝ) :
    form A ((axes h).mulVec x) = ∑ i, h.eigenvalues i * (x i)^2 := by
  rw [diag_form h, mulVec_mulVec,mul_axes,one_mulVec]

def top (h : A.IsHermitian) := sSup (Set.range h.eigenvalues)

lemma eigenvector_test (h : A.IsHermitian) (i : ι) :
    ∃ x : ι → ℝ, mass x = 1 ∧ form A x = h.eigenvalues i := by
  let v := fun j => if j=i then (1:ℝ) else 0
  refine ⟨(axes h).mulVec v,?_,?_⟩
  · rw [mass_from h]; simp [v,mass]
  · simp [form_from h,v]

lemma top_ge (h : A.IsHermitian) (i : ι) : h.eigenvalues i ≤ top h :=
  le_csSup (Set.finite_range _).bddAbove ⟨_,rfl⟩

lemma top_attained [Nonempty ι] (h : A.IsHermitian) : ∃ i, h.eigenvalues i = top h := by
  obtain ⟨i,_,hi⟩ := exists_max_image univ h.eigenvalues univ_nonempty
  refine ⟨i, le_antisymm (top_ge _ i) (csSup_le ⟨_,i,rfl⟩ ?_)⟩
  rintro _ ⟨j,rfl⟩
  exact hi _ (mem_univ _)

lemma top_bound (h : A.IsHermitian) : bound A (top h) := by
  intro x
  rw [diag_form h,mass_axes h, mass,mul_sum]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (top_ge _ i) (sq_nonneg _)

lemma bound_top [Nonempty ι] (h : A.IsHermitian) {b : ℝ} (hb : bound A b) : top h ≤ b := by
  obtain ⟨i,hi⟩ := top_attained h
  obtain ⟨x,hx,hf⟩ := eigenvector_test h i
  simpa only [hf,hx,hi,mul_one] using hb x

omit [DecidableEq ι] in
lemma mass_pos {x : ι → ℝ} (hx : x ≠ 0) : 0 < mass x :=
  lt_of_le_of_ne (mass_nonneg x) (Ne.symm (mt mass_eq_zero.mp hx))

end Dilation
