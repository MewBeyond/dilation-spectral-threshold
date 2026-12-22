import Dilation.Base

/-!
Real functions on the probability circle and their representatives in the Hilbert space.
Every positive integral dilation preserves the measure.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

open scoped ComplexConjugate

abbrev Torus := UnitAddCircle
abbrev haar : Measure Torus := AddCircle.haarAddCircle
abbrev H₂ := Lp ℝ 2 haar
abbrev Square (f : Torus → ℝ) := MemLp f 2 haar

def vec (f : Torus → ℝ) : H₂ := by
  classical
  exact if h : Square f then h.toLp f else 0

def power (f : Torus → ℝ) := ∫ x, f x ^ 2 ∂haar

variable {f g : Torus → ℝ}

lemma vec_ae (hf : Square f) : ⇑(vec f) =ᵐ[haar] f := by
  rw [vec,dif_pos hf]
  exact hf.coeFn_toLp

lemma vec_id (v : H₂) : vec v = v := Lp.ext (vec_ae (Lp.memLp v))

lemma vec_inner (hf : Square f) (hg : Square g) :
    inner ℝ (vec f) (vec g) = ∫ x, f x * g x ∂haar := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [vec_ae hf,vec_ae hg] with x hx hy
  simp [hx,hy,RCLike.inner_apply,mul_comm]

lemma vec_norm (hf : Square f) : ‖vec f‖ ^ 2 = power f := by
  rw [← real_inner_self_eq_norm_sq,vec_inner hf hf,power]
  simp [sq]

lemma vec_add (hf : Square f) (hg : Square g) :
    vec (fun x => f x + g x) = vec f + vec g := by
  apply Lp.ext
  filter_upwards [vec_ae (hf.add hg),vec_ae hf,vec_ae hg,Lp.coeFn_add (vec f) (vec g)]
    with x h hx hy hz
  exact h.trans ((congrArg₂ (·+·) hx.symm hy.symm).trans hz.symm)

lemma vec_sub (hf : Square f) (hg : Square g) :
    vec (fun x => f x - g x) = vec f - vec g := by
  apply Lp.ext
  filter_upwards [vec_ae (hf.sub hg),vec_ae hf,vec_ae hg,Lp.coeFn_sub (vec f) (vec g)]
    with x h hx hy hz
  exact h.trans ((congrArg₂ (·-·) hx.symm hy.symm).trans hz.symm)

lemma vec_mul (hf : Square f) (a : ℝ) :
    vec (fun x => a * f x) = a • vec f := by
  apply Lp.ext
  filter_upwards [vec_ae (hf.const_mul a),vec_ae hf,Lp.coeFn_smul a (vec f)]
    with x h hx hy
  exact h.trans ((congrArg (a*·) hx.symm).trans hy.symm)

lemma vec_sum {ι : Type} (S : Finset ι) {F : ι → Torus → ℝ} (h : ∀ i ∈ S, Square (F i)) :
    vec (fun x => ∑ i ∈ S, F i x) = ∑ i ∈ S, vec (F i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact Lp.ext ((vec_ae (memLp_const (0 : ℝ))).trans (Lp.coeFn_zero ℝ 2 haar).symm)
  | @insert i S hi ih =>
    have h' : ∀ j ∈ S, Square (F j) := fun j hj => h j (mem_insert_of_mem hj)
    simp_rw [sum_insert hi]
    rw [vec_add (h _ (mem_insert_self ..)) (memLp_finset_sum S h'),ih h']

lemma preserves {n : ℕ} (hn : 0 < n) :
    MeasurePreserving (fun x : Torus => n • x) haar haar := by
  simpa using Measure.measurePreserving_zsmul haar (show (n : ℤ) ≠ 0 by omega)

lemma Square.dilate (hf : Square f) {n : ℕ} (hn : 0 < n) :
    Square (fun x => f (n • x)) := hf.comp_measurePreserving (preserves hn)

lemma vec_dilate (hf : Square f) {n : ℕ} (hn : 0 < n) :
    vec (fun x => f (n • x)) =
      Lp.compMeasurePreservingₗᵢ ℝ _ (preserves hn) (vec f) := by
  apply Lp.ext
  refine (vec_ae (hf.dilate hn)).trans ?_
  refine EventuallyEq.trans ?_ (Lp.coeFn_compMeasurePreserving (vec f) (preserves hn)).symm
  exact (preserves hn).quasiMeasurePreserving.ae (p := fun y => f y = vec f y) (vec_ae hf).symm

lemma power_dilate (hf : Square f) {n : ℕ} (hn : 0 < n) :
    power (fun x => f (n • x)) = power f := by
  rw [← vec_norm (hf.dilate hn),vec_dilate hf hn,LinearIsometry.norm_map,vec_norm hf]

end Dilation
