import Dilation.Combos

/-!
Move between probability Haar measure and the unit interval, including exact conventions
for frequency zero and natural summation.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

open scoped ComplexConjugate

abbrev unitMeasure : Measure ℝ := volume.restrict (Set.Icc 0 1)
def reduce (x : ℝ) : Torus := ↑x
def repr01 (x : Torus) := (AddCircle.measurableEquivIoc 1 0 x).val

lemma unit_restrict : unitMeasure = volume.restrict (Set.Ioc 0 (0+1:ℝ)) := by
  rw [zero_add]
  exact (Measure.restrict_congr_set Ioc_ae_eq_Icc).symm

lemma reduce_preserving : MeasurePreserving reduce unitMeasure haar := by
  rw [unit_restrict]
  have h := AddCircle.measurePreserving_mk 1 0
  rw [AddCircle.volume_eq_smul_haarAddCircle (T := 1),ENNReal.ofReal_one,one_smul] at h
  exact h

lemma reduce_repr (x : Torus) : reduce (repr01 x) = x :=
  (AddCircle.measurableEquivIoc 1 0).symm_apply_apply x

lemma repr_reduce {x : ℝ} (hx : x ∈ Set.Ioc 0 (0+1:ℝ)) : repr01 (reduce x) = x :=
  congrArg Subtype.val ((AddCircle.measurableEquivIoc 1 0).apply_symm_apply ⟨x,hx⟩)

lemma repr_preserving : MeasurePreserving repr01 haar unitMeasure := by
  have hm : Measurable repr01 :=
    measurable_subtype_coe.comp (AddCircle.measurableEquivIoc 1 0).measurable
  refine ⟨hm,?_⟩
  have he : (repr01 ∘ reduce) =ᵐ[unitMeasure] id := by
    rw [unit_restrict]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact repr_reduce hx
  rw [← reduce_preserving.map_eq,Measure.map_map hm reduce_preserving.measurable,
    Measure.map_congr he,Measure.map_id]

def onLine (f : Torus → ℝ) (x : ℝ) := f (reduce x)
def FourierAt (f : ℝ → ℝ) (j : ℤ) :=
  ∫ x, (↑(f x):ℂ) * Complex.exp (-2 * ↑π * Complex.I * j * x) ∂unitMeasure

def RealClass (s : ℝ) (f : ℝ → ℝ) :=
  Function.Periodic f 1 ∧ MemLp f 2 unitMeasure ∧ FourierAt f 0 = 0 ∧
    ∃ B : ℝ, 0 ≤ B ∧ ∀ j : ℤ, j ≠ 0 → ‖FourierAt f j‖ ≤ B * (|j|:ℝ)^(-s)

lemma int_line {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (f : Torus → G) :
    ∫ x, f (reduce x) ∂unitMeasure = ∫ x, f x ∂haar := by
  rw [unit_restrict]
  have h := AddCircle.integral_preimage 1 0 f
  rw [AddCircle.volume_eq_smul_haarAddCircle (T := 1),ENNReal.ofReal_one,one_smul] at h
  exact h

lemma line_hat (f : Torus → ℝ) (j : ℤ) : FourierAt (onLine f) j = hat f j := by
  rw [FourierAt,hat_int,← int_line]
  congr 1
  ext x
  rw [onLine,eChar,← fourier_neg,reduce,fourier_coe_apply]
  push_cast
  ring_nf

lemma line_periodic (f : Torus → ℝ) : Function.Periodic (onLine f) 1 := by
  intro x
  rw [onLine,onLine,reduce,reduce,AddCircle.coe_add,AddCircle.coe_period,add_zero]

lemma decay_integer (s : ℝ) {j : ℤ} (hj : j ≠ 0) :
    (|j|:ℝ)^(-s) = decay s j.natAbs := by
  have hh : (↑j.natAbs : ℝ) = |(j:ℝ)| := by rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  rw [rpow_def_of_pos (by positivity : 0 < |(j:ℝ)|),decay,hh,mul_comm]

lemma line_class (s : ℝ) (f : Torus → ℝ) : RealClass s (onLine f) ↔ Admissible s f := by
  have he : MemLp (onLine f) 2 unitMeasure ↔ Square f := by
    constructor
    · intro h
      have h' := h.comp_measurePreserving repr_preserving
      simpa only [Function.comp_def,onLine,reduce_repr] using h'
    · exact fun h => h.comp_measurePreserving reduce_preserving
  simp only [RealClass,line_periodic,true_and,he,line_hat,Admissible]
  refine and_congr_right fun _ => and_congr_right fun _ => exists_congr fun B =>
    and_congr_right fun _ => forall_congr' fun j => forall_congr' fun hj => ?_
  rw [decay_integer s hj]

lemma RealClass.lift {s : ℝ} {f : ℝ → ℝ} (h : RealClass s f) :
    ∃ g, Admissible s g ∧ onLine g = f := by
  have he : onLine h.1.lift = f := funext h.1.lift_coe
  exact ⟨h.1.lift,(line_class ..).mp (he.symm ▸ h),he⟩

def natural (f : ℝ → ℝ) (a : ℕ → ℝ) (N : ℕ) (x : ℝ) :=
  ∑ n ∈ Icc 1 N, a n * f (n*x)

lemma natural_eq (f : Torus → ℝ) (a : ℕ → ℝ) (N : ℕ) :
    natural (onLine f) a N = onLine (series f a N) := by
  funext x
  have he (n : ℕ) : reduce (n*x) = n • reduce x := by
    rw [reduce,reduce,← AddCircle.coe_nsmul,nsmul_eq_mul]
  simp only [natural,onLine,he,series,chunk,segment]

end Dilation
