import Dilation.Interpolate
import Dilation.TwoIntegrals

/-!
Combine the two half-lines. The first moment reverses both pointwise inequalities on the
negative half-line.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

def leftCurve (a c t : ℝ) :=
  c * exp (a*t) + (-237/100)*exp ((a+2/3)*t) + (223/200)*exp ((a+1)*t)

def rightCurve (a c t : ℝ) :=
  exp ((a-1)*t) + (-c)*exp ((a-3)*t)

def leftVal (a c : ℝ) (n : ℕ) :=
  c * (1/a^n) + (-237/100)*(1/(a+2/3)^n) + (223/200)*(1/(a+1)^n)

def rightVal (a c : ℝ) (n : ℕ) := 1/(1-a)^n + (-c)*(1/(3-a)^n)

variable {a t : ℝ}

lemma left_values (ha : 0 < a) (c : ℝ) :
    TwoInt (Set.Iic 0) (leftCurve a c) (leftVal a c 1) (-leftVal a c 2) := by
  have h := (((exp_left ha).scale c).add
    ((exp_left (show 0 < a+2/3 by positivity)).scale (-237/100))).add
      ((exp_left (show 0 < a+1 by positivity)).scale (223/200))
  convert h using 1 <;> unfold leftVal <;> ring

lemma right_values (ha : a < 1) (c : ℝ) :
    TwoInt (Set.Ioi 0) (rightCurve a c) (rightVal a c 1) (rightVal a c 2) := by
  have h := (exp_right (sub_neg.mpr ha)).add
    ((exp_right (show a-3 < 0 by linarith)).scale (-c))
  unfold rightVal
  rw [show 1-a = -(a-1) by ring,show 3-a = -(a-3) by ring]
  convert h using 1 <;> simp only [pow_one,div_neg,neg_sq,neg_div]

lemma left_point (a : ℝ) (ht : t ≤ 0) :
    leftCurve a (1973/1000) t ≤ rho a t ∧ rho a t ≤ leftCurve a (2006/1000) t := by
  have h := cubic_enclosure (exp_pos (t/3)) (exp_le_one_iff.mpr (by linarith))
  have A : exp (t/3)^3 = exp t := by rw [←exp_nat_mul];push_cast;congr 1;ring
  have B : exp ((a+2/3)*t) = exp (a*t) * exp (t/3)^2 := by
    rw [←exp_nat_mul,←exp_add];push_cast;congr 1;ring
  have C : exp ((a+1)*t) = exp (a*t) * exp t := by rw [add_mul,one_mul,exp_add]
  unfold cubic at h
  rw [A] at h
  unfold leftCurve rho
  rw [B,C]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left h.1 (exp_pos (a*t)).le]
  · linarith only [mul_le_mul_of_nonneg_left h.2 (exp_pos (a*t)).le]

lemma right_point (a t : ℝ) :
    rightCurve a (1/2) t ≤ rho a t ∧ rho a t ≤ rightCurve a 0 t := by
  constructor
  · have h := inverse_trial (exp_pos (-t))
    rw [←exp_neg,neg_neg] at h
    have A : exp ((a-3)*t) = exp (a*t)*exp (-t)^3 := by
      rw [←exp_nat_mul,←exp_add];push_cast;congr 1;ring
    unfold rightCurve rho
    rw [A, sub_mul,one_mul,sub_eq_add_neg,exp_add]
    linarith only [mul_le_mul_of_nonneg_left h (exp_pos (a*t)).le]
  · simpa [rightCurve] using rho_right a t

lemma H_enclosure (ha : a ∈ Set.Ioo (0:ℝ) 1) :
    leftVal a (1973/1000) 1 + rightVal a (1/2) 1 ≤ H a ∧
    H a ≤ leftVal a (2006/1000) 1 + rightVal a 0 1 := by
  have fl := left_values ha.1 (1973/1000)
  have fu := left_values ha.1 (2006/1000)
  have gl := right_values ha.2 (1/2)
  have gu := right_values ha.2 0
  have h := rho_integrable ha
  rw [← fl.fst,←fu.fst,←gl.fst,←gu.fst,H,← integral_add_compl measurableSet_Iic h,
    Set.compl_Iic]
  exact ⟨add_le_add
    (setIntegral_mono_on fl.int h.integrableOn measurableSet_Iic fun t ht => (left_point a ht).1)
    (setIntegral_mono_on gl.int h.integrableOn measurableSet_Ioi fun t _ => (right_point a t).1),
    add_le_add
    (setIntegral_mono_on h.integrableOn fu.int measurableSet_Iic fun t ht => (left_point a ht).2)
    (setIntegral_mono_on h.integrableOn gu.int measurableSet_Ioi fun t _ => (right_point a t).2)⟩

lemma moment_enclosure (ha : a ∈ Set.Ioo (0:ℝ) 1) :
    -leftVal a (2006/1000) 2 + rightVal a (1/2) 2 ≤ moment 1 a ∧
    moment 1 a ≤ -leftVal a (1973/1000) 2 + rightVal a 0 2 := by
  have fl := left_values ha.1 (1973/1000)
  have fu := left_values ha.1 (2006/1000)
  have gl := right_values ha.2 (1/2)
  have gu := right_values ha.2 0
  have h : Integrable (fun t => t*rho a t) := by simpa using moment_integrable ha 1
  unfold moment
  simp only [pow_one]
  rw [←fl.snd,←fu.snd,←gl.snd,←gu.snd,← integral_add_compl measurableSet_Iic h,Set.compl_Iic]
  exact ⟨add_le_add
    (setIntegral_mono_on fu.tint h.integrableOn measurableSet_Iic fun t ht =>
      mul_le_mul_of_nonpos_left (left_point a ht).2 ht)
    (setIntegral_mono_on gl.tint h.integrableOn measurableSet_Ioi fun t ht =>
      mul_le_mul_of_nonneg_left (right_point a t).1 (Set.mem_Ioi.mp ht).le),
    add_le_add
    (setIntegral_mono_on h.integrableOn fl.tint measurableSet_Iic fun t ht =>
      mul_le_mul_of_nonpos_left (left_point a ht).1 ht)
    (setIntegral_mono_on h.integrableOn gu.tint measurableSet_Ioi fun t ht =>
      mul_le_mul_of_nonneg_left (right_point a t).2 (Set.mem_Ioi.mp ht).le)⟩

end Dilation
