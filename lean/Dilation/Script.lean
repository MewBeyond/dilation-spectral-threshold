import Dilation.RealPhase
import Dilation.Outside

/-!
Turn a complex modulated sum and its reflection into a product of real coefficients and
real tones.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

open scoped ComplexConjugate

lemma real_pair (v d : ℝ) (rot a b y : ℂ) :
    (v * (rot * a).re) * (2 * (↑d * b * y).re) =
      (rot * (↑(v*d) * ((a*b)*y))).re +
      (conj rot * (↑(v*d) * (conj a*b*y))).re := by
  simp
  ring

namespace Block

variable (V : Block) {s : ℝ} {P : Finset ℕ}

def script (s : ℝ) (χ : V.Code P) (m : ℕ) := (↑(decay s m) : ℂ) * phase χ m

lemma script_norm (s : ℝ) (χ : V.Code P) (m : ℕ) : ‖V.script s χ m‖ = decay s m := by
  rw [script,norm_mul,phase_norm,mul_one,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (decay_pos ..)]

lemma script_one (s : ℝ) (χ : V.Code P) : V.script s χ 1 = 1 := by
  simp [script,decay]

def testAmp (θ : V.Menu P) (i : V.I) := V.coeff i * (wheel θ.2 * phase θ.1 (V.idx i)).re
def realAmp (s : ℝ) (θ : V.Menu P) (i : V.I) := V.testAmp θ i / √(V.load s)

lemma test_mass (θ : V.Menu P) : mass (V.testAmp θ) ≤ 1 := by
  refine le_trans ?_ V.unit
  refine sum_le_sum fun i _ => ?_
  have hh : |(wheel θ.2 * phase θ.1 (V.idx i)).re| ≤ 1 := by
    simpa [norm_mul] using Complex.abs_re_le_norm (wheel θ.2 * phase θ.1 (V.idx i))
  rw [testAmp,mul_pow,← sq_abs (_ * _ : ℂ).re]
  exact mul_le_of_le_one_right (sq_nonneg _)
    (by simpa using pow_le_pow_left₀ (abs_nonneg _) hh 2)

lemma real_mass (he : 0 < V.load s) (θ : V.Menu P) :
    V.load s * mass (V.realAmp s θ) ≤ 1 := by
  simp only [mass,realAmp,div_pow,Real.sq_sqrt he.le,← sum_div,mul_div_cancel₀ _ he.ne']
  exact V.test_mass θ

def reflection (s : ℝ) (θ : V.Menu P) (x : Torus) :=
  (conj (wheel θ.2) * V.mirror s θ.1 x).re

lemma script_pair (s : ℝ) (θ : V.Menu P) (i : V.I) (m : V.pool) (x : Torus) :
    V.testAmp θ i * tone (V.script s θ.1 m.val) m.val (V.idx i • x) =
      (wheel θ.2 * (↑(V.amp s (i,m)) * modulated θ.1 (V.label (i,m)) x)).re +
      (conj (wheel θ.2) * (↑(V.amp s (i,m)) *
        reflected θ.1 (V.rowN (i,m)) (V.colM (i,m)) x)).re := by
  rw [tone_dilate]
  simp only [testAmp,tone,script,amp,modulated,label,reflected,rowN,colM,
    phase_mul θ.1 (V.pos i) (V.pool_pos m.property)]
  exact real_pair ..

lemma script_sum (s : ℝ) (θ : V.Menu P) (x : Torus) :
    combo (packet (V.script s θ.1) V.pool) V.idx (V.testAmp θ) x =
      (wheel θ.2 * V.primary s θ.1 x).re + V.reflection s θ x := by
  simp only [combo,reflection,primary,mainP,mirror,mirrorQ,synthC,mul_sum,Complex.re_sum,
    ← sum_add_distrib,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [packet,mul_sum,← sum_attach]
  exact sum_congr rfl fun m _ => V.script_pair s θ i m x

end Block

end Dilation
