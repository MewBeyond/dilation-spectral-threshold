import Dilation.Bandwidth
import Dilation.Combos

/-!
A crude coefficient bound for finite cosine tests gives a quantitative spread estimate
after averaging copies.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace Block

variable (V : Block) {s : ℝ}

def poly (s : ℝ) (D : ℕ) := combo (trig (cosineCoeff s) D) V.idx V.coeff

lemma combo_cont {f : Torus → ℝ} (hf : Continuous f) :
    Continuous (combo f V.idx V.coeff) := by unfold combo; fun_prop

lemma poly_cont (s : ℝ) (D : ℕ) : Continuous (V.poly s D) :=
  V.combo_cont (packet_cont ..)

def scale {D : ℕ} (s : ℝ) (r : V.I × Idx D) :=
  V.coeff r.1 * (√2 * decay s r.2.val)

def freq {D : ℕ} (r : V.I × Idx D) : ℤ := ↑(V.idx r.1 * r.2.val)

lemma poly_expand (s : ℝ) (D : ℕ) (x : Torus) :
    V.poly s D x = ∑ r : V.I × Idx D, V.scale s r * cosine (V.freq r) x := by
  rw [poly,combo,Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => ?_
  rw [trig,packet,mul_sum,← sum_attach]
  change (∑ k : Idx D, V.coeff j * tone _ k.val (V.idx j • x)) = _
  refine sum_congr rfl fun k _ => ?_
  rw [tone_dilate,scale,cosine,freq,tone,cosineCoeff,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im]
  ring

lemma sum_coeff : (∑ i, V.coeff i)^2 ≤ (Fintype.card V.I:ℝ) := by
  have hh := sum_mul_sq_le_sq_mul_sq univ V.coeff (fun _ => 1)
  simpa using hh.trans (mul_le_of_le_one_left (by positivity) V.unit)

lemma poly_mass (hs : RangeOK s) (D : ℕ) :
    (∑ r : V.I × Idx D, |V.scale s r|) ≤ √(Fintype.card V.I:ℝ) * (2*D) := by
  rw [Fintype.sum_prod_type]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le V.sum_coeff)
    (by positivity : 0 ≤ 2*(D:ℝ)))
  rw [sum_mul]
  refine sum_le_sum fun j _ => ?_
  calc
    _ ≤ ∑ _ : Idx D, V.coeff j * 2 := sum_le_sum fun k _ => by
      have h₁ : decay s k.val ≤ 1 := exp_le_one_iff.mpr <|
        mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs.pos.le)
          (log_nonneg (by exact_mod_cast idx_pos k))
      have h₂ : √(2:ℝ) ≤ 2 := by rw [sqrt_le_iff]; norm_num
      rw [scale,abs_of_nonneg (mul_nonneg (V.nn j) (mul_nonneg (sqrt_nonneg _)
        (decay_pos ..).le))]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_of_le_one_right (sqrt_nonneg _) h₁).trans h₂) (V.nn j)
    _ = _ := by simp [Idx];ring

lemma poly_scatter {ι : Type} [Fintype ι] [Nonempty ι] {i : ι → ℕ}
    (hi : Function.Injective i) (hp : ∀ j, 0 < i j) (hs : RangeOK s) (D : ℕ) :
    power (fun x => roll i (V.poly s D) x - power (V.poly s D)) ≤
      16 * (Fintype.card V.I:ℝ)^2 * D^4 / Fintype.card ι := by
  have hh (x : Torus) := cosine_square (V.scale (D := D) s) V.freq x
  simp_rw [← V.poly_expand] at hh
  refine le_trans (spectrum_scatter hi hp _ _ (V.poly_cont s D) hh) ?_
  rw [cosine_cost,← pow_mul,show 2*2=4 by decide]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  refine (pow_le_pow_left₀ (by positivity) (V.poly_mass hs D) 4).trans_eq ?_
  rw [mul_pow,show (√(Fintype.card V.I:ℝ))^4 = (Fintype.card V.I:ℝ)^2 by
    rw [show (4:ℕ)=2*2 by decide,pow_mul,Real.sq_sqrt (by positivity)]]
  ring

end Block

end Dilation
