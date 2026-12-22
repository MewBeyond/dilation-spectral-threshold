import Dilation.CosineCut
import Dilation.Fee
import Dilation.Copies

/-!
Track real amplitudes, norms and errors under a fresh-prime lift of a finite block.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

def copyAmp (V : Block) (P : Finset ℕ) (E : ℝ) (ε : P → Bool) (z : P × V.I) :=
  (signAt ε z.1 * V.coeff z.2) / √((Fintype.card P:ℝ)*E)

variable {V : Block} {P : Finset ℕ} {E s : ℝ}

lemma copy_mass (V : Block) [Nonempty P] (hE : 0 < E) (ε : P → Bool) :
    E * mass (copyAmp V P E ε) ≤ 1 := by
  have hc : 0 < (Fintype.card P:ℝ) := by exact_mod_cast Fintype.card_pos
  rw [mass,Fintype.sum_prod_type]
  simp only [copyAmp,div_pow,mul_pow,sign_sq,one_mul,← sum_div,
    Real.sq_sqrt (by positivity : 0 ≤ (Fintype.card P:ℝ)*E),sum_const,card_univ,nsmul_eq_mul]
  change E * ((Fintype.card P:ℝ) * mass V.coeff / _) ≤ _
  field_simp
  exact V.unit

lemma copy_combo (V : Block) (E : ℝ) (ε : P → Bool) (f : Torus → ℝ) (x : Torus) :
    combo f (replica V P) (copyAmp V P E ε) x =
      toss Subtype.val (combo f V.idx V.coeff) E ε x := by
  rw [combo,Fintype.sum_prod_type,toss,signed,sum_div]
  refine sum_congr rfl fun p _ => ?_
  rw [combo,mul_sum,sum_div]
  refine sum_congr rfl fun j _ => ?_
  rw [copyAmp,replica,mul_comm p.val,mul_smul]
  ring

lemma copy_drift (V : Block) (s E : ℝ) (D : ℕ) (ε : P → Bool) (f : Torus → ℝ) (x : Torus) :
    combo f (replica V P) (copyAmp V P E ε) x -
      toss Subtype.val (V.poly s D) E ε x = toss Subtype.val (V.drift f s D) E ε x := by
  simp only [copy_combo,toss,signed,Block.drift,mul_sub,sum_sub_distrib,sub_div]

lemma Synth.unique {c : ℕ → ℂ} {f g : Torus → ℝ} (hf : Synth c f) (hg : Synth c g) :
    vec f = vec g := tendsto_nhds_unique hf.2 hg.2

lemma combo_same {ι : Type} [Fintype ι] {i : ι → ℕ} (hi : ∀ j, 0 < i j)
    (a : ι → ℝ) {c : ℕ → ℂ} {f g u : Torus → ℝ} (hf : Synth c f)
    (hg : Synth c g) (hu : Square u) :
    power (fun x => combo f i a x - u x) = power (fun x => combo g i a x - u x) := by
  have h (v : Torus → ℝ) (hv : Square v) :
      power (fun x => combo v i a x - u x) =
        ‖(∑ j, a j • vec (fun x => v (i j • x))) - vec u‖^2 := by
    rw [← vec_norm (f := fun x => combo v i a x - u x) ((combo_sq hv hi a).sub hu),
      vec_sub (combo_sq hv hi a) hu,combo_vec hv hi]
  rw [h f hf.1,h g hg.1]
  simp_rw [vec_dilate hf.1 (hi _),vec_dilate hg.1 (hi _),hf.unique hg]

lemma Fresh.replica_pos (h : Fresh V P) (j : P × V.I) : 0 < replica V P j :=
  Nat.mul_pos (h.prime _ j.1.property).pos (V.pos _)

end Dilation
