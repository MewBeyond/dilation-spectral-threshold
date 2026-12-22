import Dilation.Script

/-!
Every admissible completion satisfies the same error bound, including the reflected and
external frequencies.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

open scoped ComplexConjugate

lemma power_pair {f g : Torus → ℝ} (hf : Square f) (hg : Square g) :
    power (fun x => f x + g x) ≤ 2 * power f + 2 * power g := by
  rw [← vec_norm (f := fun x => f x + g x) (hf.add hg),vec_add hf hg,← vec_norm hf,← vec_norm hg]
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le ..) 2).trans
    (by nlinarith [sq_nonneg (‖vec f‖ - ‖vec g‖)])

lemma power_div (f : Torus → ℝ) {E : ℝ} (hE : 0 < E) :
    power (fun x => f x / √E) = power f / E := by
  simp only [power,div_pow,Real.sq_sqrt hE.le,integral_div]

namespace Block

variable (V : Block) {s : ℝ} {P : Finset ℕ} {f : Torus → ℝ} {c : ℕ → ℂ}

lemma reflection_cont (s : ℝ) (θ : V.Menu P) : Continuous (V.reflection s θ) := by
  have := V.mirror_continuous s θ.1
  unfold reflection
  fun_prop

lemma reflection_bound (s : ℝ) (θ : V.Menu P) :
    power (V.reflection s θ) ≤ V.mirrorLoss s θ.1 := by
  have h := V.mirror_continuous s θ.1
  refine integral_mono (sq_cont (V.reflection_cont s θ)).integrable_sq
    (int_cont (h.norm.pow 2)) fun x => ?_
  have he : |V.reflection s θ x| ≤ ‖V.mirror s θ.1 x‖ := by
    simpa only [norm_mul,RCLike.norm_conj,wheel_norm,one_mul] using
      Complex.abs_re_le_norm (conj (wheel θ.2) * V.mirror s θ.1 x)
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) he 2

lemma fit_identity (s : ℝ) (θ : V.Menu P) (f : Torus → ℝ)
    (hc : ∀ m ∈ V.pool, c m = V.script s θ.1 m) (x : Torus) :
    combo f V.idx (V.realAmp s θ) x - V.signal s θ x =
      (V.reflection s θ x + (combo f V.idx (V.testAmp θ) x -
        combo (packet c V.pool) V.idx (V.testAmp θ) x)) / √(V.load s) := by
  have he : packet c V.pool = packet (V.script s θ.1) V.pool := by
    funext y
    exact sum_congr rfl fun m hm => by rw [hc _ hm]
  rw [he,V.script_sum]
  unfold signal realAmp combo
  simp_rw [div_mul_eq_mul_div,← sum_div]
  ring

theorem completion_loss (hs : RangeOK s) (θ : V.Menu P) (he : 0 < V.load s)
    (hf : Synth c f) (h : Envelope s 1 c) (hc : ∀ m ∈ V.pool, c m = V.script s θ.1 m)
    (hu : ∀ m : ℕ, 0 < m → m ∉ V.pool → c m ≠ 0 → ∀ i, m.Coprime (V.idx i)) :
    power (fun x => combo f V.idx (V.realAmp s θ) x - V.signal s θ x) ≤ V.penalty s θ := by
  simp_rw [V.fit_identity s θ f hc]
  rw [power_div _ he,penalty]
  apply div_le_div_of_nonneg_right _ he.le
  let g := fun x => combo f V.idx (V.testAmp θ) x - combo (packet c V.pool) V.idx (V.testAmp θ) x
  have hg : Square g := (combo_sq hf.1 V.pos (V.testAmp θ)).sub
    (combo_sq (sq_cont (packet_cont c V.pool)) V.pos _)
  have hout : power g ≤ 2*zetaBound s :=
    outside_bound hs V.inj V.pos (fun _ hm => V.pool_pos hm) hu (V.test_mass θ) h hf
  refine (power_pair (sq_cont (V.reflection_cont s θ)) hg).trans ?_
  linarith [V.reflection_bound s θ]

end Block

end Dilation
