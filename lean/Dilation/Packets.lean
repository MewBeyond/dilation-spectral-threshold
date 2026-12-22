import Dilation.Waves
import Dilation.DivisorGram

/-!
Construct the positive-frequency expansion with summable squared envelope and a
quantitative error in the Hilbert norm.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

open scoped ComplexConjugate

def packet (c : ℕ → ℂ) (S : Finset ℕ) (x : Torus) := ∑ j ∈ S, tone (c j) j x

def trig (c : ℕ → ℂ) (N : ℕ) := packet c (segment N)

def Envelope (s B : ℝ) (c : ℕ → ℂ) : Prop := ∀ j : ℕ, 0 < j → ‖c j‖ ≤ B * decay s j

def Synth (c : ℕ → ℂ) (f : Torus → ℝ) : Prop :=
  Square f ∧ Tendsto (fun N => vec (trig c N)) atTop (𝓝 (vec f))

def Admissible (s : ℝ) (f : Torus → ℝ) : Prop :=
  Square f ∧ hat f 0 = 0 ∧ ∃ B : ℝ, 0 ≤ B ∧ ∀ j : ℤ, j ≠ 0 → ‖hat f j‖ ≤ B * decay s j.natAbs

variable {s B : ℝ} {c : ℕ → ℂ} {N D : ℕ}

lemma packet_cont (c : ℕ → ℂ) (S : Finset ℕ) : Continuous (packet c S) :=
  continuous_finset_sum S (fun _ _ => tone_cont ..)

lemma trig_sq (c : ℕ → ℂ) (N : ℕ) : Square (trig c N) :=
  sq_cont (packet_cont ..)

lemma packet_vec (c : ℕ → ℂ) (S : Finset ℕ) :
    vec (packet c S) = ∑ i ∈ S, vec (tone (c i) i) :=
  vec_sum S (F := fun i => tone (c i) i) (fun _ _ => sq_cont (tone_cont ..))

lemma packet_power (c : ℕ → ℂ) (S : Finset ℕ) (hS : ∀ j ∈ S, 0 < j) :
    power (packet c S) = ∑ j ∈ S, 2 * ‖c j‖^2 := by
  rw [← vec_norm (sq_cont (packet_cont ..)),← real_inner_self_eq_norm_sq,packet_vec,sum_inner]
  refine sum_congr rfl fun j hj => ?_
  rw [inner_sum,sum_eq_single_of_mem j hj]
  · rw [tone_inner _ _ (hS j hj),if_pos rfl,Complex.mul_conj,Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  · intros i _ h
    rw [tone_inner _ _ (hS j hj),if_neg (Ne.symm h)]

def packetTail (s B x : ℝ) := 2 * B^2 * (decay (2*s-1) (x/2) / (2*s-1))

lemma packet_le (hs : RangeOK s) (hc : Envelope s B c) {x : ℝ} (hx : 1 ≤ x)
    (S : Finset ℕ) (h : ∀ j ∈ S, x < j) :
    power (packet c S) ≤ packetTail s B x := by
  have h' (j) (hj : j ∈ S) : 0 < j := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hx).trans (h j hj)
  rw [packet_power c S h',packetTail]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (tail_decay hs.twice hx h) (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun j hj => ?_
  rw [← decay_sq, mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hc j (h' j hj)) _) (by norm_num)

lemma trig_diff (hs : RangeOK s) (hc : Envelope s B c) (hD : 0 < D) (h : D ≤ N) :
    ‖vec (trig c N) - vec (trig c D)‖^2 ≤ packetTail s B D := by
  have he : segment D ⊆ segment N := fun j hj => mem_segment.mpr
    ⟨(mem_segment.mp hj).1,(mem_segment.mp hj).2.trans h⟩
  have h' (j) (hj : j ∈ segment N \ segment D) : (D : ℝ) < j := by
    simp at hj
    exact_mod_cast (by omega : D < j)
  rw [trig,trig,packet_vec,packet_vec,← sum_sdiff_eq_sub he,← packet_vec,
    vec_norm (sq_cont (packet_cont ..))]
  exact packet_le hs hc (by exact_mod_cast hD) _ h'

lemma packetTail_zero (hs : RangeOK s) (B : ℝ) :
    Tendsto (fun N : ℕ => packetTail s B N) atTop (𝓝 0) := by
  have h : Tendsto (fun N : ℕ => log ((N:ℝ)/2)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num : (0:ℝ)<2))
  have he := tendsto_exp_atBot.comp
    (h.const_mul_atTop_of_neg (show -(2*s-1)<0 by linarith [hs.twice]))
  simpa [Function.comp_def,packetTail,decay] using
    (he.div_const (2*s-1)).const_mul (2 * B^2)

lemma Envelope.synth (hc : Envelope s B c) (hs : RangeOK s) :
    ∃ f : Torus → ℝ, Synth c f := by
  have h : CauchySeq (fun N => vec (trig c N)) := by
    refine Metric.cauchySeq_iff'.mpr fun ε hε => ?_
    obtain ⟨D,hD,hD'⟩ := ((eventually_gt_atTop (0:ℕ)).and
      ((packetTail_zero hs B).eventually (gt_mem_nhds (sq_pos_of_pos hε)))).exists
    refine ⟨D,fun N hN => ?_⟩
    rw [dist_eq_norm]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le ((trig_diff hs hc hD hN).trans_lt hD')
  obtain ⟨v,hv⟩ := cauchySeq_tendsto_of_complete h
  exact ⟨v,Lp.memLp v,by rw [vec_id];exact hv⟩

lemma Synth.error {f : Torus → ℝ} (hf : Synth c f) (hs : RangeOK s)
    (hc : Envelope s B c) (hD : 0 < D) :
    power (fun x => f x - trig c D x) ≤ packetTail s B D := by
  rw [← vec_norm (f := fun x => f x - trig c D x) (hf.1.sub (trig_sq c D)),vec_sub hf.1 (trig_sq c D)]
  exact le_of_tendsto ((hf.2.sub_const _).norm.pow 2)
    ((eventually_ge_atTop D).mono (fun _ h => trig_diff hs hc hD h))

end Dilation
