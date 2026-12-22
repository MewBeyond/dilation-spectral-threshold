import Dilation.Isolated

/-!
Pass the uniform outside estimate to the infinite expansion. Later phase choices cannot
invalidate a previous estimate.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

variable {ι : Type} [Fintype ι] {n : ι → ℕ} {S : Finset ℕ} {s : ℝ}
  {c : ℕ → ℂ} {f : Torus → ℝ}

lemma combo_tendsto (hn : ∀ i, 0 < n i) (w : ι → ℝ) (hf : Synth c f) :
    Tendsto (fun N => vec (combo (trig c N) n w)) atTop (𝓝 (vec (combo f n w))) := by
  simp_rw [combo_vec (trig_sq c _) hn,combo_vec hf.1 hn]
  refine tendsto_finset_sum _ fun i _ => ?_
  simp_rw [vec_dilate (trig_sq c _) (hn i),vec_dilate hf.1 (hn i)]
  exact ((Lp.compMeasurePreservingₗᵢ ℝ _ (preserves (hn i))).continuous.continuousAt.tendsto.comp
    hf.2).const_smul _

open scoped Classical in
lemma packet_remove (c : ℕ → ℂ) {N : ℕ} (h : S ⊆ segment N) (x : Torus) :
    trig c N x - packet c S x = packet c (((segment N) \ S).filter fun j => c j ≠ 0) x := by
  rw [trig,packet,packet,packet,← sum_sdiff_eq_sub h]
  symm
  refine sum_filter_of_ne fun i _ hi he => ?_
  exact hi (by simp [tone,he])

lemma outside_bound (hs : RangeOK s) (hi : Function.Injective n) (hn : ∀ i, 0 < n i)
    (hp : ∀ m ∈ S, 0 < m) (hc : ∀ m : ℕ, 0 < m → m ∉ S → c m ≠ 0 → ∀ i, m.Coprime (n i))
    {w : ι → ℝ} (hw : mass w ≤ 1) (he : Envelope s 1 c) (hf : Synth c f) :
    power (fun x => combo f n w x - combo (packet c S) n w x) ≤ 2 * zetaBound s := by
  classical
  have hg := combo_sq (sq_cont (packet_cont c S)) hn w
  rw [← vec_norm (f := fun x => combo f n w x - combo (packet c S) n w x)
    ((combo_sq hf.1 hn w).sub hg),vec_sub (combo_sq hf.1 hn w) hg]
  refine le_of_tendsto (((combo_tendsto hn w hf).sub_const _).norm.pow 2) ?_
  filter_upwards [eventually_ge_atTop (S.sup id)] with N hN
  have hs' : S ⊆ segment N := fun i h =>
    mem_segment.mpr ⟨hp _ h,(le_sup (f := id) h).trans hN⟩
  let V := ((segment N) \ S).filter fun j => c j ≠ 0
  have hpos (m) (hm : m ∈ V) : 0 < m :=
    (mem_segment.mp (mem_sdiff.mp (mem_filter.mp hm).1).1).1
  have hc' (m) (hm : m ∈ V) : ∀ i, m.Coprime (n i) :=
    hc m (hpos m hm) (mem_sdiff.mp (mem_filter.mp hm).1).2 (mem_filter.mp hm).2
  have hv : (fun x => combo (trig c N) n w x - combo (packet c S) n w x) =
      combo (packet c V) n w := by
    funext x
    simp only [combo,← sum_sub_distrib,← mul_sub,packet_remove c hs']
    rfl
  rw [← vec_sub (combo_sq (trig_sq ..) hn w) hg,hv,vec_norm (combo_sq (sq_cont (packet_cont ..)) hn w)]
  exact isolated_le hs hi hn hpos hc' hw he

end Dilation
