import Dilation.Maximal

/-!
Summability of the maximal norms controls all prefixes in the Hilbert space and almost
everywhere with the same limit.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

/-- Prefix control in a Banach space, including the right endpoint. -/
lemma dyadic_limit {E : Type} [NormedAddCommGroup E] [CompleteSpace E]
    (u : ℕ → E) {v : ℕ → ℝ} (hv : Summable v)
    (h : ∀ j n : ℕ, 2^j ≤ n → n ≤ 2^(j+1) → ‖u n - u (2^j)‖ ≤ v j) :
    ∃ z, Tendsto u atTop (𝓝 z) := by
  let w := fun j : ℕ => u (2^j)
  have hs : Summable (fun j => w (j+1) - w j) :=
    hv.of_norm_bounded (fun j => h j _ (by rw [pow_succ];omega) le_rfl)
  obtain ⟨z,hz⟩ := hs
  have hl : Tendsto w atTop (𝓝 (z+w 0)) := by
    have ht := (hz.comp tendsto_finset_range).add_const (w 0)
    simpa only [Function.comp_def,sum_range_sub,sub_add_cancel] using ht
  have hd : Tendsto (Nat.log 2) atTop atTop :=
    tendsto_atTop.2 fun n => (eventually_ge_atTop (2^n)).mono fun _ hn =>
      Nat.le_log_of_pow_le (by decide) hn
  have h' : Tendsto (fun n => u n - w (Nat.log 2 n)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ (hv.tendsto_atTop_zero.comp hd)
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact h _ _ (Nat.pow_log_le_self 2 hn.ne') (Nat.lt_pow_succ_log_self (by decide) n).le
  exact ⟨z + w 0,by simpa [Function.comp_def] using h'.add (hl.comp hd)⟩

lemma ae_subsequence {f : ℕ → Torus → ℝ} (hf : ∀ j, Square (f j)) {z : H₂}
    (hz : Tendsto (fun j => vec (f j)) atTop (𝓝 z)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧
      ∀ᵐ x ∂haar, Tendsto (fun i => f (ns i) x) atTop (𝓝 (z x)) := by
  obtain ⟨ns,hm,ht⟩ := (tendstoInMeasure_of_tendsto_Lp hz).exists_seq_tendsto_ae
  refine ⟨ns,hm,?_⟩
  have ha : ∀ᵐ x ∂haar, ∀ j, vec (f j) x = f j x := ae_all_iff.mpr fun j => vec_ae (hf j)
  filter_upwards [ht,ha] with x hx hy
  exact hx.congr' (.of_forall fun i => hy (ns i))

lemma ae_sum_of_vec {f : ℕ → Torus → ℝ} (hf : ∀ j, Square (f j)) (hn : ∀ j x, 0 ≤ f j x)
    (hs : Summable (fun j => ‖vec (f j)‖)) :
    ∀ᵐ x ∂haar, Summable (fun j => f j x) := by
  let g := fun n : ℕ => fun x => ∑ i ∈ range n, f i x
  have hg (n) : Square (g n) := memLp_finset_sum _ fun i _ => hf i
  obtain ⟨z,hz⟩ := hs.of_norm
  have ht : Tendsto (fun n => vec (g n)) atTop (𝓝 z) := by
    refine (hz.comp tendsto_finset_range).congr' (.of_forall fun n => ?_)
    exact (vec_sum _ (F := f) (fun i _ => hf i)).symm
  obtain ⟨ns,hm,hh⟩ := ae_subsequence hg ht
  filter_upwards [hh] with x hx
  refine summable_of_sum_range_le (fun i => hn i x) (c := z x) fun n => ge_of_tendsto hx ?_
  filter_upwards [hm.tendsto_atTop.eventually (eventually_ge_atTop n)] with i hi
  exact sum_le_sum_of_subset_of_nonneg (range_mono hi) (fun k _ _ => hn k x)

def Converges (f : Torus → ℝ) (a : ℕ → ℝ) :=
  ∃ z : H₂, Tendsto (fun n => vec (series f a n)) atTop (𝓝 z) ∧
    ∀ᵐ x ∂haar, Tendsto (fun n => series f a n x) atTop (𝓝 (z x))

def majorant (f : Torus → ℝ) (a : ℕ → ℝ) (j : ℕ) := control f a j (2^j)

lemma majorant_bound (f : Torus → ℝ) (a : ℕ → ℝ) (j n : ℕ) (h : 2^j ≤ n)
    (h' : n ≤ 2^(j+1)) (x : Torus) :
    |spanSum f a 1 n x - spanSum f a 1 (2^j) x| ≤ majorant f a j x := by
  rw [prefix_split f a (by exact Nat.one_le_pow _ _ (by decide) : 1 ≤ 2^j) h,add_sub_cancel_left]
  exact prefix_le f a x j h (by rw [pow_succ] at h'; omega)

lemma global_convergence {f : Torus → ℝ} {a : ℕ → ℝ} (hf : Square f)
    (hs : Summable fun j => ‖vec (majorant f a j)‖) : Converges f a := by
  have ha (n) : Square (spanSum f a 1 n) := prefix_sq hf a (by decide) n
  have hb (j) : Square (majorant f a j) := control_sq hf a _ (by positivity)
  obtain ⟨z,hz⟩ := dyadic_limit (fun n => vec (spanSum f a 1 n)) hs (by
    intro j n h h'
    rw [← vec_sub (ha n) (ha (2^j))]
    exact prefix_mono ((ha n).sub (ha _)) (hb j) (majorant_bound f a j n h h'))
  have he (n : ℕ) : series f a n = spanSum f a 1 (n+1) := by
    have hi : segment n = Ico 1 (n+1) := by ext; simp; omega
    rw [series,hi,spanSum]
  have h1 : Tendsto (fun n : ℕ => n+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_succ _) tendsto_id
  refine ⟨z,(hz.comp h1).congr' (.of_forall fun n => congrArg vec (he n).symm),?_⟩
  obtain ⟨ns,hm,ht⟩ := ae_subsequence ha hz
  filter_upwards [ht,ae_sum_of_vec hb (fun _ _ => control_nn ..) hs] with x hx hsx
  obtain ⟨u,hu⟩ := dyadic_limit (fun n => spanSum f a 1 n x) hsx
    (fun j n h h' => majorant_bound f a j n h h' x)
  have e := tendsto_nhds_unique hx (hu.comp hm.tendsto_atTop)
  rw [e]
  exact (hu.comp h1).congr' (.of_forall fun n => congrFun (he n).symm x)

end Dilation
