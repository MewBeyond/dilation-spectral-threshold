import Dilation.LineUnbounded

/-!
Identify the exact cosine Gram constant and the common-multiple cutoff.
-/
noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

variable {s : ℝ} {N m n : ℕ}

/-- The absolutely convergent sum over positive indices for the cosine Gram constant. -/
def zetaSum (s : ℝ) := ∑' j : ℕ, ((j:ℝ)+1)^(-(2*s))

lemma zeta_piece (s : ℝ) (N : ℕ) :
    ∑ j ∈ segment N, decay (2*s) j =
      ∑ j ∈ range N, ((j:ℝ)+1)^(-(2*s)) := by
  have h : Ico 1 N.succ = Icc 1 N := Ico_succ_right_eq_Icc 1 N
  rw [segment,← h,sum_Ico_eq_sum_range,Nat.succ_sub_one]
  refine sum_congr rfl fun j _ => ?_
  rw [Nat.cast_add,Nat.cast_one,add_comm (1 : ℝ),rpow_def_of_pos (by positivity),decay,mul_comm]

lemma zeta_converges (hs : RangeOK s) :
    HasSum (fun j : ℕ => ((j:ℝ)+1)^(-(2*s))) (zetaSum s) := by
  refine (summable_of_sum_range_le (fun j : ℕ => show 0 ≤ ((j:ℝ)+1)^(-(2*s)) by positivity)
    (c := zetaBound s) ?_).hasSum
  intro N
  rw [← zeta_piece]
  exact decay_total hs _ fun _ h => (mem_segment.mp h).1

lemma multiples (s : ℝ) (N : ℕ) (hm : 0 < m) :
    ∑ k : Idx N, divWeight s m k.val = ∑ j ∈ segment (N/m), decay s j := by
  let S := (segment N).filter (m ∣ ·)
  have back (k) (hk : k ∈ S) : k / m ∈ segment (N/m) := by
    obtain ⟨h,h'⟩ := mem_filter.mp hk
    obtain ⟨u,v⟩ := mem_segment.mp h
    exact mem_segment.mpr ⟨Nat.div_pos (Nat.le_of_dvd u h') hm,Nat.div_le_div_right v⟩
  have into (j) (hj : j ∈ segment (N/m)) : m*j ∈ S := by
    obtain ⟨u,v⟩ := mem_segment.mp hj
    exact mem_filter.mpr ⟨mem_segment.mpr ⟨Nat.mul_pos hm u,by
      rw [Nat.mul_comm]
      exact (Nat.le_div_iff_mul_le hm).mp v⟩,dvd_mul_right ..⟩
  refine (sum_attach (segment N) (divWeight s m)).trans ?_
  refine (sum_subset (show S ⊆ segment N from filter_subset _ _) (f := divWeight s m) ?_).symm.trans ?_
  · intro k hk h
    exact if_neg (fun hh => h (mem_filter.mpr ⟨hk,hh⟩))
  · symm
    refine sum_bij' (fun j _ => m*j) (fun k _ => k/m) into back ?_ ?_ ?_
    · exact fun j _ => Nat.mul_div_cancel_left _ hm
    · exact fun k hk => Nat.mul_div_cancel' (mem_filter.mp hk).2
    · exact fun j hj => (divWeight_mul s hm (mem_segment.mp hj).1).symm

theorem divisor_gram_exact (s : ℝ) (N : ℕ) (hm : 0 < m) (hn : 0 < n) :
    divGram s N m n =
      G s m n * ∑ j ∈ segment (N/m.lcm n), decay (2*s) j := by
  unfold divGram
  simp_rw [divWeight_product s hm hn,← mul_sum,multiples _ N (Nat.lcm_pos hm hn)]

/-- The two frequency caps truncate the common multiple at the smaller row budget. -/
lemma overlap_exact (s : ℝ) (N : ℕ) (hm : 0 < m) (hn : 0 < n) :
    overlap s (segment N) m n = divGram s (min (m*N) (n*N)) m n := by
  let A := ((segment N) ×ˢ (segment N)).filter (fun p => m*p.1 = n*p.2)
  let B := (segment (min (m*N) (n*N))).filter (m.lcm n ∣ ·)
  let w := fun k => divWeight s m k * divWeight s n k
  have ex (k) (hk : k ∈ B) : m*(k/m) = k ∧ n*(k/n) = k := by
    have h := (mem_filter.mp hk).2
    exact ⟨Nat.mul_div_cancel' ((Nat.dvd_lcm_left ..).trans h),
      Nat.mul_div_cancel' ((Nat.dvd_lcm_right ..).trans h)⟩
  have back (k) (hk : k ∈ B) : (k/m,k/n) ∈ A := by
    obtain ⟨h,h'⟩ := mem_filter.mp hk
    obtain ⟨u,v⟩ := mem_segment.mp h
    obtain ⟨r,t⟩ := le_min_iff.mp v
    have step (a : ℕ) (ha : 0 < a) (ha' : a ∣ k) (hN : k ≤ a*N) : k/a ∈ segment N :=
      mem_segment.mpr ⟨Nat.div_pos (Nat.le_of_dvd u ha') ha,
        (Nat.div_le_div_right hN).trans (Nat.mul_div_cancel_left N ha).le⟩
    exact mem_filter.mpr ⟨mem_product.mpr
      ⟨step m hm ((Nat.dvd_lcm_left ..).trans h') r,
       step n hn ((Nat.dvd_lcm_right ..).trans h') t⟩,(ex k hk).1.trans (ex k hk).2.symm⟩
  have data (p) (hp : p ∈ A) :
      (0 < p.1 ∧ p.1 ≤ N) ∧ (0 < p.2 ∧ p.2 ≤ N) ∧ m*p.1 = n*p.2 := by
    obtain ⟨h,h'⟩ := mem_filter.mp hp
    exact ⟨mem_segment.mp (mem_product.mp h).1,mem_segment.mp (mem_product.mp h).2,h'⟩
  have into (p) (hp : p ∈ A) : m*p.1 ∈ B := by
    obtain ⟨⟨u,r⟩,⟨_,t⟩,e⟩ := data p hp
    exact mem_filter.mpr ⟨mem_segment.mpr ⟨Nat.mul_pos hm u,
      le_min (Nat.mul_le_mul_left _ r) (e.le.trans (Nat.mul_le_mul_left _ t))⟩,
      Nat.lcm_dvd (dvd_mul_right ..) (e.symm ▸ dvd_mul_right n p.2)⟩
  calc
    overlap s (segment N) m n = ∑ k ∈ B, w k := by
      rw [overlap,← sum_product',← sum_filter]
      refine sum_bij' (fun p _ => m*p.1) (fun k _ => (k/m,k/n)) into back ?_ ?_ ?_
      · intro p hp
        refine Prod.ext (Nat.mul_div_cancel_left _ hm) ?_
        change (m*p.1)/n = p.2
        rw [(data p hp).2.2,Nat.mul_div_cancel_left _ hn]
      · exact fun k hk => (ex k hk).1
      · intro p hp
        obtain ⟨⟨u,_⟩,⟨v,_⟩,e⟩ := data p hp
        change _ = divWeight s m (m*p.1) * divWeight s n (m*p.1)
        rw [divWeight_mul s hm u,e,divWeight_mul s hn v]
    _ = ∑ k ∈ segment (min (m*N) (n*N)), w k := by
      refine sum_subset (filter_subset _ _) fun k hk h => ?_
      have hh : ¬ m.lcm n ∣ k := fun u => h (mem_filter.mpr ⟨hk,u⟩)
      rw [show w k = _ from divWeight_product s hm hn k,divWeight,if_neg hh,mul_zero]
    _ = divGram s (min (m*N) (n*N)) m n := (sum_attach _ w).symm

lemma overlap_limit (hs : RangeOK s) (hm : 0 < m) (hn : 0 < n) :
    Tendsto (fun N => overlap s (segment N) m n) atTop (𝓝 (G s m n * zetaSum s)) := by
  have hg : Tendsto (fun N => min (m*N) (n*N) / m.lcm n) atTop atTop := by
    refine tendsto_atTop.2 fun i => ?_
    filter_upwards [eventually_ge_atTop (i*m.lcm n)] with N hN
    exact (Nat.le_div_iff_mul_le (Nat.lcm_pos hm hn)).mpr (le_min
      (hN.trans (Nat.le_mul_of_pos_left N hm)) (hN.trans (Nat.le_mul_of_pos_left N hn)))
  simp_rw [overlap_exact s _ hm hn,divisor_gram_exact s _ hm hn,zeta_piece]
  exact tendsto_const_nhds.mul ((zeta_converges hs).tendsto_sum_nat.comp hg)

theorem IsCosine.corr_exact (hs : RangeOK s) {f : Torus → ℝ} (hf : IsCosine s f)
    (hm : 0 < m) (hn : 0 < n) :
    correlation f m n = G s m n * zetaSum s := by
  have h := Synth.corr hf hm hn
  simp_rw [cosine_trig s _ hm n] at h
  exact tendsto_nhds_unique h (overlap_limit hs hm hn)

lemma line_correlation {f : Torus → ℝ} (hf : Square f) (hm : 0 < m) (hn : 0 < n) :
    ∫ x, onLine f (m*x) * onLine f (n*x) ∂unitMeasure = correlation f m n := by
  have he (i : ℕ) (x : ℝ) : reduce (i*x) = i • reduce x := by
    rw [reduce,reduce,← AddCircle.coe_nsmul,nsmul_eq_mul]
  rw [correlation,vec_inner (hf.dilate hm) (hf.dilate hn),← int_line]
  simp only [onLine,he]

theorem cosine_gram_exact (hs : RangeOK s) {f : ℝ → ℝ}
    (hf : RealClass s f) (hc : CosineLimit s f) (hm : 0 < m) (hn : 0 < n) :
    ∫ x, f (m*x) * f (n*x) ∂unitMeasure = G s m n * zetaSum s := by
  obtain ⟨g,hg,rfl⟩ := hf.lift
  rw [line_correlation hg.1 hm hn]
  exact (cosine_lift hg.1 hc).corr_exact hs hm hn

/-- The same overlap gives the majorant for any admissible positive-frequency envelope. -/
theorem gram_exact_bound (hs : RangeOK s) {f : ℝ → ℝ} (hf : RealClass s f)
    {B : ℝ} (hB : ∀ i : ℕ, 0 < i → ‖FourierAt f i‖ ≤ B * (i : ℝ)^(-s))
    (hm : 0 < m) (hn : 0 < n) :
    |∫ x, f (m*x) * f (n*x) ∂unitMeasure| ≤ 2 * B^2 * (G s m n * zetaSum s) := by
  obtain ⟨g,hg,rfl⟩ := hf.lift
  obtain ⟨_,_,c,_,hc⟩ := hg.series hs
  have he : Envelope s B c := by
    intro i hi
    have h := hB i hi
    rw [line_hat,hc.hat_nat i,if_neg hi.ne',rpow_def_of_pos (by positivity),mul_comm (log _)] at h
    exact h
  rw [line_correlation hg.1 hm hn]
  exact le_of_tendsto_of_tendsto (hc.corr hm hn).abs
    (tendsto_const_nhds.mul (overlap_limit hs hm hn))
    (.of_forall fun N => trig_bound he N hm n)

end Dilation
