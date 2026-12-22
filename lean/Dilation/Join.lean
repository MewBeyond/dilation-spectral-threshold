import Dilation.Glue

/-!
Join disjoint coefficient blocks and recover the normalized increments as differences of
natural sums.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

abbrev Entries (V : ℕ → Lot) := Σ j, (V j).I

def along (V : ℕ → Lot) (i : Entries V) := (V i.1).idx i.2

def joined (V : ℕ → Lot) := pad (along V) (fun i => 2^i.1 * (V i.1).amp i.2)

variable {V : ℕ → Lot} {s K : ℝ} {prices : ℕ → ℝ}

lemma Ordered.inj (ho : Ordered V) : Function.Injective (along V) := by
  rintro ⟨i,u⟩ ⟨j,v⟩ he
  change (V i).idx u = (V j).idx v at he
  have hh := (V i).loc u
  rw [he] at hh
  obtain rfl := ho.unique hh ((V j).loc v)
  rw [(V i).inj he]

lemma Ordered.join (ho : Ordered V) (j : ℕ) (i : (V j).I) :
    joined V ((V j).idx i) = 2^j * (V j).amp i := pad_apply ho.inj _ ⟨j,i⟩

lemma Ordered.gaps (ho : Ordered V) {j n : ℕ} (hn : n ∈ Ioc (V j).lo (V j).hi)
    (h : n ∉ univ.image (V j).idx) : joined V n = 0 := by
  apply pad_out
  rintro ⟨⟨k,i⟩,rfl⟩
  obtain rfl := ho.unique ((V k).loc i) hn
  exact h (mem_image_of_mem _ (mem_univ _))

lemma Ordered.bill (ho : Ordered V) (s K : ℝ) (j : ℕ) :
    (∑ i : (V j).I, charge s K (joined V) (along V ⟨j,i⟩)) =
      (4:ℝ)^j * (V j).fee s K := by
  rw [Lot.fee,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [along]
  rw [charge,if_neg ((V j).pos i).ne']
  rw [ho.join, mul_pow,← pow_mul, mul_comm j, pow_mul]
  ring

lemma Lot.fee_mono (U : Lot) (s : ℝ) {K K' : ℝ} (h : K ≤ K') :
    U.fee s K ≤ U.fee s K' :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right h (T_pos s (U.idx i)).le)) (sq_nonneg _)

lemma Ordered.budget (ho : Ordered V) (h : ∀ j, (V j).fee s (prices j) ≤ smallFee j)
    (hk : ∀ᶠ j in atTop, K ≤ prices j) : Budget s K (joined V) := by
  rw [Budget,← ho.inj.summable_iff
    (f := charge s K (joined V)) (fun n hn => by simp [charge,joined,pad_out _ _ n hn])]
  apply (summable_sigma_of_nonneg (fun _ => charge_nn ..)).mpr
  refine ⟨fun _ => (hasSum_fintype _).summable,?_⟩
  refine Summable.of_norm_bounded_eventually
    (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)) ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [hk] with j hj
  rw [tsum_fintype,Real.norm_of_nonneg (sum_nonneg (fun _ _ => charge_nn ..))]
  simp only [ho.bill]
  refine (mul_le_mul_of_nonneg_left (((V j).fee_mono s hj).trans (h j)) (by positivity :
    0 ≤ (4:ℝ)^j)).trans_eq ?_
  rw [smallFee,← mul_pow]
  norm_num

lemma segment_eq_Ioc (N : ℕ) : segment N = Ioc 0 N := by
  ext; simp

lemma series_sub (f : Torus → ℝ) (a : ℕ → ℝ) {L H : ℕ} (h : L ≤ H) (x : Torus) :
    series f a H x - series f a L x = chunk f a (Ioc L H) x := by
  rw [series,series,segment_eq_Ioc,segment_eq_Ioc,chunk,chunk,chunk,
    ← sum_Ioc_consecutive _ (Nat.zero_le L) h,add_sub_cancel_left]

lemma Ordered.diff (ho : Ordered V) (j : ℕ) (f : Torus → ℝ) (x : Torus) :
    series f (joined V) (V j).hi x - series f (joined V) (V j).lo x =
      (2:ℝ)^j * (V j).actual f x := by
  have hi : univ.image (V j).idx ⊆ Ioc (V j).lo (V j).hi := by
    intro i hh
    obtain ⟨k,_,rfl⟩ := mem_image.mp hh
    exact (V j).loc k
  rw [series_sub _ _ (V j).lt.le,chunk,← sum_subset hi (fun i he hn => by
    rw [ho.gaps he hn,zero_mul]),sum_image (V j).inj.injOn,Lot.actual,combo,mul_sum]
  exact sum_congr rfl fun _ _ => by rw [ho.join,mul_assoc]

lemma Ordered.norm_diff (ho : Ordered V) (j : ℕ) {f : Torus → ℝ} (hf : Square f) :
    vec (series f (joined V) (V j).hi) - vec (series f (joined V) (V j).lo) =
      (2:ℝ)^j • vec ((V j).actual f) := by
  rw [← vec_sub (series_sq hf _ _) (series_sq hf _ _)]
  simp_rw [ho.diff j]
  exact vec_mul (combo_sq hf (V j).pos _) _

end Dilation
