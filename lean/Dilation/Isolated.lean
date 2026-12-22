import Dilation.Combos

/-!
Coprime frequency supports separate products containing one active index and one
external frequency.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

variable {ι : Type} [Fintype ι] {n : ι → ℕ} {S : Finset ℕ} {s : ℝ} {c : ℕ → ℂ}

omit [Fintype ι] in
lemma cross_inj (hi : Function.Injective n) (hn : ∀ i, 0 < n i)
    (hc : ∀ m ∈ S, ∀ i, m.Coprime (n i)) :
    Function.Injective (fun p : ι × S => n p.1 * p.2.val) := by
  rintro ⟨i,u⟩ ⟨j,v⟩ h
  change n i*u.val = n j*v.val at h
  have he : n i = n j := by
    apply Nat.dvd_antisymm
    · exact (hc v.val v.property i).symm.dvd_of_dvd_mul_right
        (h ▸ dvd_mul_right (n i) u.val : n i ∣ n j * v.val)
    · exact (hc u.val u.property j).symm.dvd_of_dvd_mul_right
        (h.symm ▸ dvd_mul_right (n j) v.val : n j ∣ n i * u.val)
  exact Prod.ext (hi he) (Subtype.ext (Nat.eq_of_mul_eq_mul_left (hn j) (he ▸ h)))

lemma disjoint_power {A : Type} [Fintype A] (b : A → ℝ) (z : A → ℂ) {j : A → ℕ}
    (h : Function.Injective j) (hj : ∀ i, 0 < j i) :
    power (fun x => ∑ i, b i * tone (z i) (j i) x) =
      ∑ i, b i^2 * (2 * ‖z i‖^2) := by
  classical
  let g := fun i x => b i * tone (z i) (j i) x
  have hh (i) : Square (g i) := (sq_cont (tone_cont ..)).const_mul _
  have h₁ (i) : vec (g i) = b i • vec (tone (z i) (j i)) :=
    vec_mul (sq_cont (tone_cont ..)) _
  rw [← vec_norm (memLp_finset_sum _ (f := g) (fun i _ => hh i)),← real_inner_self_eq_norm_sq,
    vec_sum univ (F := g) (fun i _ => hh i),sum_inner]
  refine sum_congr rfl fun i _ => ?_
  rw [inner_sum,sum_eq_single_of_mem i (mem_univ i)]
  · rw [h₁,real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq,
      vec_norm (sq_cont (tone_cont ..)),tone_power _ (hj i),sq (b i),mul_assoc]
  · intro k _ hk
    rw [h₁,h₁,real_inner_smul_left,real_inner_smul_right,tone_inner _ _ (hj i),
      if_neg (h.ne hk.symm),mul_zero,mul_zero]

lemma isolated_packet (hi : Function.Injective n) (hn : ∀ i, 0 < n i)
    (hp : ∀ m ∈ S, 0 < m) (hc : ∀ m ∈ S, ∀ i, m.Coprime (n i))
    (w : ι → ℝ) (c : ℕ → ℂ) :
    power (combo (packet c S) n w) = mass w * ∑ m ∈ S, 2*‖c m‖^2 := by
  let b := fun p : ι × S => w p.1
  let z := fun p : ι × S => c p.2.val
  let k := fun p : ι × S => n p.1 * p.2.val
  have he : combo (packet c S) n w = fun x => ∑ p, b p * tone (z p) (k p) x := by
    funext x
    rw [combo,Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    simp_rw [packet,tone_dilate,mul_sum]
    exact (sum_attach S _).symm
  rw [he,disjoint_power b z (cross_inj hi hn hc)
    (fun i => Nat.mul_pos (hn _) (hp _ i.2.property)),mass,sum_mul,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_attach S (fun j => w i^2 * (2*‖c j‖^2))

lemma isolated_le (hs : RangeOK s) (hi : Function.Injective n) (hn : ∀ i, 0 < n i)
    (hp : ∀ m ∈ S, 0 < m) (hc : ∀ m ∈ S, ∀ i, m.Coprime (n i))
    {w : ι → ℝ} (hw : mass w ≤ 1) (he : Envelope s 1 c) :
    power (combo (packet c S) n w) ≤ 2 * zetaBound s := by
  rw [isolated_packet hi hn hp hc]
  refine (mul_le_of_le_one_left (by positivity) hw).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (decay_total hs _ hp) (by norm_num : (0:ℝ)≤2))
  rw [mul_sum]
  refine sum_le_sum fun m hm => mul_le_mul_of_nonneg_left ?_ zero_le_two
  rw [← decay_sq]
  exact pow_le_pow_left₀ (norm_nonneg _) (by simpa using he m (hp m hm)) _

end Dilation
