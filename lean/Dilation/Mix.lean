import Dilation.Cut

/-!
The finite supremum is attained. Mixing squared coordinates makes cost affine and
adjacency concave.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

variable {d : ℕ} {x y : Vec d} {t r : ℝ}

lemma rays_compact (d : ℕ) : IsCompact {x : Vec d | Ray x} := by
  have he : {x : Vec d | Ray x} = Set.Icc (0 : Vec d) 1 ∩ {x | mass x = 1} := by
    ext x
    constructor
    · intro h
      refine ⟨⟨h.nn,fun i => ?_⟩,h.one⟩
      change x i ≤ (1 : ℝ)
      refine le_of_sq_le_sq ?_ zero_le_one
      rw [one_pow, ← h.one]
      exact single_le_sum (f := fun j => (x j)^2) (fun j _ => sq_nonneg _) (mem_univ i)
    · exact fun h => ⟨h.1.1,h.2⟩
  rw [he]
  exact isCompact_Icc.inter_right (isClosed_eq (by unfold mass; fun_prop) continuous_const)

lemma cap_attained (d : ℕ) (hr : 0 ≤ r) :
    ∃ x : Vec d, Ray x ∧ gain r x = cap d r := by
  obtain ⟨v,h,m⟩ := (rays_compact d).exists_isMaxOn ⟨origin d,origin_ray d⟩
    (f := gain r) (by unfold gain step cost; fun_prop)
  exact ⟨v,h,(le_cap h hr).antisymm (cap_le fun _ hy => m hy)⟩

def mix (t : ℝ) (x y : Vec d) : Vec d := fun i => √(t*x i^2 + (1-t)*y i^2)

lemma mix_sq (ht : 0 ≤ t) (ht' : t ≤ 1) (x y : Vec d) (i : Fin (d+1)) :
    mix t x y i ^ 2 = t*x i^2 + (1-t)*y i^2 := by
  have := sub_nonneg.mpr ht'
  exact sq_sqrt (by positivity)

lemma mix_ray (ht : 0 ≤ t) (ht' : t ≤ 1) (hx : Ray x) (hy : Ray y) :
    Ray (mix t x y) := by
  refine ⟨fun _ => sqrt_nonneg _,?_⟩
  unfold mass
  simp_rw [mix_sq ht ht',sum_add_distrib,← mul_sum]
  change t * mass x + (1-t) * mass y = 1
  rw [hx.one, hy.one]
  ring

lemma mix_cost (ht : 0 ≤ t) (ht' : t ≤ 1) (x y : Vec d) :
    cost (mix t x y) = t * cost x + (1-t) * cost y := by
  unfold cost
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by rw [mix_sq ht ht']; ring

lemma mix_step (ht : 0 ≤ t) (ht' : t ≤ 1) (x y : Vec d) :
    t * step x + (1-t) * step y ≤ step (mix t x y) := by
  unfold step
  rw [mul_left_comm t, mul_left_comm (1-t), ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => le_of_sq_le_sq ?_ (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _))
  rw [mul_pow,mix_sq ht ht',mix_sq ht ht']
  nlinarith only [mul_nonneg (mul_nonneg ht (sub_nonneg.mpr ht'))
    (sq_nonneg (x i.castSucc*y i.succ-y i.castSucc*x i.succ))]

end Dilation
