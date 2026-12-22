import Dilation.Edge

/-!
A common multiple is a multiple of the least common multiple. The first shared row
already gives the GCD weight.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

/-- The real coefficients of the triangular divisor operator. -/
def divWeight (s : ℝ) (m k : ℕ) := if m ∣ k then exp (-s*(log k - log m)) else 0

variable {m n k : ℕ} {s : ℝ}

lemma divWeight_nn (s : ℝ) (m k : ℕ) : 0 ≤ divWeight s m k := by
  unfold divWeight
  split
  · exact (exp_pos _).le
  · exact le_rfl

lemma divWeight_diag (s : ℝ) (m : ℕ) : divWeight s m m = 1 := by simp [divWeight]

lemma divWeight_rpow (s : ℝ) (hm : 0 < m) (hk : 0 < k) :
    divWeight s m k = if m ∣ k then ((m:ℝ)/k)^s else 0 := by
  unfold divWeight
  split
  · rw [rpow_def_of_pos (by positivity),log_div (by positivity) (by positivity)]
    ring_nf
  · rfl

lemma divWeight_mul (s : ℝ) (hm : 0 < m) (hk : 0 < k) :
    divWeight s m (m*k) = decay s k := by
  rw [divWeight,if_pos (dvd_mul_right _ _),Nat.cast_mul,
    log_mul (by positivity) (by positivity),add_sub_cancel_left]
  rfl

lemma gcd_log (hm : 0 < m) (hn : 0 < n) :
    log (Nat.gcd m n) + log (Nat.lcm m n) = log m + log n := by
  rw [← log_mul (Nat.cast_ne_zero.mpr (Nat.gcd_pos_of_pos_left n hm).ne')
    (Nat.cast_ne_zero.mpr (Nat.lcm_pos hm hn).ne'),← Nat.cast_mul,Nat.gcd_mul_lcm,
    Nat.cast_mul,log_mul (by positivity) (by positivity)]

lemma G_lcm (s : ℝ) (hm : 0 < m) (hn : 0 < n) :
    G s m n = exp (-s*(2*log (Nat.lcm m n)-log m-log n)) := by
  rw [G]
  congr 2
  linarith [gcd_log hm hn]

lemma divWeight_product (s : ℝ) (hm : 0 < m) (hn : 0 < n) (k : ℕ) :
    divWeight s m k * divWeight s n k = G s m n * divWeight (2*s) (Nat.lcm m n) k := by
  unfold divWeight
  by_cases h : Nat.lcm m n ∣ k
  · rw [if_pos h,if_pos (dvd_trans (Nat.dvd_lcm_left m n) h),
      if_pos (dvd_trans (Nat.dvd_lcm_right m n) h),G_lcm s hm hn,← exp_add,← exp_add]
    ring_nf
  · rw [if_neg h,mul_zero]
    by_cases h₁ : m ∣ k
    · rw [if_neg (show ¬n ∣ k from fun hh => h (Nat.lcm_dvd h₁ hh)),mul_zero]
    · rw [if_neg h₁,zero_mul]

def divGram (s : ℝ) (N m n : ℕ) :=
  ∑ k : Idx N, divWeight s m k.val * divWeight s n k.val

lemma divGram_nn (s : ℝ) (N m n : ℕ) : 0 ≤ divGram s N m n :=
  sum_nonneg fun _ _ => mul_nonneg (divWeight_nn _ _ _) (divWeight_nn _ _ _)

lemma divGram_lower {N : ℕ} (s : ℝ) (hm : 0 < m) (hn : 0 < n) (hk : Nat.lcm m n ≤ N) :
    G s m n ≤ divGram s N m n := by
  let j : Idx N := ⟨Nat.lcm m n,mem_segment.mpr ⟨Nat.lcm_pos hm hn,hk⟩⟩
  unfold divGram
  simp_rw [divWeight_product s hm hn]
  refine le_trans ?_ (single_le_sum (f := fun k : Idx N =>
    G s m n * divWeight (2*s) (Nat.lcm m n) k.val)
    (fun _ _ => mul_nonneg (G_pos _ _ _).le (divWeight_nn _ _ _)) (mem_univ j))
  simp [j,divWeight_diag]

end Dilation
