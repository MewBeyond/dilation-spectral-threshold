import Dilation.Compression

/-!
Triangularity of the product Gram factor makes the natural kernel positive definite.
-/

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem gram_triangular {a : ι → ℕ} (ha : Function.Injective a)
    (T : ι → κ → ℝ) (e : ι → κ)
    (diag : ∀ i, T i (e i) ≠ 0) (tri : ∀ i j, T i (e j) ≠ 0 → a j ≤ a i)
    (x : ι → ℝ) (hx : x ≠ 0) : 0 < form (gram T) x := by
  classical
  have h : (univ.filter fun i => x i ≠ 0).Nonempty := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  obtain ⟨i,hi,hmax⟩ := exists_max_image _ a h
  have z : ∑ j, x j * T j (e i) = x i * T i (e i) := by
    rw [sum_eq_single i]
    · intro j _ hne
      by_cases h0 : x j = 0
      · rw [h0,zero_mul]
      have hh : T j (e i) = 0 := by
        by_contra hh
        exact hne (ha (le_antisymm (hmax j (mem_filter.mpr ⟨mem_univ _, h0⟩)) (tri j i hh)))
      rw [hh,mul_zero]
    · simp
  rw [gram_sum]
  refine sum_pos' (fun k _ => sq_nonneg _) ⟨e i,mem_univ _,?_⟩
  rw [z]
  exact sq_pos_of_ne_zero (mul_ne_zero (mem_filter.mp hi).2 (diag i))

theorem Primes.positive {P : Finset ℕ} {s : ℝ} (h : Primes P) (hs : 0 < s)
    (a : ι → ℕ) (ha : Function.Injective a) (hp : ∀ i, 0 < a i)
    (hc : ∀ i, (a i).primeFactors ⊆ P)
    (x : ι → ℝ) (hx : x ≠ 0) : 0 < form (fun i j => G s (a i) (a j)) x := by
  let d := univ.sup a
  have hd (i : ι) : a i ≤ d := le_sup (f:=a) (mem_univ _)
  let e := fun i => digits P d (a i)
  have hv (i : ι) : value (e i) = a i := value_digits (hp i) (hd i) (hc i)
  let z := fun p : P => decay s p.val
  let T := fun (p : P) (i j : Fin (d+1)) => stair (z p) i.val j.val
  have hn : ∀ p, 0 ≤ z p := fun _ => (decay_pos _ _).le
  have h1 : ∀ p, z p < 1 := fun p => decay_lt_one hs (by exact_mod_cast (h _ p.property).one_lt)
  let U := fun i => tensor T (e i)
  have heq : (fun i j => G s (a i) (a j)) = gram U := by
    have g : (fun p : P => chain d (decay s p.val)) = (fun p => gram (T p)) :=
      funext fun p => chain_gram d (hn p) (h1 p)
    funext i j
    rw [← hv i,← hv j,h.kernel,g,tensor_gram]
    rfl
  rw [heq]
  refine gram_triangular ha U e ?_ ?_ x hx
  · intro i
    exact prod_ne_zero_iff.mpr fun p _ => stair_ne (hn p) (h1 p) _
  · intro i j hnz
    rw [← hv i,← hv j]
    exact Nat.le_of_dvd (h.value_pos _) (value_order fun p =>
      stair_support _ _ (prod_ne_zero_iff.mp hnz p (mem_univ p)))

end Dilation
