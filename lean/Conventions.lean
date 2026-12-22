import Dilation.Certified
import Dilation.DivisorExpansion
import Dilation.ExactGram
import Dilation.Infima
import Dilation.Sorted

noncomputable section

open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

namespace Dilation

set_option autoImplicit false
set_option maxHeartbeats 600000

/-!
# Natural GCD matrices and convergence of dilates

Fix $1/2<s<1$ in every limit. Set $T_s(n)=(\log n)^{1-s}/\log\log n$ for integers $n\ge16$ and $T_s(n)=1$ for $1\le n<16$. Use all integers from $1$ to $N$ and count eigenvalues with multiplicity at fixed levels $0<u<C_s$. Take real sequences and real $1$-periodic functions in $L^2([0,1])$ with $\widehat{f}(0)=0$ and $|\widehat{f}(j)|\le B|j|^{-s}$ for every nonzero integer $j$, for some finite $B$. For real $K$ the budget is $\sum_{n\ge1}a_n^2\exp(KT_s(n))<\infty$. For $K>C_s$ every pair meeting this budget gives natural-order convergence in $L^2$ and Lebesgue almost everywhere. For the fixed cosine series $f_s$, one sequence meets every budget $K<C_s$ simultaneously and gives unbounded sums in both senses. At $K=C_s$ convergence in both senses is universal under the budget for $s<s_0$. For $s\ge s_0$ one tailored function and one sequence give unboundedness in both senses under the equality budget. For $f_s$ itself we assert only $L^2$ unboundedness there, with a nonnegative sequence. All results are unconditional. We use the classical prime number theorem for the leading laws and strict thresholds, and its classical quantitative form for the two corrections and the equality case.

The two arithmetic inputs below use the counting function of Mathlib.
Indices in the ordered spectrum run from zero. Index zero in the sequence
has no effect. The same representative of the limit serves for both modes.
-/

open Asymptotics
namespace Paper

def ClassicalPNT : Prop :=
  Tendsto (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) * log x / x) atTop (𝓝 1)

def QuantitativePNT : Prop := ∃ c > 0, ∃ B > 0, ∀ᶠ x : ℝ in atTop,
  |(Nat.primeCounting ⌊x⌋₊ : ℝ) - ∫ t in (2:ℝ)..x, 1/log t| ≤
    B*x*exp (-c*√(log x))

theorem prime_input : ClassicalPNT ↔ PNT := by
  simp only [ClassicalPNT,PNT,standard_pi]

theorem quantitative_input : QuantitativePNT ↔ QuantPNT := by
  simp only [QuantitativePNT,QuantPNT,standard_pi,Li]

variable {s u K : ℝ} {f : ℝ → ℝ} {a : ℕ → ℝ} {N : ℕ}

theorem range_convention : RangeOK s ↔ 1/2 < s ∧ s < 1 :=
  ⟨fun h => ⟨h.lower,h.upper⟩,fun h => ⟨h.1,h.2⟩⟩

theorem scale_convention (s : ℝ) (N : ℕ) :
    T s N = if 16 ≤ N then (log N)^(1-s)/log (log N) else 1 := rfl

theorem entry (s : ℝ) (i j : Idx N) : matrix s N i j =
    (Nat.gcd i.val j.val : ℝ)^(2*s) / ((i.val : ℝ)*j.val)^s :=
  G_eq s (idx_pos i) (idx_pos j)

theorem ray_convention {r : ℝ} :
    F r = sSup {b | ∃ d : ℕ, ∃ v : Fin (d+1) → ℝ, (∀ i, 0 ≤ v i) ∧
      (∑ i, v i^2) = 1 ∧ b = 2*(∑ j : Fin d, v j.castSucc * v j.succ) -
        r * ∑ j, (j.val:ℝ)*v j^2} := by
  unfold F
  congr 1
  ext b
  exact ⟨fun ⟨k,x,h,h'⟩ => ⟨k,x,h.nn,h.one,h'⟩,fun ⟨k,x,h,g,h'⟩ => ⟨k,x,⟨h,g⟩,h'⟩⟩

theorem sharp_constant (hs : RangeOK s) : C s = sInf
    ((fun c => c + ∫ x in Set.Ioi (0:ℝ), x^(-s) * F (c*x^s)) '' Set.Ioi (0:ℝ)) :=
  C_inf hs

theorem class_convention : RealClass s f ↔
    Function.Periodic f 1 ∧ MemLp f 2 (volume.restrict (Set.Icc 0 1)) ∧
    FourierAt f 0 = 0 ∧ ∃ B : ℝ, 0 ≤ B ∧
      ∀ j : ℤ, j ≠ 0 → ‖FourierAt f j‖ ≤ B * |(j:ℝ)|^(-s) := Iff.rfl

theorem budget_convention : Budget s K a ↔ Summable
    (fun n : ℕ => a (n+1)^2 * exp (K * T s (n+1))) := by
  rw [Budget,←summable_nat_add_iff 1]
  simp only [charge,Nat.succ_ne_zero,if_false]

theorem natural_order (f : ℝ → ℝ) (a : ℕ → ℝ) (N : ℕ) (x : ℝ) :
    natural f a N x = ∑ n ∈ Icc 1 N, a n * f (↑n * x) := rfl

theorem theorem_one_a (hs : RangeOK s) (h : ClassicalPNT) :
    Tendsto (fun N => log (edge s N) / T s N) atTop (𝓝 (C s)) :=
  edge_limit hs (prime_input.mp h)

theorem theorem_one_b (hs : RangeOK s) (h : ClassicalPNT) (hu : 0 < u) (hl : u < C s) :
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
      ∀ᶠ N in atTop, (levelCount s u N : ℝ) =
        (N:ℝ)^(1-(u/C s)^(1/(1-s))+δ N) :=
  count_power hs (prime_input.mp h) hu hl

theorem theorem_two_a (hs : RangeOK s) (h : ClassicalPNT) (hk : C s < K)
    (hf : RealClass s f) (ha : Budget s K a) :
    ∃ z, L2Limit (natural f a) z ∧ PointLimit (natural f a) z :=
  theoremTwoA hs (prime_input.mp h) hk hf ha

theorem theorem_two_b (hs : RangeOK s) (h : ClassicalPNT) :
    ∃ f a, RealClass s f ∧ CosineLimit s f ∧
      (∀ K : ℝ, K < C s → Budget s K a) ∧
      LargeNorm f a ∧ LargePoint f a ∧
      ∀ g, RealClass s g → CosineLimit s g → LargeNorm g a ∧ LargePoint g a :=
  theoremTwoB hs (prime_input.mp h)

theorem theorem_two_infima (hs : RangeOK s) (h : ClassicalPNT) :
    sInf (L2Prices s) = C s ∧ sInf (PointPrices s) = C s :=
  critical_infima hs (prime_input.mp h)

theorem crossing_formula {b : ℝ} (hb : b ∈ Set.Ioo (0:ℝ) 1) :
    Phi b = 1+(1+b)*deriv hLog b - log (b*(1+b)*H b) ∧
    1/b^2 ≤ deriv (deriv hLog) b := by
  rw [(hLog_deriv hb).deriv,(hLog_deriv₂ hb).deriv]
  exact ⟨rfl,curvature hb⟩

theorem theorem_three_a :
    (∃! b : ℝ, b ∈ Set.Ioo (0:ℝ) 1 ∧ Phi b = 0) ∧
    s₀ = 1/(1+a₀) ∧ Phi a₀ = 0 ∧ a₀ ∈ Set.Ioo (0:ℝ) 1 ∧ 5/8 < s₀ ∧ s₀ < 12/19 :=
  ⟨unique_crossing,rfl,Phi_zero,a₀_mem,crossing_bracket⟩

theorem correction (hs : RangeOK s) :
    exp (ell s) = (alpha s * J s 1)^s ∧
    firstTerm s = -q s * J s (exp (ell s)) * Phi (alpha s) ∧
    secondTerm s = A₂ s (ell s) -
      deriv (A₁ s) (ell s)^2 / (2 * alpha s * q s * J s (exp (ell s))) := by
  rw [(J_eq hs _).2,(A₁_deriv s _).deriv]
  refine ⟨cstar_formula hs,firstTerm_eq hs,?_⟩
  simp only [secondTerm,bend,mul_assoc]

theorem correction_signs (hs : RangeOK s) :
    (s < s₀ → firstTerm s < 0) ∧ (s₀ < s → 0 < firstTerm s) ∧
    firstTerm s₀ = 0 ∧ 0 < secondTerm s₀ :=
  ⟨firstTerm_neg hs,firstTerm_pos hs,firstTerm_zero,secondTerm_pos⟩

theorem theorem_three_b (hs : RangeOK s) (h : QuantitativePNT) :
    (fun N => log (edge s N) / T s N -
      (C s + firstTerm s / loglog N + secondTerm s / loglog N ^ 2))
    =O[atTop] (fun N => 1 / loglog N ^ 3) :=
  edge_expansion hs (quantitative_input.mp h)

theorem theorem_three_c_below (hs : RangeOK s) (h : QuantitativePNT) (hn : s < s₀)
    (hf : RealClass s f) (ha : Budget s (C s) a) : Both f a :=
  critical_positive hs (quantitative_input.mp h) hn hf ha

theorem theorem_three_c_above (hs : RangeOK s) (h : QuantitativePNT) (hn : s₀ ≤ s) :
    (∃ f a, RealClass s f ∧ Budget s (C s) a ∧ LargeNorm f a ∧ LargePoint f a) ∧
    (∃ b, Budget s (C s) b ∧ (∀ n, 0 ≤ b n) ∧
      ∀ g, RealClass s g → CosineLimit s g → LargeNorm g b) :=
  critical_negative hs (quantitative_input.mp h) hn

theorem corollary_one (hs : RangeOK s) (h : ClassicalPNT) :
    Tendsto (fun N => log ‖D s N‖ / T s N) atTop (𝓝 (C s / 2)) :=
  divisor_limit hs (prime_input.mp h)

theorem corollary_one_precise (hs : RangeOK s) (h : QuantitativePNT) :
    (fun N => log ‖D s N‖ / T s N -
      (C s + firstTerm s / loglog N + secondTerm s / loglog N ^ 2)/2)
    =O[atTop] (fun N => 1 / loglog N ^ 3) :=
  divisor_expansion hs (quantitative_input.mp h)

theorem coefficient_integrals (hs : RangeOK s) (l : ℝ) :
    A₁ s l = (∫ v, pLin s v * density s l v) ∧
    A₂ s l = (∫ v, pQuad s v * density s l v) := by
  have h₁ : pLin s = fun v => -q s + (-q s)*v + 0*v^2 := by
    ext v;unfold pLin;ring
  have h₂ : pQuad s = fun v =>
      q s^2 + q s*(2*q s+1)*v + q s*(q s+1)/2*v^2 := by
    ext v;unfold pQuad;ring
  rw [h₁,h₂,(density_polynomial hs _ _ _ _).2,(density_polynomial hs _ _ _ _).2]
  constructor
  · unfold A₁ pLin;ring
  · unfold A₂ pQuad;ring

theorem quantitative_implies_classical (h : QuantitativePNT) : ClassicalPNT := by
  apply prime_input.mpr
  refine Metric.tendsto_nhds.mpr ?_
  intro ε he
  have hp : 0 < ε/4 := by positivity
  filter_upwards [(quantitative_input.mp h).precision 0 (ε/4) hp,Li_relative hp,Li_bounds,
    eventually_gt_atTop 1] with x hx hy hz ht
  have hlog := log_pos ht
  have hxp := zero_lt_one.trans ht
  have hx' := div_pos hxp hlog
  rw [pow_zero,mul_one] at hx
  rw [Real.dist_eq,←mul_lt_mul_iff_left₀ hx']
  rw [←abs_of_pos hx',←abs_mul,show (primePi x * log x / x - 1) * (x/log x) =
    primePi x - x/log x by field_simp,abs_of_pos hx']
  nlinarith [hz.2,abs_sub_le (primePi x) (Li x) (x/log x),mul_pos he hx']

end Paper

end Dilation
