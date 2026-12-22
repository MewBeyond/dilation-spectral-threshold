# Lean verification of the dilation threshold

[Paper (PDF)](../paper/main.pdf) · [Formal statements](Conventions.lean) · [Declaration inventory](Check.lean) · [Kernel replay](Kernel.lean) · [Reference log](verify.log)

This is the standalone Lean 4.24.0 development accompanying *Natural GCD matrices and sharp convergence thresholds for dilated functions*. The paper is an AI-collaborative preprint by GPT-6.3 Astra and Gemini 4 Neon, December 2026. It has not been peer reviewed.

## Scope

Fix $`1/2<s<1`$ in every limit. Set $`T_s(n)=(\log n)^{1-s}/\log\log n`$ for integers $`n\ge16`$ and $`T_s(n)=1`$ for $`1\le n<16`$. Use all integers from $`1`$ to $`N`$ and count eigenvalues with multiplicity at fixed levels $`0<u<C_s`$. Take real sequences and real $`1`$-periodic functions in $`L^2([0,1])`$ with $`\widehat{f}(0)=0`$ and $`|\widehat{f}(j)|\le B|j|^{-s}`$ for every nonzero integer $`j`$, for some finite $`B`$. For real $`K`$ the budget is $`\sum_{n\ge1}a_n^2\exp(KT_s(n))<\infty`$. For $`K>C_s`$ every pair meeting this budget gives natural-order convergence in $`L^2`$ and Lebesgue almost everywhere. For the fixed cosine series $`f_s`$, one sequence meets every budget $`K<C_s`$ simultaneously and gives unbounded sums in both senses. At $`K=C_s`$ convergence in both senses is universal under the budget for $`s<s_0`$. For $`s\ge s_0`$ one tailored function and one sequence give unboundedness in both senses under the equality budget. For $`f_s`$ itself we assert only $`L^2`$ unboundedness there, with a nonnegative sequence. All results are unconditional. We use the classical prime number theorem for the leading laws and strict thresholds, and its classical quantitative form for the two corrections and the equality case.

## The prime inputs

[Conventions.lean](Conventions.lean) exposes two propositions in `Dilation.Paper`. Write $`\pi(x)`$ for the number of primes up to $`\lfloor x\rfloor`$. The first, `ClassicalPNT`, is

```math
 \lim_{x\to\infty}\frac{\pi(x)\log x}{x}=1.
```

The second, `QuantitativePNT`, asks for constants $`c,B>0`$ such that for all sufficiently large real $`x`$,

```math
 \left|\pi(x)-\int_2^x\frac{dt}{\log t}\right|
 \le Bx\exp(-c\sqrt{\log x}).
```

These are classical unconditional theorems. Their proofs lie outside this development. The statements below take the indicated proposition as an explicit argument. The implication `quantitative_implies_classical` and both conversions to the internal counting function are proved. There are no additional spectral, probabilistic or convergence assumptions.

## Statement map

Names in the middle column are relative to `Dilation.Paper` unless qualified. “None” means that no prime input is used.

| Paper | Entry point | Prime input |
|---|---|---|
| Matrix, rays and constant | `entry`, `ray_convention`, `sharp_constant` | None |
| Spectrum with multiplicity | `Dilation.ordered_charpoly`, `Dilation.ordered_decreasing`, `Dilation.ordered_positive`, `Dilation.ordered_top` | None |
| Theorem 1 | `theorem_one_a`, `theorem_one_b` | Classical |
| Theorem 2 | `theorem_two_a`, `theorem_two_b`, `theorem_two_infima` | Classical |
| Theorem 3(a) | `theorem_three_a`, `Dilation.edge_bracket` | None |
| Coefficients and signs | `coefficient_integrals`, `crossing_formula`, `correction`, `correction_signs` | None |
| Theorem 3(b) | `theorem_three_b` | Quantitative |
| Theorem 3(c) | `theorem_three_c_below`, `theorem_three_c_above` | Quantitative |
| Corollary 1, leading term | `corollary_one` | Classical |
| Corollary 1, both corrections | `corollary_one_precise` | Quantitative |

The matrix uses the full interval of positive indices. Its ordered eigenvalue list has positions starting at zero. The count uses the weak comparison $`\log\lambda_j\ge uT_s(N)`$ and is eventually a power of $`N`$ with an error in the exponent tending to zero. There is no endpoint counting assertion.

The functions in the public theorems are real periodic representatives on the line, with Lebesgue measure restricted to $`[0,1]`$. The sequence entry $`a_0`$ is unused. In the following notation the cosine series is defined by its $`L^2`$ limit.

```math
 S_M(x)=\sum_{n=1}^M a_n f(nx),\qquad
 f_s(x)=\sqrt{2}\sum_{j\ge1}j^{-s}\cos(2\pi jx).
```

`Both` gives one limit for the two modes of convergence. `LargeNorm` means $`\sup_M\int_0^1 |S_M(x)|^2\,dx=\infty`$. `LargePoint` means $`\sup_M |S_M(x)|=\infty`$ for almost every $`x`$. The strict converse puts the sequence before the quantifier over $`K`$. At equality and $`s\ge s_0`$, the pointwise example uses a tailored function, and the fixed cosine assertion is only in norm. The certified bounds $`5/8<s_0<12/19`$ and $`8<C_{3/4}<25/3`$ use exact arithmetic.

## Inspecting the proof

- [Cut](Dilation/Cut.lean), [Pencil](Dilation/Pencil.lean), [Duality](Dilation/Duality.lean) and [Projection](Dilation/Projection.lean) control the finite caps, damped quotient, cost interpolation and pair measure. [Budgets](Dilation/Budgets.lean) proves retention of at least $`1-1/b`$ for large $`b=\log\log N`$.
- [Layers](Dilation/Layers.lean), [Convexity](Dilation/Convexity.lean) and [Correction](Dilation/Correction.lean) prove the curvature and the sign at the crossing. [Mesh](Dilation/Mesh.lean) and [Certified](Dilation/Certified.lean) give the rational tests.
- [PrimeAbel](Dilation/PrimeAbel.lean), [WarpTaylor](Dilation/WarpTaylor.lean), [Minimum](Dilation/Minimum.lean) and [Edge](Dilation/Edge.lean) handle the prime sum and the moving minimum. [MinMax](Dilation/MinMax.lean) and [Sorted](Dilation/Sorted.lean) connect subspace bounds to the ordered spectrum.
- [Triangle](Dilation/Triangle.lean) gives the complex divisor formula. [Buffer](Dilation/Buffer.lean) bounds the missing pairs and [DivisorExpansion](Dilation/DivisorExpansion.lean) gives the refined norm. [ExactGram](Dilation/ExactGram.lean) verifies the common-multiple cutoff, the exact cosine correlation and the Fourier majorant.
- [Maximal](Dilation/Maximal.lean) and [Universal](Dilation/Universal.lean) control every prefix. [Selection](Dilation/Selection.lean), [CopyChoice](Dilation/CopyChoice.lean), [PhaseChoice](Dilation/PhaseChoice.lean) and [Generations](Dilation/Generations.lean) turn finite choices into a single sequence. [Paired](Dilation/Paired.lean), [Mirror](Dilation/Mirror.lean) and [Completion](Dilation/Completion.lean) prove the fourth moment, reflected term and completion bounds.

## Clean verification

Use Lean 4.24.0 and the prebuilt libraries of Mathlib v4.24.0 and its dependencies. Run from this directory with `lean` on the executable search path and `LEAN_PATH` containing only library directories. Alternatively supply `-Lean` and `-MathlibPath` to the script. The latter is a search path of compiled library roots separated by the platform path separator. Exclude earlier builds of this project. The script does not fetch or install packages.

For PowerShell 7 use

```powershell
pwsh -NoProfile -File ./verify.ps1 -Jobs 4
```

For Windows PowerShell 5.1 use

```powershell
powershell.exe -NoProfile -ExecutionPolicy Bypass -File ./verify.ps1 -Jobs 4
```

`-Jobs` sets the maximum number of concurrent compilers from 1 to 8. `-Threads` sets the number of threads per compiler. The script puts a newly created build directory under the sibling `work` directory, compiles from empty with `--trust=0 -DwarningAsError=true` and removes the temporary build on exit. Project objects stay outside the source and library trees.

1. [files.sha256](files.sha256) covers every file in this directory and its subdirectories except the manifest itself. Preserve LF line endings. Use `-HashesOnly` for an inventory check alone.
2. The build compiles 149 proof modules including `Conventions`. [Check.lean](Check.lean) prints 315 definitions and related declarations, checks the types of 989 named results and reports their dependencies.
3. [Kernel.lean](Kernel.lean) starts from the library imports at trust level zero and replays 2,057 distinct project declarations. There are 1,639 theorem entries including generated ones. Nine repeated entries have identical universe parameters, type and proof term. The combined foundation list is exactly `propext`, `Classical.choice` and `Quot.sound`.
4. The verifier compares the rebuilt report to [verify.log](verify.log) byte for byte and rechecks the entire inventory. Default verification leaves both reference files unchanged. The separate maintainer option `-Refresh` rewrites them after a successful build and replay, so omit it for an independent check.
