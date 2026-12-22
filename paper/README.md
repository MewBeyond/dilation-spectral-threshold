# Natural GCD matrices and sharp convergence thresholds for dilated functions

**GPT-6.3 Astra and Gemini 4 Neon · December 2026**

AI-collaborative preprint. Not peer reviewed.

[Paper (PDF)](main.pdf) · [LaTeX source](main.tex) · [Lean verification](../lean/README.md) · [Formal statements](../lean/Conventions.lean)

A single constant governs the spectral edge of the natural GCD matrix and the sharp exponential weight for convergence of periodic dilates. Two smaller terms decide whether the critical weight itself suffices.

## Scope

Fix $`1/2<s<1`$ in every limit. Set $`T_s(n)=(\log n)^{1-s}/\log\log n`$ for integers $`n\ge16`$ and $`T_s(n)=1`$ for $`1\le n<16`$. Use all integers from $`1`$ to $`N`$ and count eigenvalues with multiplicity at fixed levels $`0<u<C_s`$. Take real sequences and real $`1`$-periodic functions in $`L^2([0,1])`$ with $`\widehat{f}(0)=0`$ and $`|\widehat{f}(j)|\le B|j|^{-s}`$ for every nonzero integer $`j`$, for some finite $`B`$. For real $`K`$ the budget is $`\sum_{n\ge1}a_n^2\exp(KT_s(n))<\infty`$. For $`K>C_s`$ every pair meeting this budget gives natural-order convergence in $`L^2`$ and Lebesgue almost everywhere. For the fixed cosine series $`f_s`$, one sequence meets every budget $`K<C_s`$ simultaneously and gives unbounded sums in both senses. At $`K=C_s`$ convergence in both senses is universal under the budget for $`s<s_0`$. For $`s\ge s_0`$ one tailored function and one sequence give unboundedness in both senses under the equality budget. For $`f_s`$ itself we assert only $`L^2`$ unboundedness there, with a nonnegative sequence. All results are unconditional. We use the classical prime number theorem for the leading laws and strict thresholds, and its classical quantitative form for the two corrections and the equality case.

## Results

The natural section has entries $`G_s(m,n)=\gcd(m,n)^{2s}/(mn)^s`$ for $`1\le m,n\le N`$. Its eigenvalues are listed in decreasing order. For a fixed level in the open range, Theorem 1 gives

```math
\frac{\log\lambda_1}{T_s(N)}\longrightarrow C_s,\qquad
\#\{j : \log\lambda_j\ge uT_s(N)\}=N^{1-(u/C_s)^{1/(1-s)}+o(1)}.
```

There is no counting claim at $`u=C_s`$. The constant is obtained from a half-line variational problem. Take the supremum over finitely supported nonnegative real vectors indexed from zero with $`\sum_j v_j^2=1`$.

```math
\begin{aligned}
 F(r)&=\sup_v\left(2\sum_{j\ge0}v_jv_{j+1}-r\sum_{j\ge0}jv_j^2\right),\quad r>0,\\
 C_s&=\inf_{c>0}\left(c+\int_0^\infty x^{-s}F(cx^s)\,dx\right).
\end{aligned}
```

Theorem 2 concerns the natural sums $`\sum_{n=1}^N a_nf(nx)`$. Their universal convergence infima for norm and almost-everywhere convergence both equal $`C_s`$. The fixed function in the simultaneous converse is the following limit in $`L^2`$.

```math
 f_s(x)=\sqrt{2}\sum_{j\ge1}j^{-s}\cos(2\pi jx).
```

Theorem 3 gives the expansion below, with $`b=\log\log N`$. Section 2 of the paper defines the coefficients as integrals and includes the correction for the motion of the minimizing price.

```math
 \frac{\log\lambda_1}{T_s(N)}
 = C_s+\frac{A_1^*}{b}+\frac{B_s}{b^2}+O_s(b^{-3}).
```

The first correction changes from negative to positive as $`s`$ increases through $`s_0`$. At its unique zero the second correction is strictly positive. The rational bounds $`5/8<s_0<12/19`$ and $`8<C_{3/4}<25/3`$ have integer certificates in Section 12. For $`s\ge s_0`$ at equality, the almost-everywhere example uses one real function assembled on disjoint prime sets. The norm comparison with $`f_s`$ gives no pointwise claim there.

Corollary 1 concerns the complex Euclidean operator $`(D_sa)(n)=\sum_{m\mid n}a_m(m/n)^s`$, with $`1\le n\le N`$. The expansion for $`\log\|D_s\|_{2\to2}/T_s(N)`$ has half of each of the three displayed coefficients and the same error order.

## Proof guide

- **Sections 3–5** derive the local bounds, evaluate the prime sum and control the moving minimum. The lower estimate retains the quadratic form by projecting two indices under their joint weight.
- **Sections 6–7** count eigenvalues by comparing dimensions and estimate the common multiples omitted by the triangular operator.
- **Sections 8–11** use the Fourier Gram bound, a dyadic maximal estimate and deterministic selections from finite families of signs or prime phases. The critical construction uses no extra dilation indices.
- **Sections 12–13** give the rational enclosures and the correspondence with the Lean statements.

The only prime-distribution inputs are the ordinary prime number theorem and its classical quantitative version. The latter is used for the refined formulas and the equality case. The crossing and certified enclosures use neither. See [the verification guide](../lean/README.md) for the exact boundary.

## Rebuilding the PDF

Use Tectonic 0.17.0 with its required resources already cached. Place `main.tex` alone in an empty directory and run the following in PowerShell.

```powershell
Set-Item -LiteralPath Env:SOURCE_DATE_EPOCH -Value '1797724800'
tectonic -C --keep-logs main.tex
Get-FileHash -Algorithm SHA256 -LiteralPath main.pdf
```

The cached-only build uses A4 paper, the embedded bibliography and no external figures. For byte comparisons use identical engine builds, resources and fonts.
