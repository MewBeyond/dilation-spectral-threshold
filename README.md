# Natural GCD Matrices and Sharp Convergence Thresholds for Dilated Functions

[![Lean 4.24.0](https://img.shields.io/badge/Lean-4.24.0-blue.svg)](lean/README.md)
[![Paper PDF](https://img.shields.io/badge/Paper-16%20pages%20A4-brightgreen.svg)](paper/main.pdf)
[![Unconditional](https://img.shields.io/badge/Status-Unconditional-blueviolet.svg)](lean/Conventions.lean)
[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)](LICENSE)

[Paper (PDF)](paper/main.pdf) · [Paper Overview](paper/README.md) · [LaTeX Source](paper/main.tex) · [Lean 4 Verification](lean/README.md) · [Public Lean Statements](lean/Conventions.lean) · [Verification Log](lean/verify.log) · [Third-Party Notices](THIRD_PARTY_NOTICES.md)

---

## 简介 / Overview

本仓库**完全无条件**（仅依赖经典素数定理及其经典定量形式）确定了自然序 GCD 矩阵 $`G_s(N)_{mn} = \gcd(m,n)^{2s}/(mn)^s`$ 的最大特征值精确指数常数 $`C_s`$ 与高特征值计数律，证明了周期函数自然序伸缩级数 $`\sum a_n f(nx)`$ 的 $`L^2`$ 与几乎处处收敛精确临界乘子同为 $`C_s`$，揭示了临界权 $`K = C_s`$ 处由二阶渐近修正驱动的唯一相变点 $`s_0 \in (5/8, 12/19)`$（完整刻画 $`s < s_0`$ 收敛与 $`s \ge s_0`$ 发散二分），并将 Hilberdink 三角除子算子 $`D_s`$ 的对数算子范数推进至匹配的三项展开（含精确有理界 $`8 < C_{3/4} < 25/3`$）。

This repository establishes **unconditional** sharp spectral asymptotics for the natural $`N \times N`$ GCD matrix $`G_s(N)_{mn} = \gcd(m,n)^{2s}/(mn)^s`$ ($`1/2 < s < 1`$) and resolves the exact exponential weight threshold for $`L^2`$ and Lebesgue almost-everywhere convergence of natural-order dilated periodic series $`\sum_{n \ge 1} a_n f(nx)`$, including the critical-weight phase transition at $`K = C_s`$ and a matched two-correction expansion for Hilberdink's triangular divisor operator $`D_s`$. It contains both a 16-page zero-warning preprint and a standalone Lean 4.24.0 formalization verified at trust level zero (`--trust=0 -DwarningAsError=true`) with full kernel replay.

---

## 统一范围与经典输入 / Scope and Classical Inputs

> Fix $`1/2<s<1`$ in every limit. Set $`T_s(n)=(\log n)^{1-s}/\log\log n`$ for integers $`n\ge16`$ and $`T_s(n)=1`$ for $`1\le n<16`$. Use all integers from $`1`$ to $`N`$ and count eigenvalues with multiplicity at fixed levels $`0<u<C_s`$. Take real sequences and real $`1`$-periodic functions in $`L^2([0,1])`$ with $`\widehat{f}(0)=0`$ and $`|\widehat{f}(j)|\le B|j|^{-s}`$ for every nonzero integer $`j`$, for some finite $`B`$. For real $`K`$ the budget is $`\sum_{n\ge1}a_n^2\exp(KT_s(n))<\infty`$. For $`K>C_s`$ every pair meeting this budget gives natural-order convergence in $`L^2`$ and Lebesgue almost everywhere. For the fixed cosine series $`f_s`$, one sequence meets every budget $`K<C_s`$ simultaneously and gives unbounded sums in both senses. At $`K=C_s`$ convergence in both senses is universal under the budget for $`s<s_0`$. For $`s\ge s_0`$ one tailored function and one sequence give unboundedness in both senses under the equality budget. For $`f_s`$ itself we assert only $`L^2`$ unboundedness there, with a nonnegative sequence. All results are unconditional. We use the classical prime number theorem for the leading laws and strict thresholds, and its classical quantitative form for the two corrections and the equality case.

* **Zero conjectural hypotheses**: Every theorem is **unconditional**.
* **Explicit classical prime inputs in Lean**: Only `ClassicalPNT` ($`\pi(x)\log x / x \to 1`$) for Theorems 1–2 and the leading part of Corollary 1, and `QuantitativePNT` ($`\pi(x) = \mathrm{Li}(x) + O(x\exp(-c\sqrt{\log x}))`$) for Theorem 3(b)–(c) and the refined Corollary 1 (`quantitative_implies_classical` is proved inside Lean; Theorem 3(a), the curvature/sign proofs, and the certified rational brackets use neither prime input).

---

## 主要结果 / Main Results

For finitely supported nonnegative real unit vectors $`v = (v_j)_{j \ge 0}`$ ($`\sum_{j \ge 0} v_j^2 = 1`$), define the half-line Jacobi variational constant

```math
F(r) = \sup_v \left(2\sum_{j \ge 0} v_j v_{j+1} - r\sum_{j \ge 0} j v_j^2\right) \quad (r > 0), \qquad
J(c) = \int_0^\infty x^{-s} F(c x^s)\,dx, \qquad
C_s = \inf_{c > 0}\big(c + J(c)\big).
```

* **Theorem 1 (Spectral edge and high-eigenvalue multiplicity)** — Let $`\lambda_1 \ge \cdots \ge \lambda_N > 0`$ be the eigenvalues of $`G_s(N)`$. As $`N \to \infty`$:

```math
\log \lambda_1 = (C_s + o(1))\, T_s(N), \qquad
\#\big\{j : \log \lambda_j \ge u\, T_s(N)\big\} = N^{\,1 - (u/C_s)^{1/(1-s)} + o(1)} \quad (0 < u < C_s).
```

* **Theorem 2 (Exact critical infimum for natural dilates)** — Let $`f_s(x) = \sqrt{2}\sum_{j \ge 1} j^{-s}\cos(2\pi j x)`$ in $`L^2([0,1])`$.
  * For every $`K > C_s`$, every admissible mean-zero $`f \in \mathcal{F}_s`$, and every real sequence meeting the budget at $`K`$, the natural-order sums $`S_M(f, a)(x) = \sum_{n=1}^M a_n f(nx)`$ converge both in $`L^2([0,1])`$ and Lebesgue almost everywhere to the same limit.
  * Conversely, there exists **one** real sequence $`(a_n)`$ meeting the budget simultaneously for **all** $`K < C_s`$ such that $`S_M(f_s, a)`$ is unbounded both in $`L^2`$ and Lebesgue almost everywhere. Hence the $`L^2`$ and a.e. universal convergence infima both equal $`C_s`$.

* **Theorem 3 (Two-term expansion and critical-weight $`K = C_s`$ transition)** — Set $`b = \log\log N`$, $`q = 1/s`$, $`a = q - 1 \in (0,1)`$, $`H(\alpha) = \int_0^\infty r^{\alpha-1} F(r)\,dr`$, $`h(\alpha) = \log H(\alpha)`$, and $`\Phi(\alpha) = 1 + (1+\alpha)h'(\alpha) - \log(\alpha(1+\alpha)H(\alpha))`$.
  * $`\Phi`$ has a unique zero $`a_0 \in (0,1)`$; setting $`s_0 = 1/(1+a_0)`$, exact kernel-verified arithmetic gives the certified rational enclosures:

```math
\frac{5}{8} < s_0 < \frac{12}{19}, \qquad 8 < C_{3/4} < \frac{25}{3}.
```

  * The spectral edge admits the matched two-correction expansion

```math
\frac{\log \lambda_1}{T_s(N)} = C_s + \frac{A_1^*}{b} + \frac{B_s}{b^2} + O_s(b^{-3}),
```

    where $`A_1^* = -q J_* \Phi(a)`$ changes sign from negative ($`s < s_0`$) to positive ($`s > s_0`$) at $`s_0`$, and $`B_{s_0} > 0`$ strictly.
  * At the critical budget $`K = C_s`$: universal $`L^2`$ and Lebesgue a.e. convergence holds for $`1/2 < s < s_0`$, whereas for $`s_0 \le s < 1`$ (including $`s = s_0`$) a tailored admissible real function $`f \in \mathcal{F}_s`$ and real sequence achieve simultaneous $`L^2`$ and a.e. unboundedness (and a nonnegative sequence achieves $`L^2`$ unboundedness for $`f_s`$ itself).

* **Corollary 1 (Hilberdink's triangular divisor operator)** — For $`(D_s a)(n) = \sum_{m \mid n} a_m (m/n)^s`$ on $`\mathbb{C}^N`$ ($`1 \le n \le N`$):

```math
\frac{\log \|D_s\|_{2 \to 2}}{T_s(N)} = \frac{1}{2}\left(C_s + \frac{A_1^*}{b} + \frac{B_s}{b^2}\right) + O_s(b^{-3}).
```

---

## Lean 4 形式化与核验 / Lean 4 Formalization & Verification

| Metric | Value |
| --- | --- |
| Lean / Mathlib | `Lean 4.24.0` + `Mathlib v4.24.0` (`--trust=0 -DwarningAsError=true`) |
| Lean source files | `151` `.lean` files (`15,948` lines; `149` proof modules incl. `Conventions.lean`, plus `Check.lean` & `Kernel.lean`) |
| Verified named proofs | `989` (`Check.lean`: 989 dependency lists verified, 315 definitions printed) |
| Kernel replay | `149` modules, `2,057` distinct declarations, `1,639` theorem entries (`Exact repeats = 9`) |
| Global axioms | `[propext, Classical.choice, Quot.sound]` only (`sorry`/`admit`/custom `axiom` = `0`) |
| Integrity manifest | `156` files in [`lean/files.sha256`](lean/files.sha256), byte-identical [`lean/verify.log`](lean/verify.log) (`318,336` bytes) |

Key public declarations in [`lean/Conventions.lean`](lean/Conventions.lean) (`namespace Dilation.Paper`):

* `theorem_one_a`, `theorem_one_b` (Theorem 1 — classical PNT)
* `theorem_two_a`, `theorem_two_b`, `theorem_two_infima` (Theorem 2 — classical PNT)
* `theorem_three_a`, `Dilation.edge_bracket`, `crossing_formula`, `correction`, `correction_signs` (Theorem 3(a), curvature, signs, certified rational enclosures $`5/8 < s_0 < 12/19`$ and $`8 < C_{3/4} < 25/3`$ — **no prime input**)
* `theorem_three_b`, `theorem_three_c_below`, `theorem_three_c_above` (Theorem 3(b)–(c) — quantitative PNT)
* `corollary_one`, `corollary_one_precise` (Corollary 1 leading & matched two-correction expansions)

### 复现步骤 / Reproduce

**PDF (Tectonic `0.17.0`, offline deterministic rebuild):**

```powershell
# Copy paper/main.tex into an empty directory and run:
Set-Item -LiteralPath Env:SOURCE_DATE_EPOCH -Value '1797724800'
tectonic -C --keep-logs main.tex
```

**Lean 4.24.0 (clean-directory build + `Check.lean` + `Kernel.lean` replay):**

```powershell
# From lean/, with LEAN_PATH (or -MathlibPath) pointing to compiled Mathlib v4.24.0:
powershell.exe -NoProfile -ExecutionPolicy Bypass -File ./verify.ps1 -Jobs 4 -Threads 2
```

---

## 目录结构 / Repository Layout

```text
.
├── README.md                 # Overview (this file)
├── LICENSE                   # MIT License
├── THIRD_PARTY_NOTICES.md    # Third-party attributions
├── paper/
│   ├── README.md             # Paper summary & build instructions
│   ├── main.tex              # LaTeX source
│   └── main.pdf              # 16-page A4 zero-warning PDF
└── lean/
    ├── README.md             # Lean architecture & verification guide
    ├── Conventions.lean      # Public theorem statements (namespace Dilation.Paper)
    ├── Check.lean            # Axiom & signature audit for all 989 named proofs
    ├── Kernel.lean           # Trust-level-0 kernel declaration replayer
    ├── verify.ps1            # Reproducible PowerShell verification script
    ├── verify.log            # Exact reference verification log
    ├── files.sha256          # SHA-256 manifest for all 156 Lean tree files
    └── Dilation/             # 148 modular proof files
```

---

## 协作说明 / Credits

> 由 **Gemini 4 Neon** 与 **GPT-6.3 Astra** 一起完成：包括本仓库的 16 页零警告论文与 151 个 Lean 4 文件（15,948 行，149 个证明模块，989 条核验证明，2,057 条独立内核重放声明）。
>
> *Completed jointly by **Gemini 4 Neon** and **GPT-6.3 Astra**: this repository contains a 16-page zero-warning preprint and 151 standalone Lean 4.24.0 files (15,948 lines, 149 proof modules, 989 verified proofs, 2,057 distinct kernel-replayed declarations).*
