import AnalyticNumberTheory.AdditiveNumberTheory.PrimeSquarefreeCount
import AnalyticNumberTheory.AdditiveNumberTheory.PrimeSquarefreeTruncation
import AnalyticNumberTheory.AdditiveNumberTheory.PrimeSquarefreeDensity
import AnalyticNumberTheory.AdditiveNumberTheory.PrimeSquarefreeDensityTail
import AnalyticNumberTheory.AdditiveNumberTheory.SmallSquarePrimeClasses
import AnalyticNumberTheory.AdditiveNumberTheory.PrimeSquarefreeAsymptotic
import VersoManual

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "素数与无平方因子数的加法表示" =>
%%%
tag := "prime-plus-squarefree"
file := "prime-plus-squarefree"
%%%

{index}[素数与无平方因子数]设 $`R(m)` 为 $`m=p+s` 的表示数，其中 $`p<m` 是素数，正整数 $`s` 没有平方素因子。对每个趋于无穷的正整数序列，有

$$`R(m)\sim\frac{m}{\log m}\prod_{\ell\nmid m}\left(1-\frac{1}{\ell(\ell-1)}\right),`

乘积取遍不整除 $`m` 的素数 $`\ell`。例如 $`\ell=2` 的因子在 $`m` 为奇数时是 $`1/2`，在 $`m` 为偶数时是一。平方因子 $`d^2\mid m-p` 将表示问题化为{ref "primes-in-progressions"}[算术级数中的素数计数]。

# 表示数与平方因子换序
%%%
tag := "mobius-inversion-for-prime-squarefree-representations"
file := "mobius-inversion-for-prime-squarefree-representations"
%%%

固定 $`p<m` 后，$`\mu^2(m-p)=\sum_{d^2\mid m-p}\mu(d)`。换序后只需数满足 $`p\equiv m\bmod d^2` 的素数。严格端点使 $`m-p>0`。若 $`m` 本身是素数，包含端点的计数在每个模数下恰好多一。

{docstring AnalyticNumberTheory.AdditiveNumberTheory.primeSquarefreeCount}

{docstring AnalyticNumberTheory.AdditiveNumberTheory.strictPrimeClassCount}

{docstring AnalyticNumberTheory.AdditiveNumberTheory.piAP_eq_strictPrimeClassCount}

{docstring AnalyticNumberTheory.AdditiveNumberTheory.strictPrimeClassCount_le_one_of_not_coprime}

{docstring AnalyticNumberTheory.AdditiveNumberTheory.primeSquarefreeCount_eq_sum}

# 截去大平方因子的误差
%%%
tag := "large-square-divisors-in-the-representation-count"
file := "large-square-divisors-in-the-representation-count"
%%%

在 $`1\le D\le\lfloor\sqrt m\rfloor` 截断 Möbius 和。剩余部分的绝对值至多为 $`m/D+\lfloor\sqrt m\rfloor`。这是因为每个模 $`d^2` 的剩余类含有至多 $`m/d^2+1` 个候选整数，且 $`\sum_{D<d\le N}1/d^2\le1/D`。

{docstring AnalyticNumberTheory.AdditiveNumberTheory.sum_Ioc_inv_sq_le}

{docstring AnalyticNumberTheory.AdditiveNumberTheory.abs_primeSquarefreeCount_sub_truncated}

# 局部因子与统一正下界
%%%
tag := "local-factors-for-a-squarefree-summand"
file := "local-factors-for-a-squarefree-summand"
%%%

当 $`(d,m)=1` 时，平方模数对应的密度系数为 $`\mu(d)/\varphi(d^2)`。这些系数绝对可和，其总和 $`\mathfrak S(m)` 等于素数乘积。设 $`A=\zeta(2)\zeta(3)/\zeta(6)`，逐个比较局部因子可得对所有 $`m` 都成立的 $`\mathfrak S(m)\ge A^{-2}>0`。

{docstring AnalyticNumberTheory.AdditiveNumberTheory.primeSquarefreeCoefficient}

{docstring AnalyticNumberTheory.AdditiveNumberTheory.primeSquarefreeCoefficient_eq}

{docstring AnalyticNumberTheory.AdditiveNumberTheory.abs_primeSquarefreeCoefficient_le}

{docstring AnalyticNumberTheory.AdditiveNumberTheory.summable_abs_primeSquarefreeCoefficient}

{docstring AnalyticNumberTheory.AdditiveNumberTheory.primeSquarefreeDensity}

{docstring AnalyticNumberTheory.AdditiveNumberTheory.primeSquarefreeFactor}

{docstring AnalyticNumberTheory.AdditiveNumberTheory.hasProd_primeSquarefreeDensity}

{docstring AnalyticNumberTheory.AdditiveNumberTheory.inv_sq_mass_le_primeSquarefreeDensity}

# 局部密度级数的一致截断
%%%
tag := "uniform-tail-of-the-squarefree-density"
file := "uniform-tail-of-the-squarefree-density"
%%%

密度系数的绝对值由 $`\mu^2(d)/(d\varphi(d))` 控制。利用 $`n/\varphi(n)` 的均值界，对所有目标整数 $`m`，在 $`d=D` 截断密度级数产生的误差均为 $`O(1/D)`。

{docstring AnalyticNumberTheory.AdditiveNumberTheory.abs_primeSquarefreeDensity_sub_partial}

# 小平方模数的主项
%%%
tag := "small-square-moduli-and-the-main-term"
file := "small-square-moduli-and-the-main-term"
%%%

当 $`D\le(\log m)^k` 时，Siegel–Walfisz 定理适用于其中每个既约类。非既约类至多含一个素数。把各类相加，得到 $`\pi(m)` 乘以截断密度和，误差为 $`O_k(m/\log^k m)+O(D)`。

{docstring AnalyticNumberTheory.AdditiveNumberTheory.abs_small_primeSquarefree_classes}

# 表示数渐近公式
%%%
tag := "asymptotic-for-prime-plus-squarefree"
file := "asymptotic-for-prime-plus-squarefree"
%%%

对每个固定的自然数 $`k`，有 $`R(m)=\pi(m)\mathfrak S(m)+O_k(m/(\log m)^k)`。在证明中取 $`D=\lfloor(\log m)^k\rfloor`，分别控制平方因子和与密度和的尾部。再由素数定理和密度的统一正下界，即得本条目开头的渐近等价式。

{docstring AnalyticNumberTheory.AdditiveNumberTheory.primeSquarefreeCount_log_error}

{docstring AnalyticNumberTheory.AdditiveNumberTheory.primeSquarefreeCount_asymptotic}
