import AnalyticNumberTheory.AnalyticTools.Gamma.InfiniteProducts
import AnalyticNumberTheory.AnalyticTools.Gamma.OrderedProducts
import AnalyticNumberTheory.AnalyticTools.Gamma.OrderedProductTaylor
import AnalyticNumberTheory.AnalyticTools.Gamma.AlternatingProduct
import VersoManual

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "无穷乘积与对数判别" =>
%%%
tag := "infinite-products"
file := "infinite-products"
%%%

{index}[无穷乘积]给定复数列 $`u_n`，考察 $`\prod_n(1+u_n)`。讨论收敛时要先说明怎样取部分积，以及是否要求极限非零。

* {ref "ordered-complex-products"}[按自然顺序取部分积]允许相邻项抵消。{ref "alternating-harmonic-product"}[交错调和增量]给出一个条件收敛的例子。
* {ref "absolute-convergence-and-zero-factors"}[绝对收敛]可以用增量的模来检验，便于改变乘积的排列顺序。
* {ref "uniform-convergence-of-function-products"}[函数项乘积的一致收敛]用来研究极限的解析性，并在避开零点处求{ref "logarithmic-derivative-of-products"}[对数导数]。

# 按自然顺序收敛的无穷乘积
%%%
tag := "ordered-complex-products"
file := "ordered-complex-products"
%%%

给定复数列 $`f_n`，令 $`P_N=\prod_{0\le n<N}f_n`。这里称乘积按自然顺序收敛到 $`P`，是指 $`P_N\to P` 且 $`P\ne0`。非零条件排除了某一因子为零和部分积趋于零两种情形。

由 $`f_n=P_{n+1}/P_n` 得 $`f_n\to1`。因此若写成 $`f_n=1+u_n`，就一定有 $`u_n\to0`。将前 $`N` 个因子改成非零的 $`g_n`，极限只须乘以 $`\prod_{n<N}g_n/\prod_{n<N}f_n`。

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.HasOrderedProduct}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.HasOrderedProduct.factor_ne_zero}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.HasOrderedProduct.tendsto_one}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.HasOrderedProduct.tendsto_zero_of_one_add}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.HasOrderedProduct.replace_initial}

# 复无穷乘积的对数判别
%%%
tag := "logarithm-test-for-ordered-products"
file := "logarithm-test-for-ordered-products"
%%%

设 $`f_n\ne0`，对每个因子取主值对数。乘积按自然顺序收敛到 $`P\ne0` 的充要条件是
$$`\sum_{n<N}\log f_n\longrightarrow w,\qquad e^w=P.`

充分性由指数函数的连续性得到。证明必要性时，把部分积除以极限，令 $`d_N=\log(P_N/P)`。由于 $`d_N\to0`，充分大的 $`N` 满足 $`\log f_N=d_{N+1}-d_N`。将这些差分相加便得到收敛性。前面有限项可能带来 $`2\pi i` 的整数倍，因此 $`w` 未必是 $`P` 的主值对数。

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.exp_sum_range_log}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.hasOrderedProduct_of_tendsto_log}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.HasOrderedProduct.eventually_log_ratio}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.HasOrderedProduct.exists_tendsto_log}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.hasOrderedProduct_iff}

# 非负增量的乘积判别
%%%
tag := "products-with-nonnegative-increments"
file := "products-with-nonnegative-increments"
%%%

对任意有限集合 $`F`，若 $`u_n\ge0`，则有
$$`1+\sum_{n\in F}u_n\le\prod_{n\in F}(1+u_n)\le\exp\!\left(\sum_{n\in F}u_n\right).`

左边只保留乘积展开的常数项和一次项，右边逐项应用 $`1+x\le e^x`。把有限集合逐渐扩大时，部分和与部分积都单调递增。因此 $`\prod_n(1+u_n)` 收敛当且仅当 $`\sum_n u_n` 收敛，两端估计也传给极限。

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.one_add_sum_le_prod_one_add_of_nonneg}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.prod_one_add_le_rexp_sum_of_nonneg}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.multipliable_one_add_iff_summable_of_nonneg}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.one_add_tsum_le_tprod_one_add_of_nonneg}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.tprod_one_add_le_rexp_tsum_of_nonneg}

# 绝对收敛与乘积的非零性
%%%
tag := "absolute-convergence-and-zero-factors"
file := "absolute-convergence-and-zero-factors"
%%%

复乘积 $`\prod_n(1+u_n)` 的绝对收敛通常指 $`\prod_n(1+|u_n|)` 收敛。由{ref "products-with-nonnegative-increments"}[非负增量判别]，这等价于 $`\sum_n|u_n|<\infty`。在此条件下，原乘积按任意有限集取极限都得到同一个值。这个值等于零当且仅当有因子为零。

若各因子非零，则尾部有 $`|(1+u_n)^{-1}-1|\le2|u_n|`。这一估计也能用来控制倒数的乘积。

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.multipliable_one_add_complex_of_summable_norm}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.summable_norm_inv_sub_one_of_summable_norm}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.tprod_one_add_eq_zero_iff}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.tprod_one_add_ne_zero}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.cexp_tsum_log_one_add_eq_tprod}

# 从绝对收敛到有序收敛
%%%
tag := "from-absolute-to-ordered-products"
file := "from-absolute-to-ordered-products"
%%%

设 $`\sum_n|u_n|<\infty` 且 $`1+u_n\ne0`。沿初始区间 $`0\le n<N` 取部分积，就得到与无条件乘积相同的非零极限。这个引理把绝对收敛判别接到{ref "logarithm-test-for-ordered-products"}[有序乘积的对数判别]上。

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.hasOrderedProduct_of_summable_norm}

# 用对数的 Taylor 多项式判别收敛
%%%
tag := "taylor-test-for-ordered-products"
file := "taylor-test-for-ordered-products"
%%%

写 $`T_p(u)=\sum_{j=1}^p(-1)^{j+1}u^j/j`。设所有因子 $`1+u_n` 非零且 $`\sum_n|u_n|^{p+1}<\infty`。当 $`|u|\le1/2` 时，
$$`|\log(1+u)-T_p(u)|\le \frac{2}{p+1}|u|^{p+1}.`

因此余项级数绝对收敛。若 $`\sum_n T_p(u_n)` 按顺序收敛到 $`w`，把 $`w` 加上余项和再取指数，便是乘积的极限。特别地，若 $`\sum_n|u_n|^2<\infty`，则只需判断 $`\sum_n u_n` 是否按顺序收敛。

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.summable_log_sub_logTaylor_of_pow}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.hasOrderedProduct_iff_tendsto_logTaylor}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.exists_hasOrderedProduct_iff_of_summable_sq}

# 交错调和增量给出的条件收敛乘积
%%%
tag := "alternating-harmonic-product"
file := "alternating-harmonic-product"
%%%

考虑从 $`n=0` 开始的乘积
$$`\prod_{n=0}^\infty\left(1+\frac{(-1)^n}{n+1}\right)
=2\cdot\frac12\cdot\frac43\cdot\frac34\cdot\frac65\cdot\frac56\cdots.`

相邻的两项相乘等于一，所以 $`P_{2k}=1`。还要检查奇数个因子的情形，此时 $`P_{2k+1}=1+1/(2k+1)`。两列都趋于一。另一方面，增量的模之和是发散的调和级数，故该乘积只有条件收敛。

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.alternatingProductIncrement}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.alternating_product_even}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.alternating_product_odd}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.hasOrderedProduct_alternating}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.not_summable_norm_alternatingProductIncrement}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.not_multipliable_one_add_norm_alternatingProductIncrement}

# 函数项乘积的一致收敛
%%%
tag := "uniform-convergence-of-function-products"
file := "uniform-convergence-of-function-products"
%%%

若对每个 $`z\in S` 都有 $`|u_n(z)|\le M_n`，且 $`\sum_n M_n<\infty`，则乘积 $`\prod_n(1+u_n(z))` 在 $`S` 上一致收敛。这个判别法通过同一组上界同时控制部分积和尾积。

在开集上处理连续函数时，若只需要局部一致收敛，可对每个紧子集另选上界，并允许在该紧集上略去有限个初始因子。

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.hasProdUniformlyOn_one_add_of_le}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.hasProdUniformlyOn_one_add_of_compact}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.hasProdLocallyUniformlyOn_one_add_of_compact_bound}

# 无穷乘积的解析性与零点
%%%
tag := "analyticity-and-zeros-of-infinite-products"
file := "analyticity-and-zeros-of-infinite-products"
%%%

设各 $`u_n` 在开集 $`U` 内解析，并在每个紧子集上满足{ref "uniform-convergence-of-function-products"}[一致收敛判别]的尾项条件。有限部分积解析，局部一致极限 $`P` 仍解析。如果所有因子都不为零，再对每一点使用绝对收敛判别就得到 $`P(z)\ne0`。

这两步把{ref "entire-functions"}[典型乘积]的零点问题化为对单个因子的分析。

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.differentiableOn_tprod_one_add}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.analyticOnNhd_tprod_one_add}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.tprod_one_add_ne_zero_on}

# 解析函数乘积的对数导数
%%%
tag := "logarithmic-derivative-of-products"
file := "logarithmic-derivative-of-products"
%%%

令 $`P(z)=\prod_n(1+u_n(z))`。在每个紧子集上用可和数列控制解析增量的尾部，Cauchy 估计就能在内点控制导数级数。若 $`1+u_n(z)\ne0` 对每个 $`n` 成立，则
$$`\frac{P'(z)}{P(z)}=\sum_n\frac{u_n'(z)}{1+u_n(z)}.`

这个等式把{ref "gamma-stirling"}[Gamma 函数倒数的乘积]和{ref "euler-products"}[Euler 乘积]转化成适合估计的级数。

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.summable_norm_deriv_of_compact_bound}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.summable_logDeriv_one_add_of_compact_bound}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.logDeriv_tprod_one_add_eq_tsum}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.hasDerivAt_tprod_one_add}
