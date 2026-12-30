import AnalyticNumberTheory.AnalyticTools.Summation.Abel
import AnalyticNumberTheory.AnalyticTools.Summation.ReciprocalMean
import AnalyticNumberTheory.AnalyticTools.Summation.MidpointHarmonic
import AnalyticNumberTheory.AnalyticTools.Summation.CumulativeMoments
import AnalyticNumberTheory.AnalyticTools.Summation.LinearPrefixWeights
import AnalyticNumberTheory.AnalyticTools.Summation.TriangularDifferences
import AnalyticNumberTheory.AnalyticTools.Summation.Multiples
import AnalyticNumberTheory.AnalyticTools.Summation.PeriodicIntervals
import AnalyticNumberTheory.AnalyticTools.Summation.IntegerResidueSeries
import AnalyticNumberTheory.AnalyticTools.Summation.PowerSumMajorants
import AnalyticNumberTheory.AnalyticTools.ResiduePrefixEnergy
import AnalyticNumberTheory.AnalyticTools.PeriodicStepMean
import AnalyticNumberTheory.AnalyticTools.PeriodicStepFourier
import AnalyticNumberTheory.AnalyticTools.PeriodicStepLimits
import AnalyticNumberTheory.AnalyticTools.Summation.LogarithmicAbelTransform
import AnalyticNumberTheory.AnalyticTools.Summation.QuadraticHarmonicMeans
import AnalyticNumberTheory.AnalyticTools.Summation.QuadraticHarmonicDerivative
import AnalyticNumberTheory.AnalyticTools.Summation.QuadraticHarmonicRemainder
import AnalyticNumberTheory.AnalyticTools.Summation.IntegratedDilates
import AnalyticNumberTheory.AnalyticTools.Summation.LogarithmicDilates
import AnalyticNumberTheory.AnalyticTools.Summation.QuadraticHarmonicProfile
import AnalyticNumberTheory.AnalyticTools.Summation.QuadraticProfileIntegrals
import AnalyticNumberTheory.AnalyticTools.Summation.LinearHarmonicProfile
import AnalyticNumberTheory.AnalyticTools.Summation.HarmonicProfileDifference
import AnalyticNumberTheory.AnalyticTools.Summation.HarmonicProfileSlopeMoments
import AnalyticNumberTheory.AnalyticTools.Summation.HarmonicProfileTruncatedIntegrals
import AnalyticNumberTheory.AnalyticTools.Summation.TruncatedLogarithmicDilates
import AnalyticNumberTheory.AnalyticTools.Summation.QuadraticProfileFactorial
import AnalyticNumberTheory.AnalyticTools.Summation.QuadraticProfileLogMoment
import AnalyticNumberTheory.AnalyticTools.Summation.DyadicTails
import AnalyticNumberTheory.AnalyticTools.Summation.LogarithmicWindowTails
import AnalyticNumberTheory.AnalyticTools.Summation.DyadicUniformBounds
import AnalyticNumberTheory.AnalyticTools.Summation.ComplexEulerMaclaurin
import AnalyticNumberTheory.AnalyticTools.Summation.HalfLineEulerMaclaurin
import AnalyticNumberTheory.AnalyticTools.Summation.ComplexEulerMaclaurinExpansion
import AnalyticNumberTheory.AnalyticTools.Summation.IntegerEulerMaclaurin
import AnalyticNumberTheory.AnalyticTools.Summation.HarmonicEulerMaclaurin
import AnalyticNumberTheory.AnalyticTools.Summation.HarmonicEulerTail
import AnalyticNumberTheory.AnalyticTools.Summation.BernoulliValues
import AnalyticNumberTheory.AnalyticTools.Summation.LogTwoPrecision
import AnalyticNumberTheory.AnalyticTools.Summation.EulerConstantPrecision
import AnalyticNumberTheory.AnalyticTools.Summation.AbelSteps
import AnalyticNumberTheory.AnalyticTools.Summation.AbelFrequencies
import AnalyticNumberTheory.AnalyticTools.Summation.AbelMainTerm
import AnalyticNumberTheory.AnalyticTools.Summation.WeightedDiscrepancy
import AnalyticNumberTheory.DirichletSeries.WeightedFrequency
import AnalyticNumberTheory.AnalyticTools.Summation.BernoulliRecursion
import AnalyticNumberTheory.AnalyticTools.Summation.BernoulliPolynomials
import AnalyticNumberTheory.AnalyticTools.Summation.BernoulliFourier
import AnalyticNumberTheory.AnalyticTools.Summation.HarmonicEulerSign
import AnalyticNumberTheory.AnalyticTools.Summation.HarmonicEulerBounds
import AnalyticNumberTheory.AnalyticTools.Summation.PowerLogSeries
import AnalyticNumberTheory.AnalyticTools.Summation.AlternatingRemainder
import AnalyticNumberTheory.AnalyticTools.Summation.DecreasingWeights
import VersoManual

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open AnalyticNumberTheory.AnalyticTools.Summation

#doc (Manual) "分部求和、Euler–Maclaurin 公式与调和数" =>
%%%
tag := "abel-summation"
file := "abel-summation"
%%%

{index}[Abel 分部求和]给定实数 $`x\ge 1`，记 $`H_{\lfloor x\rfloor}=\sum_{1\le n\le x}1/n`。把计数函数 $`\lfloor t\rfloor=t-\{t\}` 代入 Abel 分部求和公式，连续部分给出 $`\log x`，小数部分留下一个可积的余项。

{docstring sum_inv_abel_formula}

从 $`1` 积到无穷远，余项产生 Euler 常数 $`\gamma`。截断在 $`x` 处时，调和数与 $`\log x+\gamma` 的距离至多为 $`1/x`。这个误差界对非整数端点同样成立。

{docstring abs_sum_inv_sub_log_sub_gamma_le}

# 任意实数位置上的 Abel 分部求和
%%%
tag := "abel-summation-at-real-locations"
file := "abel-summation-at-real-locations"
%%%

在有限个位置 $`p_i` 放置复数权重 $`c_i`，令 $`P(t)=\sum_{p_i\le t}c_i`。对每一个位置分别应用微积分基本定理，再交换有限求和与积分，得到

$$`\sum_{a<p_i\le b}c_i w(p_i)=P(b)w(b)-P(a)w(a)-\int_a^b P(t)w'(t)\,dt.`

同一点可以放置多个权重。若 $`p_i=a`，这个位置对两个边界项之差的贡献恰好被积分抵消。若 $`p_i=b>a`，它保留在右边界项里。这个区别决定了左开右闭的求和约定。

{docstring AnalyticNumberTheory.AnalyticTools.Summation.weightedPrefixAt}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.intervalIntegrable_weightedPrefixAt_mul}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.abel_summation_finset}

# 从有限集到趋于无穷的实数序列
%%%
tag := "abel-summation-along-a-sequence"
file := "abel-summation-along-a-sequence"
%%%

只要 $`\{i:p_i\le b\}` 有限，区间 $`[a,b]` 上的全部部分和就能在同一个有限集中计算。因此求和指标可以取任意集合。对于自然数下标，条件 $`p_n\to+\infty` 已经足够。

例如 $`p_{2k}=p_{2k+1}=k` 时，每个整数处的跳跃为 $`c_{2k}+c_{2k+1}`。公式仍逐项计数，无需预先合并相同位置。

{docstring AnalyticNumberTheory.AnalyticTools.Summation.discretePrefixAt}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.discretePrefixAt_eq_weightedPrefixAt}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.intervalIntegrable_discretePrefixAt_mul}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.abel_summation_of_finite_below}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.finite_below_of_tendsto_atTop}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.abel_summation_sequence}

# 递减权对部分和的影响
%%%
tag := "partial-sums-with-decreasing-weights"
file := "partial-sums-with-decreasing-weights"
%%%

设 $`z_j` 取值于实赋范空间，$`w_j` 非负且单调不增。如果 $`\|\sum_{j<k} z_j\|\le C` 对每个 $`0\le k\le N` 成立，则
$$`\left\|\sum_{j<N}w_jz_j\right\|\le w_0 C.`
分部求和把加权和写成各个部分和的非负线性组合。对于 $`N>0`，这些系数为 $`w_j-w_{j+1}` 和最后一项 $`w_{N-1}`，总和正好是 $`w_0`。

{docstring AnalyticNumberTheory.AnalyticTools.Summation.norm_sum_range_antitone_weight}

# 从部分和的主项提取加权主项
%%%
tag := "abel-summation-main-term"
file := "abel-summation-main-term"
%%%

设 $`P=F+E`，其中 $`F` 连续可微。把 $`F` 的贡献单独分部积分，得到

$$`\sum_{a<p_i\le b}c_iw(p_i)-\int_a^b F'(t)w(t)\,dt=E(b)w(b)-E(a)w(a)-\int_a^b E(t)w'(t)\,dt.`

若处处有 $`|E(t)|\le M`，则右边的模至多为 $`M\left(|w(a)|+|w(b)|+\int_a^b |w'(t)|\,dt\right)`。这个界对振荡的复权同样适用。

{docstring AnalyticNumberTheory.AnalyticTools.Summation.abel_main_term}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.norm_abel_main_term}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.abel_summation_finset_main_term}

# 正整数求和的复权误差
%%%
tag := "complex-weights-on-integer-sums"
file := "complex-weights-on-integer-sums"
%%%

取 $`P(t)=\sum_{1\le n\le t}c_n`。在 $`0\le a\le b` 下，求和范围精确地写成 $`\lfloor a\rfloor<n\le\lfloor b\rfloor`。给出权函数的导数后，下面的公式可以直接用于这个整数区间。

若 $`w` 为非负实函数且 $`w'\le 0`，则 $`\int_a^b |w'|=w(a)-w(b)`，故一般的误差界化为 $`2Mw(a)`。

{docstring AnalyticNumberTheory.AnalyticTools.Summation.abel_summation_Ioc_derivative}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.intervalIntegrable_Icc_sum_mul}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.abel_summation_Ioc_main_term}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.norm_weighted_sum_sub_integral_complex}

# 一般 Dirichlet 级数截断和的可微权
%%%
tag := "differentiably-weighted-dirichlet-cutoffs"
file := "differentiably-weighted-dirichlet-cutoffs"
%%%

固定复数 $`s`，取 $`P(t)=\sum_{\lambda_n\le t}a_n e^{-s\lambda_n}`。设 $`C(t)` 是不超过 $`t` 的频率个数。下标从零起算，故 $`u<\lambda_n\le v` 等价于 $`C(u)\le n<C(v)`。即使首个频率等于零，这个约定也保持不变。

对系数再乘 $`w(\lambda_n)`，即可用 $`P` 的边界值与积分表示新的截断和。这里的和都是有限和，所以 $`s` 可以位于收敛半平面之外。

{docstring AnalyticNumberTheory.DirichletSeries.DirichletFrequency.discretePrefixAt_eq_summatory}

{docstring AnalyticNumberTheory.DirichletSeries.DirichletFrequency.tsum_Ioc_eq_sum_Ico}

{docstring AnalyticNumberTheory.DirichletSeries.DirichletFrequency.summatory_abel_weight}

{docstring AnalyticNumberTheory.DirichletSeries.DirichletFrequency.norm_summatory_weight_sub_integral}

# 对数幂的比较与级数敛散性
%%%
tag := "logarithmic-power-comparison"
file := "logarithmic-power-comparison"
%%%

给定实数 $`q` 和任意 $`r>0`，充分大的 $`n` 满足 $`(\log n)^q\le n^r`。这个比较可吸收任意固定次的对数损失，直到幂次恰好等于临界值。

在 $`\sum_{n\ge2}n^{-p}(\log n)^{-q}` 中，若 $`p>1` 则收敛，若 $`p<1` 则发散。等号处的判据为 $`q>1`。同一个定理可用于求零点序列的收敛指数，也可用于求 Dirichlet 级数的绝对收敛横坐标。

{docstring AnalyticNumberTheory.AnalyticTools.Summation.eventually_log_power_le}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.summable_power_log_iff}

# 条件收敛交错级数的首个遗漏项估计
%%%
tag := "alternating-first-omitted-term"
file := "alternating-first-omitted-term"
%%%

设实数列 $`w_n` 单调不增，趋于零。记 $`S_N=\sum_{k<N}(-1)^kw_k`。偶数项部分和从下方逼近极限 $`L`，奇数项部分和从上方逼近它，故

$$`|L-S_N|\le |S_{N+1}-S_N|=w_N.`

这里直接构造有序部分和的极限和误差界，允许 $`\sum w_n` 发散。

{docstring AnalyticNumberTheory.AnalyticTools.Summation.exists_alternating_limit_with_error}

# 锯齿函数与周期 Bernoulli 函数
%%%
tag := "normalized-periodic-bernoulli-functions"
file := "normalized-periodic-bernoulli-functions"
%%%

令 $`\{x\}=x-\lfloor x\rfloor`，记 $`b_j(x)=B_j(\{x\})/j!`。除以阶乘后，各阶之间的积分递推不再带系数。一次函数 $`b_1(x)=\{x\}-1/2` 在每个整数处取右极限 $`-1/2`。在 Euler–Maclaurin 公式中，这个取值决定了整数端点的贡献。

{docstring AnalyticNumberTheory.AnalyticTools.Summation.sawtooth}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.periodicBernoulli}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.bernoulliKernel}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.bernoulliKernel_periodic}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.bernoulliKernel_one}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.continuous_bernoulliKernel}

# 零均值原函数与 Bernoulli 函数的唯一性
%%%
tag := "mean-zero-bernoulli-primitives"
file := "mean-zero-bernoulli-primitives"
%%%

任取 $`j\ge 1` 与实数 $`a,b`，有
$$`\int_a^b b_j(t)\,dt=b_{j+1}(b)-b_{j+1}(a).`

取 $`b=a+1` 即知每个正阶函数在一个周期内的积分为零。反过来，从 $`b_1` 出发，将 $`b_j` 从零积分到 $`x`，再减去所得原函数在 $`[0,1]` 上的平均值，就唯一确定了 $`b_{j+1}`。

{docstring AnalyticNumberTheory.AnalyticTools.Summation.integral_bernoulliKernel}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.integral_bernoulliKernel_period}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.meanZeroPrimitive}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.eq_meanZeroPrimitive_of_integral}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.bernoulliKernel_succ_eq_meanZeroPrimitive}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.bernoulliKernel_unique}

# 低阶周期 Bernoulli 函数的显式公式
%%%
tag := "low-degree-periodic-bernoulli-polynomials"
file := "low-degree-periodic-bernoulli-polynomials"
%%%

令 $`u=\{x\}`。前几阶的多项式为

$$`\begin{aligned}
 b_2(x)&=u^2/2-u/2+1/12,\\
 b_3(x)&=u^3/6-u^2/4+u/12,\\
 b_4(x)&=u^4/24-u^3/12+u^2/24-1/720.
\end{aligned}`

取 $`u=0` 就得到整数端点处的校正系数。

{docstring AnalyticNumberTheory.AnalyticTools.Summation.bernoulliKernel_two}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.bernoulliKernel_three}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.bernoulliKernel_four}

# 周期 Bernoulli 函数的 Fourier 级数
%%%
tag := "fourier-series-of-periodic-bernoulli-functions"
file := "fourier-series-of-periodic-bernoulli-functions"
%%%

对 $`m\ge 1` 与任意实数 $`x`，有绝对收敛的展开

$$`\begin{aligned}
 b_{2m}(x)&=2(-1)^{m+1}\sum_{n\ge1}\frac{\cos(2\pi nx)}{(2\pi n)^{2m}},\\
 b_{2m+1}(x)&=2(-1)^{m+1}\sum_{n\ge1}\frac{\sin(2\pi nx)}{(2\pi n)^{2m+1}}.
\end{aligned}`

因此偶数阶函数是偶函数，三次以上的奇数阶函数是奇函数。一阶的正弦展开在整数处收敛到左右极限的平均值，详见{ref "midpoint-sawtooth"}[锯齿函数在跳点的 Fourier 值]。

{docstring AnalyticNumberTheory.AnalyticTools.Summation.hasSum_bernoulliKernel_cos}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.hasSum_bernoulliKernel_sin}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.bernoulliKernel_even_neg}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.bernoulliKernel_odd_neg}

# 偶阶 Bernoulli 函数的符号与极值
%%%
tag := "signs-of-even-bernoulli-values"
file := "signs-of-even-bernoulli-values"
%%%

将 $`x=0` 代入余弦展开，得到 $`(-1)^{m+1}b_{2m}(0)=2\zeta(2m)/(2\pi)^{2m}>0`。又因各余弦的绝对值至多为一，$`|b_{2m}(x)|\le |b_{2m}(0)|`。因此带符号的差 $`(-1)^{m+1}(b_{2m}(0)-b_{2m}(x))` 在整条实轴上非负。

{docstring AnalyticNumberTheory.AnalyticTools.Summation.bernoulliKernel_even_sign}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.bernoulliKernel_even_sub_nonneg}

# 复值函数在实截点的 Euler–Maclaurin 公式
%%%
tag := "complex-euler-maclaurin-at-real-endpoints"
file := "complex-euler-maclaurin-at-real-endpoints"
%%%

对 $`0\le u\le v` 和复值连续可微函数 $`f`，区间 $`u<n\le v` 内的和等于 $`\int_u^v f(t)\,dt+\int_u^v b_1(t)f'(t)\,dt-[b_1(t)f(t)]_u^v`，其中 $`b_1(t)=\{t\}-1/2`。因此当端点跨过一个整数时，部分和与端点项的跳跃可以直接核对。

{docstring AnalyticNumberTheory.AnalyticTools.Summation.intervalIntegrable_bernoulliKernel_mul_complex}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.euler_maclaurin_Ioc_real_complex}

# 跨过零点的 Euler–Maclaurin 求和
%%%
tag := "euler-maclaurin-across-zero"
file := "euler-maclaurin-across-zero"
%%%

当 $`a\le b` 可以为负时，必须保留整数部分的符号。整数区间 $`a<n\le b` 恰好是 $`\lfloor a\rfloor<n\le\lfloor b\rfloor`。例如 $`(-1.5,1]` 包含 $`-1,0,1`。若先把端点向下取整到自然数，前两项就会消失。

一阶求和公式在整个实轴上成立。将复值函数分别投影到实部和虚部，两次应用实值公式即可。两端点非负时，整数与自然数两种指标的和相等。

{docstring AnalyticNumberTheory.AnalyticTools.Summation.euler_maclaurin_first_order_Ioc_int_complex}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.sum_Ioc_natFloor_eq_intFloor}

# 复值 Euler–Maclaurin 公式的任意阶展开
%%%
tag := "complex-euler-maclaurin-at-any-order"
file := "complex-euler-maclaurin-at-any-order"
%%%

令 $`b_j(t)=B_j(\{t\})/j!`，其中 $`B_j` 为 Bernoulli 多项式。设 $`D_0=f`，且对 $`0\le j<\ell` 有 $`D_j'=D_{j+1}`，最后的 $`D_\ell` 连续。反复分部积分可得
$$`\sum_{a<n\le b} f(n)=\int_a^b f(t)\,dt+
\sum_{j=1}^{\ell}(-1)^j[b_j(t)D_{j-1}(t)]_a^b+
(-1)^{\ell+1}\int_a^b b_\ell(t)D_\ell(t)\,dt.`
若已知导数的闭式，可直接传入函数族 $`D_j`。若想保留导数记号，也可令 $`D_j=f^{(j)}`。

{docstring AnalyticNumberTheory.AnalyticTools.Summation.eulerMaclaurinBoundary}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.integral_bernoulliKernel_mul_complex}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.euler_maclaurin_of_derivatives}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.euler_maclaurin_higher_order_Ioc_int_complex}

# 保留全部偶数阶校正项的误差界
%%%
tag := "error-after-even-euler-maclaurin-corrections"
file := "error-after-even-euler-maclaurin-corrections"
%%%

取 $`\ell=2m` 并保留到第 $`2m` 阶的全部端点项。由 $`|b_{2m}(t)|\le |b_{2m}(0)|`，余项的模至多为 $`|b_{2m}(0)|\int_a^b|D_{2m}(t)|\,dt`。这里的核上界在整数点取到。这个误差界适用于实截点，端点的奇数阶项不能一概删去。

{docstring AnalyticNumberTheory.AnalyticTools.Summation.norm_euler_maclaurin_even_error}

# 整数端点与移入余项的末次校正
%%%
tag := "integer-boundaries-and-shifted-bernoulli-remainder"
file := "integer-boundaries-and-shifted-bernoulli-remainder"
%%%

当 $`M,N` 都是整数时，$`b_1(M)=b_1(N)=-1/2`，高于一阶的奇数阶核在两端都为零。首个端点项因而是 $`(f(N)-f(M))/2`，其余校正只涉及奇数阶导数。

将第 $`2m` 阶端点差改写为导数的积分，便能把最末校正项与余项合并为 $`\int_M^N(b_{2m}(0)-b_{2m}(t))D_{2m}(t)\,dt`。显式校正和中只剩下 $`1\le j<m` 的偶数阶项。$`m=1` 时该和为空。

{docstring AnalyticNumberTheory.AnalyticTools.Summation.bernoulliKernel_intCast_eq_zero_arg}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.bernoulliKernel_odd_intCast}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.eulerMaclaurinEvenTerm}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.sum_eulerMaclaurinBoundary_even}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.euler_maclaurin_integer_remainder}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.euler_maclaurin_nat_remainder}

# 调和数在两个截点之间的精确差分
%%%
tag := "finite-differences-of-the-harmonic-expansion"
file := "finite-differences-of-the-harmonic-expansion"
%%%

函数 $`f(t)=1/t` 的第 $`j` 阶导数为 $`(-1)^jj!/t^{j+1}`。代入整数端点公式，定义
$$`C_m(x)=\frac1{2x}-\sum_{1\le j<m}\frac{(2j-1)!\,b_{2j}(0)}{x^{2j}},
\quad r_m(t)=\frac{(2m)![b_{2m}(0)-b_{2m}(t)]}{t^{2m+1}}.`
若 $`1\le M\le N`，则 $`H_N-\log N-C_m(N)` 与 $`H_M-\log M-C_m(M)` 的差恰好等于 $`\int_M^N r_m(t)\,dt`。此时无需知道极限常数的数值。

{docstring AnalyticNumberTheory.AnalyticTools.Summation.reciprocalDerivative}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.hasDerivAt_reciprocalDerivative}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.harmonicEulerCorrection}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.harmonicEulerDensity}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.harmonic_euler_difference}

# 调和数的任意阶展开与欧拉常数
%%%
tag := "harmonic-expansion-with-integral-remainder"
file := "harmonic-expansion-with-integral-remainder"
%%%

固定 $`m\ge1`，让差分公式的右端点趋于无穷。有限校正和趋于零，而 $`H_N-\log N\to\gamma`，故每个阶数给出的常数都是同一个 $`\gamma`。对任意正整数 $`N`，
$$`H_N=\log N+\gamma+C_m(N)-\int_N^\infty r_m(t)\,dt.`
分别估计核的两项，再积分 $`t^{-2m-1}`，得到 $`|\gamma-(H_N-\log N-C_m(N))|\le 2|B_{2m}|/(2mN^{2m})`。截点与阶数可以独立选取。

{docstring AnalyticNumberTheory.AnalyticTools.Summation.tendsto_harmonicEulerCorrection}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.harmonicEulerDensity_tail}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.harmonic_euler_expansion}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.abs_eulerMascheroniConstant_sub_harmonic_approx}

# 调和数展开中余项的严格符号
%%%
tag := "strict-sign-of-the-harmonic-remainder"
file := "strict-sign-of-the-harmonic-remainder"
%%%

记 $`E_m(N)=H_N-\log N-\gamma-C_m(N)`。在余项的积分中，给核函数乘上 $`(-1)^{m+1}` 后，被积函数处处非负。只保留区间 $`[N,N+1]`，并把分母换成这段上的最大值。利用零均值，可得

$$`(-1)^m E_m(N)\ge \frac{(2m)!\,|b_{2m}(0)|}{(N+1)^{2m+1}}>0.`

这就排除了余项恰好为零的可能。

{docstring AnalyticNumberTheory.AnalyticTools.Summation.harmonicEulerDensity_tail_lower}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.harmonicEulerDensity_tail_sign}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.harmonic_euler_remainder_sign}

# 用首个省略项控制调和数的误差
%%%
tag := "first-omitted-term-for-harmonic-numbers"
file := "first-omitted-term-for-harmonic-numbers"
%%%

相邻两次截断的余项符号相反，所以真值严格落在两个截断值之间。对所有正整数 $`m,N`，有

$$`0<(-1)^m E_m(N)<\frac{(2m-1)!\,|b_{2m}(0)|}{N^{2m}}.`

例如令 $`L_N=\log N+\gamma+1/(2N)-1/(12N^2)`，就有 $`L_N<H_N<L_N+1/(120N^4)`。将这个不等式移项，也能从有限调和数得到欧拉常数的上下界。

{docstring AnalyticNumberTheory.AnalyticTools.Summation.harmonicEulerCorrection_succ}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.harmonic_euler_remainder_bounds}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.abs_eulerMascheroniConstant_sub_harmonic_approx_lt}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.harmonic_between_quadratic_and_quartic}

# Bernoulli 数的有理递推
%%%
tag := "exact-bernoulli-numbers-through-sixteen"
file := "exact-bernoulli-numbers-through-sixteen"
%%%

采用 $`B_0=1,\ B_1=-1/2` 的约定。对 $`n\ge1`，恒等式 $`\sum_{k=0}^n\binom{n+1}{k}B_k=0` 中末项的系数是 $`n+1`，所以已知低阶值就能确定 $`B_n`。结合 $`B_2=1/6` 与高阶奇数项为零的性质，可在有理数域中逐步算到 $`B_{16}=-3617/510`。这些等式给出了后面估计欧拉常数所需的全部系数。

{docstring AnalyticNumberTheory.AnalyticTools.Summation.bernoulli_eq_4}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.bernoulli_eq_6}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.bernoulli_eq_8}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.bernoulli_eq_10}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.bernoulli_eq_12}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.bernoulli_eq_14}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.bernoulli_eq_16}

# 用有理级数估计二的自然对数
%%%
tag := "rational-approximation-to-log-two"
file := "rational-approximation-to-log-two"
%%%

在 $`-\log(1-x)=\sum_{j\ge1}x^j/j` 中取 $`x=1/2`。前七十项全是有理数，余和小于 $`\sum_{j>70}2^{-j}=2^{-70}`。把部分和与有限小数比较，即可严格证明 $`|\log 2-0.69314718055994530942|\le10^{-20}`。

{docstring AnalyticNumberTheory.AnalyticTools.Summation.abs_log_two_sub_decimal_le}

# 欧拉常数的可核验数值估计
%%%
tag := "a-certified-approximation-to-eulers-constant"
file := "a-certified-approximation-to-eulers-constant"
%%%

取 $`N=16,\ m=8`，计算 $`H_{16}` 并扣除含半端点项和七个偶数阶校正项的 $`C_8(16)`。将对数项写为 $`4\log2`，则近似值为
$$`\frac{43491640226352101483047}{12983337293753855508480}-4\log 2.`
十六阶余项的绝对值至多为 $`5\cdot10^{-20}`。再计入 $`\log2` 的近似误差和有限小数的舍入误差，得到 $`|\gamma-0.57721566490153286062|\le10^{-19}`。

{docstring AnalyticNumberTheory.AnalyticTools.Summation.bernoulliKernel_zero_arg}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.harmonic_sixteen_sub_euler_correction}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.abs_eulerMascheroniConstant_sub_rational_log_two_le}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.abs_eulerMascheroniConstant_sub_decimal_le}

# 半直线上的二阶 Euler–Maclaurin 求和
%%%
tag := "second-order-euler-maclaurin-on-the-half-line"
file := "second-order-euler-maclaurin-on-the-half-line"
%%%

从包含两个端点的整数和出发，对周期函数 $`b_1` 再作一次分部积分。若 $`\sum_{n\ge0}f(n)` 绝对收敛，$`f'(N)\to0`，且 $`f` 与 $`b_2 f''` 均可积，则
$`\sum_{n\ge0} f(n)-\int_0^\infty f(t)\,dt=f(0)/2-b_2(0)f'(0)-\int_0^\infty b_2(t) f''(t)\,dt`。
保留零端点的两项可直接用于带平移的指数和。

{docstring AnalyticNumberTheory.AnalyticTools.Summation.sum_range_eulerMaclaurin_two}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.tsum_eulerMaclaurin_halfLine_two}

# 所有部分和的和与一次矩
%%%
tag := "cumulative-first-moment"
file := "cumulative-first-moment"
%%%

给定 $`f(0),\ldots,f(N-1)`，记 $`P(a)=\sum_{n<a}f(n)`。当 $`a` 从零走到 $`N-1`，项 $`f(n)` 被计入 $`N-1-n` 次。因此

$$`\sum_{a<N}P(a)+\sum_{n<N}nf(n)=(N-1)\sum_{n<N}f(n).`

{docstring sum_prefix_add_first_moment}

若整个周期的总和为零，右侧消失。于是{ref "cyclic-prefix-fourier"}[周期部分和]在所有剩余类上的和等于负的一次矩。一次矩的权取各剩余类的最小非负代表。

{docstring sum_cyclicPrefix_eq_neg_first_moment}

# 调和和的二次平滑
%%%
tag := "quadratically-weighted-harmonic-sum"
file := "quadratically-weighted-harmonic-sum"
%%%

在调和和中乘入 $`(1-n/x)^2` 后，新常数项为 $`\gamma-3/2`。展开平方得到只含普通调和数与 $`\lfloor x\rfloor` 的恒等式。被平滑权去掉的部分在所有正实截点都至多为 $`2`，在无穷远处趋于 $`3/2`。

{docstring AnalyticNumberTheory.AnalyticTools.Summation.quadraticHarmonicSum}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.sum_initial_natCast_real}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.quadraticHarmonicSum_eq}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.tendsto_quadraticHarmonicSum_sub_log}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.abs_quadraticHarmonicSum_sub_harmonic}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.tendsto_quadraticHarmonicSum_sub_harmonic}

# 二次截点在整数处的导数
%%%
tag := "differentiating-a-moving-quadratic-cutoff"
file := "differentiating-a-moving-quadratic-cutoff"
%%%

当实截点穿过整数，新加入的项及其一阶导数都为零。因此二次加权调和和在整个正实轴可微。写 $`m=\lfloor y\rfloor`，其导数为 $`2m/y^2-m(m+1)/y^3`。

{docstring AnalyticNumberTheory.AnalyticTools.Summation.hasDerivAt_quadraticHarmonicSum}

# 二次调和和的倒数项
%%%
tag := "secondary-term-of-the-quadratic-harmonic-sum"
file := "secondary-term-of-the-quadratic-harmonic-sum"
%%%

从二次调和和中减去 $`\log y+\gamma-3/2+1/y`，剩余函数的导数恰为 $`\{y\}(1-\{y\})/y^3`。它在无穷远处的极限为零，对导数作尾积分便得余项绝对值至多 $`1/(2y^2)`。

{docstring AnalyticNumberTheory.AnalyticTools.Summation.quadraticHarmonicRemainder}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.hasDerivAt_quadraticHarmonicRemainder}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.abs_quadraticHarmonicRemainder_le}

# 积分与乘法尺度上的求和
%%%
tag := "integrating-multiplicative-dilates"
file := "integrating-multiplicative-dilates"
%%%

设 $`W(v)=\sum_{n\le v}w(n)`。把各项的积分上限取作 $`x/n`，换序后得到积分 $`\int_0^\infty W(x/t)D(t)\,dt`。先给出有限和恒等式，再在绝对可积条件下推广到无穷和。

{docstring AnalyticNumberTheory.AnalyticTools.Summation.sum_integrated_dilates}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.tsum_integrated_dilates}

# 对数主项在平滑求和下的变化
%%%
tag := "logarithmic-means-under-smoothing"
file := "logarithmic-means-under-smoothing"
%%%

若 $`W(v)=\log v+C+O(v^{-\delta})`，且积分核 $`D` 的总质量为一，则平滑后的常数项为 $`C-\int_0^\infty\log t\,D(t)\,dt`。核的绝对 $`\delta` 阶矩给出余项的显式界。

{docstring AnalyticNumberTheory.AnalyticTools.Summation.abs_smoothed_logarithmic_mean}

# 二次调和和的归一化余项
%%%
tag := "secondary-term-of-the-quadratic-harmonic-mean"
file := "secondary-term-of-the-quadratic-harmonic-mean"
%%%

记 $`F(y)=\sum_{n\le y}(1-n/y)^2/n`。函数 $`k(y)=y(F(y)-\log y-\gamma+3/2)` 在零点的极限为零，在无穷远处的极限为一。其导数在正半轴上满足 $`|k'(y)|\le 2/y^2`，零点附近还可用显式对数表达式。

{docstring AnalyticNumberTheory.AnalyticTools.Summation.quadraticHarmonicProfile}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.hasDerivAt_quadraticHarmonicProfile}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.quadraticHarmonicProfile_of_lt_one}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.tendsto_quadraticHarmonicProfile_zero}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.tendsto_quadraticHarmonicProfile_atTop}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.abs_deriv_quadraticHarmonicProfile_le}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.deriv_quadraticHarmonicProfile_of_lt_one}

# 二次调和平滑核的质量与矩
%%%
tag := "moments-of-the-quadratic-harmonic-kernel"
file := "moments-of-the-quadratic-harmonic-kernel"
%%%

在 $`(0,\infty)` 上，$`k'`、$`|\log t|\,|k'(t)|` 和 $`t^{1/4}|k'(t)|` 都可积。对导数积分可恢复 $`k(y)`，令上限趋于无穷便得到归一化条件 $`\int_0^\infty k'(t)\,dt=1`。

{docstring AnalyticNumberTheory.AnalyticTools.Summation.quadraticHarmonicProfile_integrable_moments}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.integral_deriv_quadraticHarmonicProfile}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.integral_quadraticHarmonicProfile_mass}

# 一次调和平滑在实数端点的余项
%%%
tag := "linear-harmonic-profile-at-real-cutoffs"
file := "linear-harmonic-profile-at-real-cutoffs"
%%%

记 $`L(y)=\sum_{n\le y}(1-n/y)/n`，则 $`L(y)=H_{\lfloor y\rfloor}-\lfloor y\rfloor/y`。令 $`k_1(y)=y(L(y)-\log y-\gamma+1)`，可得 $`|k_1(y)-1/2|\le 2/y`。一次权在整数端点有折角，其右导数由包含该端点的调和数给出。

{docstring AnalyticNumberTheory.AnalyticTools.Summation.linearHarmonicSum}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.linearHarmonicSum_eq}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.linearHarmonicProfile}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.linearHarmonicProfile_eq_quadratic}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.abs_linearHarmonicProfile_sub_half}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.linearHarmonicProfile_of_lt_one}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.hasDerivWithinAt_linearHarmonicProfile_right}

# 任意核质量下的对数主项
%%%
tag := "smoothing-with-arbitrary-kernel-mass"
file := "smoothing-with-arbitrary-kernel-mass"
%%%

若 $`W(v)=\log v+C+O(v^{-\delta})`，把它同核 $`D` 积分后，主项成为 $`(\log x+C)\int D-\int D(t)\log t\,dt`。核的总质量可以取零，这时对数主项消失。

{docstring AnalyticNumberTheory.AnalyticTools.Summation.abs_smoothed_logarithmic_mean_mass}

# 一次与二次调和平滑核之差
%%%
tag := "difference-of-linear-and-quadratic-harmonic-profiles"
file := "difference-of-linear-and-quadratic-harmonic-profiles"
%%%

记 $`F(y)=2k_1(y)-k_2(y)`。直接计算得 $`F(y)=y k_2'(y)`，故 $`|F(y)|\le2/y`。它在整数处连续。其右导数 $`D(y)=2(H_{\lfloor y\rfloor}-\log y-\gamma)-k_2'(y)` 在 $`0<y<1` 上等于 $`-\log y-\gamma-1/2`。

{docstring AnalyticNumberTheory.AnalyticTools.Summation.harmonicProfileDifference}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.harmonicProfileDifference_eq}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.abs_harmonicProfileDifference_le}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.harmonicProfileDifference_of_lt_one}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.continuousOn_harmonicProfileDifference}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.harmonicProfileDifferenceSlope}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.hasDerivWithinAt_harmonicProfileDifference}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.measurable_harmonicProfileDifferenceSlope}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.abs_harmonicProfileDifferenceSlope_le}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.harmonicProfileDifferenceSlope_of_lt_one}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.abs_harmonicProfileDifferenceSlope_le_inv}

# 有限截点的 Mellin 矩
%%%
tag := "finite-mellin-moments-of-the-harmonic-correction"
file := "finite-mellin-moments-of-the-harmonic-correction"
%%%

对每个 $`Y>0`，$`D(t)` 及 $`|\log t|\,|D(t)|` 在 $`(0,Y]` 可积。对每个 $`\delta>0`，由 $`|D(t)|\le4/t` 得到 $`\int_0^Y t^\delta|D(t)|\,dt\le4Y^\delta/\delta`。

{docstring AnalyticNumberTheory.AnalyticTools.Summation.harmonicProfileDifferenceSlope_integrable}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.harmonicProfileDifferenceSlope_power_moment}

# 平滑核之差的两个截断矩
%%%
tag := "two-truncated-moments-of-the-harmonic-correction"
file := "two-truncated-moments-of-the-harmonic-correction"
%%%

对任意 $`Y>0`，$`\int_0^Y D(t)\,dt=F(Y)` 且 $`\int_0^Y\log t\,D(t)\,dt=(\log Y)F(Y)-k_2(Y)`。第二个恒等式用到 $`F(t)/t=k_2'(t)`，因此积分常数可由原点处的极限确定。

{docstring AnalyticNumberTheory.AnalyticTools.Summation.integral_harmonicProfileDifferenceSlope}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.integral_log_mul_harmonicProfileDifferenceSlope}

# 带积分上限的对数均值转移
%%%
tag := "logarithmic-averages-with-a-kernel-cutoff"
file := "logarithmic-averages-with-a-kernel-cutoff"
%%%

把每一项的积分上限截为 $`\min(x/n,Y)`。对数主项和误差只涉及 $`(0,Y]` 上的核矩，因此可用于导数在无穷远处缺乏绝对可积性的情形。

{docstring AnalyticNumberTheory.AnalyticTools.Summation.abs_truncated_smoothed_logarithmic_mean}

# 二次调和核对数矩的有限公式
%%%
tag := "quadratic-profile-moment-at-integer-endpoints"
file := "quadratic-profile-moment-at-integer-endpoints"
%%%

对整数 $`N\ge1`，$`\int_0^N(\log t)k_2'(t)\,dt` 等于 $`(\log N)k_2(N)` 减去 $`NH_N-3N\log N+2\log(N!)+(2-\gamma)N-\tfrac12`。逐个单位区间积分时，两侧原函数在整数处的值相等。

{docstring AnalyticNumberTheory.AnalyticTools.Summation.integrableOn_log_mul_deriv_quadraticHarmonicProfile}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.integral_log_quadraticHarmonicProfile_nat}

# 二次调和核的对数矩与 Stirling 常数
%%%
tag := "log-two-pi-in-the-harmonic-profile"
file := "log-two-pi-in-the-harmonic-profile"
%%%

把调和数的 $`1/(2N)` 次项与 Stirling 公式代入有限公式。随 $`N\to\infty`，增长项抵消，得到 $`\int_0^\infty(\log t)k_2'(t)\,dt=-\log(2\pi)`。

{docstring AnalyticNumberTheory.AnalyticTools.Summation.integral_log_mul_deriv_quadraticHarmonicProfile}

# 从任意下端点开始的二倍区间
%%%
tag := "dyadic-blocks-for-a-clipped-tail"
file := "dyadic-blocks-for-a-clipped-tail"
%%%

设 $`1\le A` 且 $`X\le 2^k`。把 $`(A,X]` 与各个 $`(2^j,2^{j+1}]` 相交，每个整数恰好出现一次。对复数项逐块取范数，再用 Cauchy–Schwarz 不等式，整个尾和的范数平方至多为各块范数平方之和的 $`k` 倍。截点可以落在同一块内。

{docstring AnalyticNumberTheory.AnalyticTools.Summation.sum_Ioc_eq_dyadic_tails}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.norm_sum_Ioc_sq_le_dyadic_tails}

# 对数增长的区间质量与整轴积分
%%%
tag := "whole-line-integrals-from-logarithmic-window-means"
file := "whole-line-integrals-from-logarithmic-window-means"
%%%

设 $`f,g\ge0` 连续，且 $`g\le f`。若 $`f` 在 $`[-2^jH,2^jH]` 上的积分至多为 $`B(j+1)^k`，而在 $`|t|\ge2^jH` 时有 $`g(t)\le2^{-j} f(t)`，则 $`\int_{\mathbb R}g(t)\,dt\le C_kB`，并且绝对收敛。常数与起始高度 $`H>0` 无关。

{docstring AnalyticNumberTheory.AnalyticTools.Summation.integral_of_logarithmic_window_mean}

# 从逐段上界到任意模数区间
%%%
tag := "summing-uniform-dyadic-bounds"
file := "summing-uniform-dyadic-bounds"
%%%

设 $`1\le d\le N`。如果从 $`d` 起每一段 $`(Q,R]`（其中 $`Q\le N,\ R\le2Q`）的和都至多为 $`Z\ge0`，则 $`(d,N]` 上的总和至多为 $`2(1+\log N)Z`。将区间在二的各次幂处截开，首尾两段可以不完整。被求和的函数可以取负值。

{docstring AnalyticNumberTheory.AnalyticTools.Summation.sum_Ioc_le_of_uniform_dyadic}

# 周期阶梯函数的积分平均
%%%
tag := "periodic-step-mean"
file := "periodic-step-mean"
%%%

给定模 $`q` 的复值数组 $`F`，令 $`S(y)=F(\lfloor qy\rfloor\bmod q)`。这个函数以一为周期，在每个区间 $`[n/q,(n+1)/q)` 上取值 $`F(n)`，包括负整数 $`n` 对应的区间。

{docstring AnalyticNumberTheory.AnalyticTools.residueStep}

{docstring AnalyticNumberTheory.AnalyticTools.residueStep_periodic}

{docstring AnalyticNumberTheory.AnalyticTools.residueStep_eq_on_cell}

对连续权函数 $`g`，积分 $`\int_0^1 S(y)g(y)\,dy` 等于各个小区间上 $`g` 的积分乘以对应的数组值，再将结果相加。取 $`g=1`，各段长度都是 $`1/q`，因此 $`\int_0^1 S=q^{-1}\sum_{a\bmod q}F(a)`。

{docstring AnalyticNumberTheory.AnalyticTools.integral_residueStep_mul}

{docstring AnalyticNumberTheory.AnalyticTools.integral_residueStep}

# 阶梯函数的连续与离散 Fourier 系数
%%%
tag := "periodic-step-fourier"
file := "periodic-step-fourier"
%%%

设数组 $`F(a)` 定义在模 $`q` 的剩余类上，在每个长度为 $`1/q` 的网格区间内保持常值，得到{ref "periodic-step-mean"}[阶梯函数] $`S`。对 $`c\ne0` 逐格积分，有

$$`\int_0^1 S(y)e^{cy}\,dy=
 \frac{e^{c/q}-1}{c}\sum_{j=0}^{q-1}F(j)e^{cj/q}.`

{docstring AnalyticNumberTheory.AnalyticTools.integral_residueStep_mul_cexp}

在 $`c=-2\pi i n` 处，左侧就是区间 $`[0,1]` 上的第 $`n` 个 Fourier 系数。右侧的有限和为数组的离散 Fourier 系数 $`\widehat F(n\bmod q)`。若非零整数 $`n` 是 $`q` 的倍数，积分前的因子为零，所以这个连续 Fourier 系数也为零。

{docstring AnalyticNumberTheory.AnalyticTools.fourierCoeffOn_unit_eq_cexp}

{docstring AnalyticNumberTheory.AnalyticTools.fourierCoeffOn_residueStep}

# 周期阶梯函数在网格两侧的极限
%%%
tag := "periodic-step-limits"
file := "periodic-step-limits"
%%%

把模 $`q` 的一组高度 $`F(j)` 延拓为{ref "periodic-step-mean"}[右连续的阶梯函数]。在点 $`y` 附近，从右边接近时读到第 $`\lfloor qy\rfloor` 格的高度，从左边接近时读到第 $`\lceil qy\rceil-1` 格的高度。网格外这两个指标相同，在网格上它们相差一。

{docstring AnalyticNumberTheory.AnalyticTools.tendsto_residueStep_right}

{docstring AnalyticNumberTheory.AnalyticTools.tendsto_residueStep_left}

左右极限的算术平均给出对称取值。例如高度在 $`j/q` 处从 $`u` 跳至 $`v`，则该点的对称取值为 $`(u+v)/2`。

{docstring AnalyticNumberTheory.AnalyticTools.residueStepMidpoint}

{docstring AnalyticNumberTheory.AnalyticTools.residueStepMidpoint_eq_cells}

# 线性权与周期部分和
%%%
tag := "linear-prefix-weights"
file := "linear-prefix-weights"
%%%

权重 $`N-n` 给出了第 $`n` 项出现于多少个先前的部分和。因此任何环中的序列都满足

$$`\sum_{n=1}^{N}(N-n)f(n)=\sum_{k=0}^{N-1}\sum_{n=1}^{k}f(n).`

{docstring AnalyticNumberTheory.AnalyticTools.Summation.sum_linearWeight_eq_sum_prefix}

若 $`f` 定义在模 $`q` 的剩余类上，任意连续 $`q` 项的和都等于完整剩余系的和。当这个和为零时，自然数截点的部分和可以直接化为{ref "cyclic-prefix-fourier"}[有限循环群上的部分和]。

{docstring AnalyticNumberTheory.AnalyticTools.Summation.sum_range_eq_cyclicPrefix}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.sum_range_add_modulus}

# 区间差的重数与三角权
%%%
tag := "triangular-differences"
file := "triangular-differences"
%%%

在整数区间 $`0,\ldots,N-1` 中，正差 $`n` 恰由 $`N-n` 个有序对给出，负差 $`-n` 的重数相同。若周期权 $`f` 满足 $`f(-a)=f(a)` 与 $`f(0)=0`，则

$$`\sum_{0\le i,j<N} f(i-j)=2\sum_{n=1}^N(N-n)f(n).`

这里取差之后才归约到模 $`q` 的剩余类，因此等式也适用于 $`N>q`。

{docstring AnalyticNumberTheory.AnalyticTools.Summation.sum_interval_differences_even}

# 倍数上的区间和
%%%
tag := "interval-multiples"
file := "interval-multiples"
%%%

若 $`k>0`，开闭整数区间 $`M<n\le N` 中的 $`k` 的倍数，与 $`\lfloor M/k\rfloor<m\le\lfloor N/k\rfloor` 中的整数一一对应，映射为 $`m\mapsto km`。因此任意加法权都可这样换元，且两个端点的取整方式保留下来。

{docstring AnalyticNumberTheory.AnalyticTools.Summation.sum_Ioc_on_multiples}

取 $`M=0`，便得到从一开始的正整数和。这个形式适合把{ref "character-conductor-mobius"}[导子降阶公式]用于有截止条件的和。

{docstring AnalyticNumberTheory.AnalyticTools.Summation.sum_Icc_on_multiples}

# 用整个周期的平方和估计短部分和
%%%
tag := "residue-prefix-energy"
file := "residue-prefix-energy"
%%%

给定模 $`q` 的复数组 $`F`，若 $`r\le q`，前 $`r` 个自然数落在互异剩余类中。由 Cauchy–Schwarz 不等式，

$$`\left|\sum_{n=0}^{r-1}F(n)\right|\le \sqrt r\left(\sum_{a\bmod q}|F(a)|^2\right)^{1/2}.`

证明只需在首个区间上使用 Cauchy–Schwarz，再将非负平方和补充至整个周期。

{docstring AnalyticNumberTheory.AnalyticTools.norm_sum_residue_prefix_le_sqrt_energy}

# 非负周期权的区间和
%%%
tag := "periodic-interval-mass"
file := "periodic-interval-mass"
%%%

设 $`F` 是模 $`q` 的周期权。在任意起点之后取 $`kq` 个连续整数，每个剩余类恰好出现 $`k` 次。这给出任意加法交换幺半群值权的完整周期求和公式。

{docstring sum_Ioc_full_periods}

若 $`F(a)\ge0` 且 $`N\ge1`，可把长度 $`N` 的区间向右补足到 $`kq`，其中 $`k=1+\lfloor(N-1)/q\rfloor=\lceil N/q\rceil`。补入的项均非负，因此区间和至多为一个周期总量的 $`k` 倍。$`N=0` 时左端是空和。

{docstring sum_Ioc_le_full_periods}

# 按剩余类重组双向级数
%%%
tag := "bilateral-residue-series"
file := "bilateral-residue-series"
%%%

给定正整数 $`q`，每个整数都唯一写成 $`a+qn`，其中 $`0\le a<q`，$`n\in\mathbb Z`。若各条等差数列上的子级数无条件收敛，就能把它们的和相加，得到原双向级数的和。这个重组定理也适用于取值在拓扑交换加法幺半群中的函数。

{docstring hasSum_int_of_residue_classes}

# 指数接近一的有限幂和
%%%
tag := "finite-power-sum-majorants"
file := "finite-power-sum-majorants"
%%%

对 $`x\ge1`、$`\sigma\ge0`、$`\sigma\ne1`，递减幂函数的积分给出
$`\sum_{n\le x}n^{-\sigma}\le 1+(x^{1-\sigma}-1)/(1-\sigma)`。
当 $`\sigma` 趋于一时，分子分母同时趋于零，商趋于 $`\log x`。
若估计需要跨过一，可把每一项写成 $`n^{1-\sigma}/n`，得到在所有实指数上都成立的上界
$`x^{\max(1-\sigma,0)}(1+\log x)`。

{docstring AnalyticNumberTheory.AnalyticTools.Summation.sum_rpow_neg_le_one_add_power_integral}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.sum_rpow_neg_le_max_power_log}

# 用 Abel 分部求和除去对数权
%%%
tag := "removing-a-logarithmic-weight"
file := "removing-a-logarithmic-weight"
%%%

对定义在 $`[2,x]` 上的函数 $`F`，考虑

$$`\frac{F(x)}{\log x}+\int_2^x\frac{F(t)}{t\log^2t}\,dt.`

若 $`F` 和 $`G` 在整个区间相差至多 $`E`，这两个表达式相差至多 $`E/\log 2`。这是因为正积分核的总质量恰为 $`1/\log2-1/\log x`。当 $`F` 有连续导数时，分部积分把它写成 $`F(2)/\log2+\int_2^x F'(t)/\log t\,dt`。

{docstring AnalyticNumberTheory.AnalyticTools.Summation.logarithmicAbelTransform}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.abs_logarithmicAbelTransform_sub_le}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.logarithmicAbelTransform_of_hasDerivAt}

# 倒数权部分和的极限与余项
%%%
tag := "reciprocal-mean"
file := "reciprocal-mean"
%%%

设 $`A(x)=\sum_{1\le n\le x}c(n)`，$`S(x)=\sum_{1\le n\le x}c(n)/n`，其中 $`c(n)` 为实数。任取 $`0<a\le b`，Abel 分部求和给出

$$`S(b)-S(a)=\frac{A(b)}b-\frac{A(a)}a+\int_a^b\frac{A(t)}{t^2}\,dt.`

{docstring partialSum_div_sub_eq_integral}

若从 $`X>1` 起有 $`|A(t)|\le Kt/\log^2t`，则 $`A(t)/t^2` 在 $`(X,\infty)` 上绝对可积。取 $`M=S(X)-A(X)/X+\int_X^\infty A(t)t^{-2}\,dt`，对 $`x\ge X` 有

$$`|S(x)-M|\le\frac{K}{\log^2x}+\frac{K}{\log x}.`

第一项来自有限截点，第二项是对 $`K/(t\log^2t)` 从 $`x` 积分到无穷得到的。这一结论适用于带正负号的系数。

{docstring exists_partialSum_div_sub_le_of_log_sq}

{docstring exists_partialSum_div_sub_isBigO_inv_log}

# 调和和的半整数端点界
%%%
tag := "harmonic-midpoint-bound"
file := "harmonic-midpoint-bound"
%%%

{index}[调和和]在以正整数 $`j` 为中点、长度为一的区间上，$`1/t` 的积分严格大于中点值 $`1/j`。两端的对数相减，便有

$$`\frac1j<\log(2j+1)-\log(2j-1).`

取 $`j=1,\ldots,m` 并求和，中间项完全抵消，故对每个 $`m\ge1`，

$$`\sum_{j=1}^m\frac1j<\log(2m+1).`

Lean 证明使用 $`2u/(u+2)<\log(1+u)`，取 $`u=2/(2j-1)`，直接得到同一个逐项严格不等式。

{docstring inv_succ_lt_log_odd_sub}

{docstring sum_Icc_inv_lt_log_two_mul_add_one}
