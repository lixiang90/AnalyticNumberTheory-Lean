import AnalyticNumberTheory.RiemannZeta.MoebiusBoundary
import AnalyticNumberTheory.DirichletSeries.RamachandraPolarDecay
import AnalyticNumberTheory.DirichletSeries.Ramachandra
import AnalyticNumberTheory.DirichletSeries.EulerProduct
import AnalyticNumberTheory.DirichletSeries.LocalEulerZeros
import AnalyticNumberTheory.DirichletLFunctions.PrimeEulerRemainders
import AnalyticNumberTheory.PrimeDistribution.BoundaryEulerProducts
import AnalyticNumberTheory.DirichletSeries.FrequencyUniqueness
import AnalyticNumberTheory.DirichletSeries.SpectrumUniqueness
import AnalyticNumberTheory.DirichletSeries.SpectrumEquivalence
import AnalyticNumberTheory.DirichletSeries.FrequencyDensity
import AnalyticNumberTheory.DirichletSeries.AbscissaExamples
import AnalyticNumberTheory.DirichletSeries.OrdinaryCahen
import AnalyticNumberTheory.DirichletSeries.OrdinaryCoefficientNorms
import AnalyticNumberTheory.DirichletSeries.CahenPrefixes
import AnalyticNumberTheory.DirichletSeries.CahenTails
import AnalyticNumberTheory.DirichletSeries.FrequencyMeanValues
import AnalyticNumberTheory.DirichletSeries.FrequencyVerticalOrder
import AnalyticNumberTheory.DirichletSeries.VerticalPowerComparison
import AnalyticNumberTheory.DirichletSeries.StripOrderConvexity
import AnalyticNumberTheory.DirichletSeries.PolynomialDerivatives
import AnalyticNumberTheory.DirichletSeries.EventualLandau
import AnalyticNumberTheory.DirichletSeries.OrdinaryAbel
import AnalyticNumberTheory.DirichletSeries.BoundarySectors
import AnalyticNumberTheory.DirichletSeries.IntegerZetaEulerProducts
import AnalyticNumberTheory.DirichletSeries.HarmonicConvolutionRemainders
import AnalyticNumberTheory.DirichletSeries.EulerLogMoment
import AnalyticNumberTheory.DirichletSeries.UnitCircleTwists
import AnalyticNumberTheory.DirichletSeries.Polylogarithm
import AnalyticNumberTheory.DirichletSeries.PolylogKernel
import AnalyticNumberTheory.DirichletSeries.PolylogMellin
import AnalyticNumberTheory.DirichletSeries.PolylogHankel
import AnalyticNumberTheory.DirichletSeries.PolylogContinuation
import AnalyticNumberTheory.DirichletSeries.PolylogMellinParameter
import AnalyticNumberTheory.DirichletSeries.PolylogHankelParameter
import AnalyticNumberTheory.DirichletSeries.PolylogSlitPlane
import AnalyticNumberTheory.AnalyticTools.SeparatedFrequencyIntegral
import AnalyticNumberTheory.AnalyticTools.WeightedExponentialIntegrals
import AnalyticNumberTheory.DirichletSeries.SignedOrderComparison
import AnalyticNumberTheory.DirichletSeries.SignedOrderExamples
import AnalyticNumberTheory.DirichletSeries.FrequencyRemainder
import AnalyticNumberTheory.DirichletSeries.AbelMellin
import AnalyticNumberTheory.DirichletSeries.ExponentialRegion
import AnalyticNumberTheory.DirichletSeries.OrdinaryRegion
import AnalyticNumberTheory.DirichletSeries.AbscissaCriteria
import AnalyticNumberTheory.DirichletSeries.AbsoluteHalfPlane
import AnalyticNumberTheory.DirichletSeries.Kronecker
import AnalyticNumberTheory.DirichletSeries.OrdinaryKronecker
import AnalyticNumberTheory.DirichletSeries.ShiftedLogarithmic
import AnalyticNumberTheory.DirichletSeries.HurwitzConvergence
import AnalyticNumberTheory.DirichletSeries.DensitySharpness
import AnalyticNumberTheory.DirichletSeries.AlternatingAmplitude
import AnalyticNumberTheory.DirichletSeries.DoubleLogarithmic
import AnalyticNumberTheory.DirichletSeries.DoubleLogAlternating
import AnalyticNumberTheory.DirichletSeries.FactorialAbscissae
import AnalyticNumberTheory.DirichletSeries.MoebiusInverse
import AnalyticNumberTheory.DirichletSeries.LocalAbsoluteConvergence
import AnalyticNumberTheory.DirichletSeries.PrimeAbscissa
import AnalyticNumberTheory.DirichletSeries.PrimePowerIndicator
import AnalyticNumberTheory.DirichletSeries.FiniteProducts
import AnalyticNumberTheory.DirichletSeries.CoefficientChanges
import AnalyticNumberTheory.DirichletSeries.FrequencyRayBounds
import AnalyticNumberTheory.DirichletSeries.FrequencyRayIntegral
import AnalyticNumberTheory.DirichletSeries.FrequencyInvariance
import AnalyticNumberTheory.DirichletSeries.OrdinaryCalculus
import AnalyticNumberTheory.DirichletSeries.PrimePowerConvergence
import AnalyticNumberTheory.DirichletSeries.GeometricEulerFactors
import AnalyticNumberTheory.DirichletSeries.EulerLogarithm
import AnalyticNumberTheory.DirichletSeries.NormalizedEulerLog
import AnalyticNumberTheory.DirichletSeries.EulerLogConvergence
import AnalyticNumberTheory.DirichletSeries.UniformEulerProducts
import AnalyticNumberTheory.DirichletSeries.EulerProductTruncation
import AnalyticNumberTheory.DirichletSeries.ReciprocalEulerProducts
import AnalyticNumberTheory.DirichletSeries.TwistZeros
import AnalyticNumberTheory.DirichletSeries.DivisorPowers
import AnalyticNumberTheory.DirichletSeries.GeneralizedMangoldtSeries
import AnalyticNumberTheory.DirichletSeries.PowerDilation
import AnalyticNumberTheory.DirichletSeries.PrimeDivisorSums
import AnalyticNumberTheory.DirichletSeries.PowerFreeSeries
import AnalyticNumberTheory.DirichletSeries.DirichletBeta
import AnalyticNumberTheory.DirichletSeries.MeanObstruction
import AnalyticNumberTheory.DirichletSeries.TwoSquaresSeries
import AnalyticNumberTheory.DirichletSeries.OrderedEulerPowers
import AnalyticNumberTheory.DirichletSeries.QuotientEulerFactors
import AnalyticNumberTheory.DirichletSeries.EulerInversion
import VersoManual

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open AnalyticNumberTheory.DirichletSeries

#doc (Manual) "Dirichlet 级数与 Euler 乘积" =>
%%%
tag := "euler-products"
file := "euler-products"
%%%

{index}[Euler 乘积]在 $`\operatorname{Re}(s)>1` 内，$`\sum_{n\ge 1}n^{-s}` 绝对收敛。每个素数 $`p` 提供一个几何级数，展开有限多个这样的因子时，唯一分解保证每个由这些素数构成的正整数恰好出现一次。让素数集合增大，便得到

$$`\zeta(s)=\prod_p(1-p^{-s})^{-1}.`

{docstring AnalyticNumberTheory.DirichletSeries.riemannZeta_eulerProduct_hasProd}

对 Euler 乘积作对数求导，素数 $`p` 的局部因子给出 $`(\log p)p^{-s}/(1-p^{-s})`。再展开分母，可以读出每个素数幂的权重 $`\log p`。这正是{ref "prime-counting"}[素数计数]中使用的 von Mangoldt 权重。

{docstring riemannZeta_neg_logDeriv_eq_tsum_primes}

# 多重对数在单位圆盘内的级数
%%%
tag := "polylogarithm-series-on-the-open-unit-disk"
file := "polylogarithm-series-on-the-open-unit-disk"
%%%

多重对数的幂级数为 $`\operatorname{Li}_s(z)=\sum_{n=1}^{\infty}z^n n^{-s}`。任取 $`0\le r<1` 和实数 $`A`，当 $`|z|\le r` 且 $`\Re s\ge-A` 时，各项都有共同的可求和上界 $`n^k r^n`，其中 $`k` 是任一不小于 $`A` 的非负整数。因此级数绝对一致收敛，对 $`s` 是整函数，对 $`z` 在开单位圆盘全纯。逐项求导得 $`z\partial_z\operatorname{Li}_s(z)=\operatorname{Li}_{s-1}(z)`。权为零和一时分别得到 $`z/(1-z)` 和 $`-\log(1-z)`。

{docstring AnalyticNumberTheory.DirichletSeries.polylogTerm}

{docstring AnalyticNumberTheory.DirichletSeries.polylogarithm}

{docstring AnalyticNumberTheory.DirichletSeries.polylog_uniform_majorant}

{docstring AnalyticNumberTheory.DirichletSeries.summable_norm_polylogTerm}

{docstring AnalyticNumberTheory.DirichletSeries.tendstoUniformlyOn_polylogarithm}

{docstring AnalyticNumberTheory.DirichletSeries.differentiable_polylogarithm_weight}

{docstring AnalyticNumberTheory.DirichletSeries.differentiableAt_polylogarithm_argument}

{docstring AnalyticNumberTheory.DirichletSeries.polylogarithm_weight_sub_one}

{docstring AnalyticNumberTheory.DirichletSeries.polylogarithm_zero_weight}

{docstring AnalyticNumberTheory.DirichletSeries.polylogarithm_one_weight}

# 多重对数的割平面与几何核
%%%
tag := "the-slit-plane-and-the-polylogarithm-kernel"
file := "the-slit-plane-and-the-polylogarithm-kernel"
%%%

从复平面中割去实射线 $`[1,\infty)`，所得开集包含单位圆盘，可沿线段缩到原点。对割平面上的 $`z`，几何核 $`K(z,t)=ze^{-t}/(1-ze^{-t})` 在积分路径 $`t\ge0` 上全纯于积分变量的邻域。由于 $`1-zu` 在紧区间 $`0\le u\le1` 上与零有正距离，存在 $`C_z` 使 $`|K(z,t)|\le C_z e^{-t}`。所以当 $`\Re s>0` 时，其 Mellin 变换绝对收敛且全纯。

{docstring AnalyticNumberTheory.DirichletSeries.polylogSlitPlane}

{docstring AnalyticNumberTheory.DirichletSeries.isOpen_polylogSlitPlane}

{docstring AnalyticNumberTheory.DirichletSeries.mem_polylogSlitPlane_of_norm_lt_one}

{docstring AnalyticNumberTheory.DirichletSeries.isPreconnected_polylogSlitPlane}

{docstring AnalyticNumberTheory.DirichletSeries.polylogMellinKernel}

{docstring AnalyticNumberTheory.DirichletSeries.exists_polylog_denominator_lower_bound}

{docstring AnalyticNumberTheory.DirichletSeries.exists_polylog_kernel_decay}

{docstring AnalyticNumberTheory.DirichletSeries.differentiableAt_polylogMellinKernel_real}

{docstring AnalyticNumberTheory.DirichletSeries.polylogMellinKernel_isBigO_atTop}

{docstring AnalyticNumberTheory.DirichletSeries.polylogMellinKernel_properties}

# 多重对数的 Mellin 积分
%%%
tag := "mellin-integral-of-the-polylogarithm"
file := "mellin-integral-of-the-polylogarithm"
%%%

对 $`|z|<1` 和 $`\Re s>0`，几何核给出 $`\Gamma(s)\operatorname{Li}_s(z)=\int_0^\infty t^{s-1}ze^{-t}/(1-ze^{-t})\,dt`。对每个 $`t>0`，几何核的指数级数在 $`|z|=1` 时仍绝对收敛。交换积分与求和时，用圆盘内多重对数各项的绝对收敛控制积分之和。

{docstring AnalyticNumberTheory.DirichletSeries.hasSum_polylogMellinKernel}

{docstring AnalyticNumberTheory.DirichletSeries.polylogarithm_mellin}

# 多重对数的 Hankel 积分与半径无关性
%%%
tag := "polylogarithm-hankel-contour"
file := "polylogarithm-hankel-contour"
%%%

对 $`z\in\mathbb C\setminus[1,\infty)`，在原点附近选一个闭圆盘，使 $`1-z e^{-w}` 在其上处处非零。正半平面上的 Mellin 公式表明，两种合适半径给出相同的归一化 Hankel 积分。因为两个积分都是 $`s` 的整函数，等式延伸到所有权。

{docstring AnalyticNumberTheory.DirichletSeries.PolylogHankelRadius}

{docstring AnalyticNumberTheory.DirichletSeries.exists_polylogHankelRadius}

{docstring AnalyticNumberTheory.DirichletSeries.differentiable_polylogHankel_fixed}

{docstring AnalyticNumberTheory.DirichletSeries.polylogHankel_fixed_eq_mellin}

{docstring AnalyticNumberTheory.DirichletSeries.polylogHankel_radius_independent}

{docstring AnalyticNumberTheory.DirichletSeries.polylogHankel}

{docstring AnalyticNumberTheory.DirichletSeries.polylogHankel_eq_of_radius}

{docstring AnalyticNumberTheory.DirichletSeries.differentiable_polylogHankel_weight}

# 割平面上多重对数的整权延拓
%%%
tag := "entire-weight-polylogarithm"
file := "entire-weight-polylogarithm"
%%%

固定 $`z\in\mathbb C\setminus[1,\infty)`。在 $`\Re s>0` 上将 Mellin 积分除以 $`\Gamma(s)`，在 $`\Re s<1` 上将归一化 Hankel 积分乘以 $`\Gamma(1-s)`。反射公式使这两种表示在 $`0<\Re s<1` 上相合，得到整函数 $`s\mapsto\operatorname{Li}_s(z)`。它在单位圆盘内恢复定义级数。归一化围道积分等于 $`\operatorname{Li}_s(z)/\Gamma(1-s)`，因而在每个正整数权处为零。

{docstring AnalyticNumberTheory.DirichletSeries.polylogContinuation}

{docstring AnalyticNumberTheory.DirichletSeries.polylogContinuation_eq_mellin}

{docstring AnalyticNumberTheory.DirichletSeries.polylogContinuation_eq_hankel}

{docstring AnalyticNumberTheory.DirichletSeries.differentiable_polylogContinuation_weight}

{docstring AnalyticNumberTheory.DirichletSeries.polylogContinuation_eq_series}

{docstring AnalyticNumberTheory.DirichletSeries.polylogHankel_eq_div_gamma}

{docstring AnalyticNumberTheory.DirichletSeries.polylogHankel_positive_integer}

# 多重对数的 Mellin 积分对变量求导
%%%
tag := "polylogarithm-mellin-argument"
file := "polylogarithm-mellin-argument"
%%%

在 $`\Re s>0` 上，多重对数的整条正轴 Mellin 积分关于 $`z` 全纯。若积分从正数 $`r` 开始，原点附近的可积性限制随之消失，尾积分在任意复权下都关于 $`z` 全纯。

{docstring AnalyticNumberTheory.DirichletSeries.differentiableAt_polylogMellin_argument}

{docstring AnalyticNumberTheory.DirichletSeries.differentiableAt_polylogMellinTail_argument}

# 围道半径的局部稳定性与参数求导
%%%
tag := "polylogarithm-hankel-argument"
file := "polylogarithm-hankel-argument"
%%%

当 $`z` 在割平面内变动时，可在它的一个邻域里固定同一个积分圆。紧圆盘上 $`|1-z e^{-w}|` 的正下界保证圆弧积分可逐参数求导。合并圆弧与正实轴尾积分得到 $`z\mapsto I(s,z)` 在割平面上的全纯性。

{docstring AnalyticNumberTheory.DirichletSeries.eventually_polylogHankelRadius}

{docstring AnalyticNumberTheory.DirichletSeries.differentiableAt_polylogHankel_argument}

# 割平面上的 Euler 微分关系与零权、一权
%%%
tag := "polylogarithm-euler-derivative"
file := "polylogarithm-euler-derivative"
%%%

对任意复权 $`s`，函数 $`z\mapsto\operatorname{Li}_s(z)` 在割平面上全纯。单位圆盘上的逐项求导公式因此延拓为 $`z\,\frac{d}{dz}\operatorname{Li}_s(z)=\operatorname{Li}_{s-1}(z)`。特别地，$`\operatorname{Li}_0(z)=z/(1-z)`，而 $`\operatorname{Li}_1(z)=-\log(1-z)` 取主值分支。

{docstring AnalyticNumberTheory.DirichletSeries.differentiableOn_polylogContinuation_argument}

{docstring AnalyticNumberTheory.DirichletSeries.polylogContinuation_weight_sub_one}

{docstring AnalyticNumberTheory.DirichletSeries.polylogContinuation_zero_weight}

{docstring AnalyticNumberTheory.DirichletSeries.polylogContinuation_one_weight}

{docstring AnalyticNumberTheory.DirichletSeries.polylogHankel_zero_weight}

# 单位圆扭曲级数的两个收敛横标
%%%
tag := "two-abscissae-for-unit-circle-twists"
file := "two-abscissae-for-unit-circle-twists"
%%%

取 $`|q|=1` 且 $`q\ne1`。系数 $`q^n` 的任一连续区段之和的模至多为 $`2/|q-1|`。Abel 求和给出的尾界为 $`\frac{2}{|q-1|}\frac{|s|}{\sigma}(M+1)^{-\sigma}`，其中 $`\sigma=\Re s>0`。按正整数顺序求和的收敛横标恰为零。在 $`\sigma\le0` 时通项的模不能趋于零。取绝对值后系数的模恒等于一，因此绝对收敛恰在 $`\sigma>1`。

{docstring AnalyticNumberTheory.DirichletSeries.norm_unitTwist_partialSum_sub_le}

{docstring AnalyticNumberTheory.DirichletSeries.dirichletConvergesAt_unitTwist_iff}

{docstring AnalyticNumberTheory.DirichletSeries.abscissaOfConvergence_unitTwist}

{docstring AnalyticNumberTheory.DirichletSeries.LSeriesSummable_unitTwist_iff}

{docstring AnalyticNumberTheory.DirichletSeries.norm_unitTwist_sum_sub_partialSum_le}

# ζ 函数在整数点的实 Euler 乘积
%%%
tag := "real-euler-products-at-integer-arguments"
file := "real-euler-products-at-integer-arguments"
%%%

对整数 $`k>1`，绝对收敛的实级数 $`\sum_{n\ge1}n^{-k}` 等于 $`\zeta(k)` 的实部，也等于素数乘积 $`\prod_p(1-p^{-k})^{-1}`。首项即给出下界 $`1`，因此在比较 Euler 乘积时可以用这些值作分母。

{docstring AnalyticNumberTheory.DirichletSeries.hasProd_inv_prime_powers}

{docstring AnalyticNumberTheory.DirichletSeries.hasSum_real_zeta_nat}

{docstring AnalyticNumberTheory.DirichletSeries.one_le_real_zeta_nat}

{docstring AnalyticNumberTheory.DirichletSeries.hasProd_real_zeta_nat}

# 调和卷积平均的幂次余项
%%%
tag := "power-savings-in-harmonic-divisor-means"
file := "power-savings-in-harmonic-divisor-means"
%%%

把主项与常数逐项减去后，剩下的是 $`H_{\lfloor x/d\rfloor}-\log(x/d)-\gamma` 与系数的卷积。取 $`0<\delta\le1`。只要 $`\sum_d|g(d)|d^\delta` 收敛，所有实数截点 $`x>0` 的余项就有同一个 $`O(x^{-\delta})` 上界。

{docstring AnalyticNumberTheory.DirichletSeries.harmonic_remainder_le_rpow}

{docstring AnalyticNumberTheory.DirichletSeries.harmonic_convolution_remainder}

{docstring AnalyticNumberTheory.DirichletSeries.abs_harmonic_convolution_remainder}

# Euler 乘积的归一化对数矩
%%%
tag := "normalized-logarithmic-moment-of-an-euler-product"
file := "normalized-logarithmic-moment-of-an-euler-product"
%%%

设乘法函数 $`f` 的总质量 $`A=\sum_n f(n)` 非零，且 $`f(n)` 和 $`f(n)\log n` 都绝对可和。若每个素数处的质量为 $`a_p`，对数矩为 $`a_pb_p`，则 $`\sum_p b_p=A^{-1}\sum_n f(n)\log n`。证明把两种系数组成 $`f(n)(1+\varepsilon\log n)`，在 $`\varepsilon^2=0` 的代数中取 Euler 乘积。

{docstring AnalyticNumberTheory.DirichletSeries.hasSum_normalized_euler_log_moment}

{docstring AnalyticNumberTheory.DirichletSeries.hasSum_euler_log_moment}

# 素数 Euler 因子的对数余项
%%%
tag := "prime-euler-log-remainders"
file := "prime-euler-log-remainders"
%%%

设 $`\chi` 是 Dirichlet 特征，$`\Re s\ge1`。对每个素数 $`p` 记 $`z_p=\chi(p)p^{-s}`。由于 $`|z_p|\le 1/p\le 1/2`，点 $`1-z_p` 始终位于右半平面，主值对数在这里连续。取

$$`R_p(s)=-\log(1-z_p)-z_p.`

对数的 Taylor 余项给出 $`|R_p(s)|\le |z_p|^2\le p^{-2}`。因此 $`\sum_p R_p(s)` 在整个闭半平面绝对且一致收敛，是连续函数。这个估计与特征是否为主特征无关。

{docstring AnalyticNumberTheory.DirichletLFunctions.norm_primeEulerTerm_le_inv}

{docstring AnalyticNumberTheory.DirichletLFunctions.norm_primeEulerLogRemainder_le}

{docstring AnalyticNumberTheory.DirichletLFunctions.tendstoUniformlyOn_primeEulerLogRemainder}

{docstring AnalyticNumberTheory.DirichletLFunctions.continuousOn_tsum_primeEulerLogRemainder}

对有限个素数，线性项与余项相加后取指数，就精确恢复各 Euler 因子的乘积。

{docstring AnalyticNumberTheory.DirichletLFunctions.exp_primeSum_add_logRemainder}

# Dirichlet 卷积与有限乘积
%%%
tag := "finite-dirichlet-products"
file := "finite-dirichlet-products"
%%%

将算术函数相乘时使用 Dirichlet 卷积 $`(f*g)(n)=\sum_{d\mid n} f(d)g(n/d)`。若各个级数 $`D_{f_i}(s)` 在同一点绝对收敛，则卷积的级数在该点也绝对收敛，且
$$`D_{f_1*\cdots*f_k}(s)=\prod_{i=1}^k D_{f_i}(s).`
两个因子的证明把绝对收敛的双重和按 $`mn` 重新分组，再对有限指标集归纳。空乘积的系数是卷积单位元 $`\delta_1`，其级数恒等于 $`1`。

{docstring AnalyticNumberTheory.DirichletSeries.LSeries_convolution_eq}

{docstring AnalyticNumberTheory.DirichletSeries.LSeriesSummable_one}

{docstring AnalyticNumberTheory.DirichletSeries.LSeriesSummable_prod}

{docstring AnalyticNumberTheory.DirichletSeries.LSeries_prod}

# 卷积幂与卷积逆
%%%
tag := "dirichlet-convolution-powers-and-inverses"
file := "dirichlet-convolution-powers-and-inverses"
%%%

把同一算术函数 $`f` 卷积 $`k` 次，得到 $`f^{*k}`。在 $`D_f` 绝对收敛处，有 $`D_{f^{*k}}(s)=D_f(s)^k`。取 $`k=0` 时两边都等于 $`1`。

若 $`f*g=\delta_1`，且两个级数在 $`s` 处都绝对收敛，则 $`D_f(s)D_g(s)=1`，所以 $`D_f(s)` 非零，倒数就是 $`D_g(s)`。

{docstring AnalyticNumberTheory.DirichletSeries.LSeriesSummable_pow}

{docstring AnalyticNumberTheory.DirichletSeries.LSeries_pow}

{docstring AnalyticNumberTheory.DirichletSeries.LSeries_eq_inv_of_mul_eq_one}

# 从级数乘积恢复系数卷积
%%%
tag := "dirichlet-product-converse"
file := "dirichlet-product-converse"
%%%

设 $`D_{f_1},\ldots,D_{f_k},D_h` 在 $`\Re s>\sigma_0` 都绝对收敛。则
$$`\left(\forall\,\Re s>\sigma_0,\quad \prod_{i=1}^kD_{f_i}(s)=D_h(s)\right)
 \quad\Longleftrightarrow\quad f_1*\cdots*f_k=h.`
从左往右，先用有限乘积公式把左边写成一个级数，再用系数唯一性。由于算术函数在 $`0` 处按约定取零，正整数处的系数就完全确定了它。反向只用到各因子的绝对收敛。

{docstring AnalyticNumberTheory.DirichletSeries.LSeries_mul_eq_iff}

{docstring AnalyticNumberTheory.DirichletSeries.LSeries_prod_eq_iff}

# 沿采样点列识别卷积
%%%
tag := "dirichlet-product-sampling"
file := "dirichlet-product-sampling"
%%%

给定复数列 $`s_j`，仅要求 $`\Re s_j\to+\infty`。若各因子的级数与 $`D_h` 在充分大的 $`j` 处都绝对收敛，则
$$`\prod_i D_{f_i}(s_j)=D_h(s_j)`
对充分大的 $`j` 成立，就已能推出 $`\mathop{*}_i f_i=h`。例如可以只在 $`s_j=2^j+ij` 上采样。证明依次提取最小的尚未确定的正整数指标，其后各项由绝对收敛控制。

{docstring AnalyticNumberTheory.DirichletSeries.arithmeticFunction_eq_iff_on_seq}

{docstring AnalyticNumberTheory.DirichletSeries.LSeries_mul_eq_iff_on_seq}

{docstring AnalyticNumberTheory.DirichletSeries.LSeries_prod_eq_iff_on_seq}

# 完全乘性级数的整数次幂
%%%
tag := "completely-multiplicative-powers"
file := "completely-multiplicative-powers"
%%%

设 $`f(1)=1` 且 $`f(ab)=f(a)f(b)` 对所有正整数成立。在 $`D_f` 绝对收敛的每一点，都有
$$`D_f(s)^k=\sum_{n\ge1}\frac{d_k(n)f(n)}{n^s}.`
展开乘积后，每个有序分解 $`n=n_1\cdots n_k` 的权都是 $`f(n)`。反过来，若 $`k\ge1`，由 $`d_k(n)\ge1` 可从右边的绝对收敛推出原级数的绝对收敛。零次幂的系数只在 $`1` 处非零，故要单独看待。

{docstring AnalyticNumberTheory.DirichletSeries.convolutionPower_eq_orderedDivisorCount}

{docstring AnalyticNumberTheory.DirichletSeries.LSeries_orderedDivisorCount_mul}

{docstring AnalyticNumberTheory.DirichletSeries.summable_of_orderedDivisorCount_mul}

{docstring AnalyticNumberTheory.DirichletSeries.summable_orderedDivisorCount_mul_iff}

# ζ 函数与特征 L 函数的正整数次幂
%%%
tag := "zeta-character-divisor-powers"
file := "zeta-character-divisor-powers"
%%%

令系数分别为常数 $`1` 和模 $`q` 的 Dirichlet 特征 $`\chi`，其中 $`q\ge1`。在 $`\Re s>1` 内，
$$`\zeta(s)^k=\sum_{n\ge1}\frac{d_k(n)}{n^s},\qquad L(s,\chi)^k=\sum_{n\ge1}\frac{d_k(n)\chi(n)}{n^s}.`
当 $`k\ge1` 时，这个半平面恰为两个级数的绝对收敛域。第二式同样适用于主特征和非本原特征。

{docstring AnalyticNumberTheory.DirichletSeries.LSeries_orderedDivisorCount}

{docstring AnalyticNumberTheory.DirichletSeries.LSeries_card_divisors_eq}

{docstring AnalyticNumberTheory.DirichletSeries.LSeries_orderedDivisorCount_character}

{docstring AnalyticNumberTheory.DirichletSeries.summable_orderedDivisorCount_iff}

{docstring AnalyticNumberTheory.DirichletSeries.summable_orderedDivisorCount_character_iff}

# Möbius 系数与两种倒数展开
%%%
tag := "zeta-character-reciprocals"
file := "zeta-character-reciprocals"
%%%

把 $`\sum_{d\mid n}\mu(d)=[n=1]` 乘以 $`\chi(n)`，就得到 $`\mu\chi` 与 $`\chi` 互为卷积逆。因此在 $`\Re s>1` 内，
$$`\frac1{\zeta(s)}=\sum_{n\ge1}\frac{\mu(n)}{n^s},\qquad\frac1{L(s,\chi)}=\sum_{n\ge1}\frac{\mu(n)\chi(n)}{n^s}.`

{docstring AnalyticNumberTheory.DirichletSeries.LSeriesSummable_moebius_iff}

{docstring AnalyticNumberTheory.DirichletSeries.LSeries_moebius_eq_inv_riemannZeta}

{docstring AnalyticNumberTheory.DirichletSeries.LSeries_moebius_character}

# Euler 函数的 Dirichlet 级数
%%%
tag := "totient-dirichlet-series"
file := "totient-dirichlet-series"
%%%

恒等式 $`\sum_{d\mid n}\varphi(d)=n` 给出 $`\varphi(n)=\sum_{d\mid n}\mu(d)n/d`。把卷积改写为乘积便得到
$$`\sum_{n\ge1}\frac{\varphi(n)}{n^s}=\frac{\zeta(s-1)}{\zeta(s)}\qquad(\Re s>2).`
若原级数在实部 $`2` 处绝对收敛，乘上绝对收敛的 ζ 级数后将得到绝对收敛的 $`\sum n^{1-s}`，与调和级数发散矛盾。

{docstring AnalyticNumberTheory.DirichletSeries.zeta_mul_totientAF_eq_id}

{docstring AnalyticNumberTheory.DirichletSeries.LSeriesSummable_totient_iff}

{docstring AnalyticNumberTheory.DirichletSeries.LSeries_totient_eq}

# 广义 von Mangoldt 级数与 ζ 的高阶导数
%%%
tag := "generalized-mangoldt-series"
file := "generalized-mangoldt-series"
%%%

在 $`\Re s>1` 内，把 ζ 级数逐项求导 $`k` 次，再乘上 Möbius 级数，得到
$$`\sum_{n\ge1}\frac{\Lambda_k(n)}{n^s}=(-1)^k\frac{\zeta^{(k)}(s)}{\zeta(s)}.`
当 $`k=1` 时右边是 $`-\zeta'/\zeta`。若 $`\log n\ge1`，递推式和非负性给出 $`\Lambda_{k+1}(n)\ge\Lambda_k(n)`。逐阶比较可知每个正阶级数都恰在 $`\Re s>1` 绝对收敛。零阶级数恒等于 $`1`。

{docstring AnalyticNumberTheory.DirichletSeries.generalizedMangoldt_convolution}

{docstring AnalyticNumberTheory.DirichletSeries.LSeries_logPow_one}

{docstring AnalyticNumberTheory.DirichletSeries.LSeries_generalizedMangoldt}

{docstring AnalyticNumberTheory.DirichletSeries.LSeriesSummable_vonMangoldt_iff}

{docstring AnalyticNumberTheory.DirichletSeries.LSeries_vonMangoldt_eq}

{docstring AnalyticNumberTheory.DirichletSeries.summable_generalizedMangoldt_of_succ}

{docstring AnalyticNumberTheory.DirichletSeries.summable_generalizedMangoldt_iff}

# Selberg 恒等式的解析推导
%%%
tag := "selberg-logarithmic-derivatives"
file := "selberg-logarithmic-derivatives"
%%%

在 $`\zeta` 解析且非零的每一点都有
$$`\left(\frac{\zeta'}{\zeta}\right)'+\left(\frac{\zeta'}{\zeta}\right)^2=\frac{\zeta''}{\zeta}.`
在 $`\Re s>1` 内，左边第一项对 $`-\sum_n\Lambda(n)n^{-s}` 求导，得到系数 $`\Lambda(n)\log n`。第二项给出卷积 $`\Lambda*\Lambda`，而右边给出 $`\mu*(\log^2)`。由 Dirichlet 级数的唯一性，三组系数满足 Selberg 恒等式。反过来，直接对算术恒等式求和也可恢复这里的级数等式。

{docstring AnalyticNumberTheory.DirichletSeries.zeta_deriv_logDeriv_add_sq}

{docstring AnalyticNumberTheory.DirichletSeries.LSeries_selberg_identity}

{docstring AnalyticNumberTheory.DirichletSeries.LSeries_selberg_logDeriv}

# Dirichlet 级数的正整数倍换元
%%%
tag := "dirichlet-power-dilation"
file := "dirichlet-power-dilation"
%%%

对 $`k\ge1`，把第 $`m` 项的系数移到 $`m^k` 处，其余位置补零，得到序列 $`T_k f`。由 $`(m^k)^{-s}=m^{-ks}` 以及正整数上 $`m\mapsto m^k` 的单射性，
$$`D_{T_k f}(s)=D_f(ks).`
左边在 $`s` 处绝对收敛当且仅当右边在 $`ks` 处绝对收敛。取 $`k=2` 恰好恢复用自然数平方根定义的系数。

{docstring AnalyticNumberTheory.DirichletSeries.powDilate}

{docstring AnalyticNumberTheory.DirichletSeries.powDilate_pow}

{docstring AnalyticNumberTheory.DirichletSeries.powDilate_two}

{docstring AnalyticNumberTheory.DirichletSeries.term_powDilate_pow}

{docstring AnalyticNumberTheory.DirichletSeries.LSeriesSummable_powDilate_iff}

{docstring AnalyticNumberTheory.DirichletSeries.LSeries_powDilate}

# 除数和与幂次因子和的生成级数
%%%
tag := "dirichlet-power-divisor-sums"
file := "dirichlet-power-divisor-sums"
%%%

与常数列 $`1` 卷积把系数 $`f(n)` 变为 $`\sum_{d\mid n}f(d)`。如果先将系数移到 $`k` 次幂处，便得到
$$`\sum_{n\ge1}\frac1{n^s}\sum_{m^k\mid n}f(m)=\zeta(s)D_f(ks).`
这里要求 $`\Re s>1` 且 $`D_f` 在 $`ks` 处绝对收敛。换序时固定 $`m`，再写出全部倍数 $`n=m^k j`，对 $`j` 求和就产生 ζ 因子。

{docstring AnalyticNumberTheory.DirichletSeries.convolution_one_eq_divisorSum}

{docstring AnalyticNumberTheory.DirichletSeries.LSeries_divisorSum}

{docstring AnalyticNumberTheory.DirichletSeries.sum_divisors_powDilate}

{docstring AnalyticNumberTheory.DirichletSeries.LSeries_powerDivisorSum}

# 素数子级数的绝对收敛判别
%%%
tag := "prime-supported-dirichlet-series"
file := "prime-supported-dirichlet-series"
%%%

若对每个素数 $`p` 有 $`|f(p)|\ge1`，则 $`D_f(s)` 的绝对收敛必然推出 $`\Re s>1`。只须在绝对值级数中保留素数项，它们的和至少是 $`\sum_p p^{-\Re s}`。
把权函数 $`f` 在合数和 $`1` 处的值改成零，便可把普通 Dirichlet 级数与按素数求和的记号互换。特别地，素数 ζ 级数 $`P(s)=\sum_p p^{-s}` 的绝对收敛域恰是 $`\Re s>1`。

{docstring AnalyticNumberTheory.DirichletSeries.one_lt_re_of_summable_of_one_le_norm_prime}

{docstring AnalyticNumberTheory.DirichletSeries.primeRestriction}

{docstring AnalyticNumberTheory.DirichletSeries.summable_primeRestriction_iff}

{docstring AnalyticNumberTheory.DirichletSeries.LSeries_primeRestriction}

{docstring AnalyticNumberTheory.DirichletSeries.summable_prime_cpow_iff}

# 不同素因子个数的 Dirichlet 级数
%%%
tag := "distinct-prime-factors-series"
file := "distinct-prime-factors-series"
%%%

对每个正整数 $`n`，在它的素因子上求和，每个素数只取一次。若 $`\Re s>1` 且带权素数级数绝对收敛，就有
$$`\sum_{n\ge1}\frac{\sum_{p\mid n}f(p)}{n^s}=\zeta(s)\sum_p\frac{f(p)}{p^s}.`
取 $`f(p)=1` 得 $`\sum_n\omega(n)n^{-s}=\zeta(s)P(s)`。例如 $`\omega(12)=2`，右边的乘积中只有 $`2\cdot6` 和 $`3\cdot4` 两个分解贡献这一项。

{docstring AnalyticNumberTheory.DirichletSeries.LSeries_sum_primeFactors}

{docstring AnalyticNumberTheory.DirichletSeries.LSeries_omega}

{docstring AnalyticNumberTheory.DirichletSeries.LSeriesSummable_omega_iff}

# 无高次幂因子整数的 ζ 函数商
%%%
tag := "power-free-zeta-quotient"
file := "power-free-zeta-quotient"
%%%

在幂次因子和中取 $`f=\mu`，利用 $`D_\mu(ks)=1/\zeta(ks)`，得到
$$`\sum_{n\ge1}\frac{q_k(n)}{n^s}=\frac{\zeta(s)}{\zeta(ks)}\qquad(k\ge1,\ \Re s>1).`
当 $`k\ge2`，每个素数都满足 $`q_k(p)=1`，故绝对收敛域恰为上面的半平面。特别地，$`\sum_n\mu(n)^2n^{-s}=\zeta(s)/\zeta(2s)`。当 $`k=1`，原级数只有一项，在整个复平面上恒等于 $`1`。

{docstring AnalyticNumberTheory.DirichletSeries.LSeries_powerFreeIndicator_one}

{docstring AnalyticNumberTheory.DirichletSeries.LSeries_powerFreeIndicator}

{docstring AnalyticNumberTheory.DirichletSeries.LSeriesSummable_powerFreeIndicator_iff}

{docstring AnalyticNumberTheory.DirichletSeries.LSeries_moebius_sq}

# 模四特征与 Dirichlet β 函数
%%%
tag := "dirichlet-beta-character"
file := "dirichlet-beta-character"
%%%

模 $`4` 的非主特征 $`\chi_4` 在偶数上取零，在奇数 $`2m+1` 上取 $`(-1)^m`。定义 $`\beta(s)=L(s,\chi_4)`，并记其前 $`N` 个奇数项之和为
$$`B_N(s)=\sum_{0\le m<N}\frac{(-1)^m}{(2m+1)^s}.`
截到正整数 $`M` 的特征级数精确等于 $`B_{\lfloor(M+1)/2\rfloor}(s)`。因此从特征级数转到交错展开时，只要删掉偶数位置的零项。

{docstring AnalyticNumberTheory.DirichletSeries.betaCharacter}

{docstring AnalyticNumberTheory.DirichletSeries.betaCharacter_apply}

{docstring AnalyticNumberTheory.DirichletSeries.betaCharacter_even}

{docstring AnalyticNumberTheory.DirichletSeries.betaCharacter_odd}

{docstring AnalyticNumberTheory.DirichletSeries.betaCharacter_ne_one}

{docstring AnalyticNumberTheory.DirichletSeries.dirichletBeta}

{docstring AnalyticNumberTheory.DirichletSeries.betaPartialSum}

{docstring AnalyticNumberTheory.DirichletSeries.dirichletPartialSum_beta_even}

{docstring AnalyticNumberTheory.DirichletSeries.dirichletPartialSum_beta}

# β 函数交错级数的两个收敛域
%%%
tag := "dirichlet-beta-convergence"
file := "dirichlet-beta-convergence"
%%%

由于 $`\chi_4` 是非主特征，它的部分和有界，故
$$`\beta(s)=1-\frac1{3^s}+\frac1{5^s}-\frac1{7^s}+\cdots\qquad(\Re s>0).`
当 $`\Re s\le0` 时奇数项的模不趋于零。取绝对值后，得到奇数上的 $`p` 级数，恰在 $`\Re s>1` 收敛。这就把条件收敛的范围确定为 $`0<\Re s\le1`。

{docstring AnalyticNumberTheory.DirichletSeries.tendsto_betaPartialSum}

{docstring AnalyticNumberTheory.DirichletSeries.betaPartialSum_converges_iff}

{docstring AnalyticNumberTheory.DirichletSeries.summable_beta_iff}

# 系数的非零平均值排除边界收敛
%%%
tag := "nonzero-mean-convergence"
file := "nonzero-mean-convergence"
%%%

设 $`A(x)=\sum_{1\le n\le x}a(n)`，且 $`|A(x)|/x^\alpha` 趋于非零常数，其中 $`\alpha>0`。若 $`D_a` 在 $`\Re s=\alpha` 上某一点按序收敛，Kronecker 引理会给出 $`A(x)=o(x^\alpha)`，矛盾。更靠左的点也不可能收敛，因为收敛会传到右侧开半平面。
特别地，若 $`A(x)/x\to c\ne0`，则每个收敛点都必须满足 $`\Re s>1`。这里允许复系数，也允许条件收敛。

{docstring AnalyticNumberTheory.DirichletSeries.lt_re_of_tendsto_norm_coeffPartialSum_div_rpow}

{docstring AnalyticNumberTheory.DirichletSeries.one_lt_re_of_tendsto_coeffPartialSum_div}

# 两平方和表示数的 Dirichlet 级数
%%%
tag := "two-squares-dirichlet-series"
file := "two-squares-dirichlet-series"
%%%

记 $`r_2(n)` 为 $`x^2+y^2=n` 的有序整数解数，计入符号。例如 $`r_2(5)=8`，而 $`r_2(1)=4`。Jacobi 公式给出 $`r_2(n)=4\sum_{d\mid n}\chi_4(d)`。在 $`\Re s>1` 内可把这个除数和变为乘积，
$$`\sum_{n\ge1}\frac{r_2(n)}{n^s}=4\zeta(s)\beta(s).`
把前 $`\lfloor X\rfloor` 个系数相加，得到半径 $`\sqrt X` 的闭圆盘内除原点以外的格点数。由 Gauss 圆问题的初等估计，该和为 $`\pi X+O(\sqrt X)`，平均值趋于 $`\pi`。这就排除了 $`\Re s\le1` 上的所有按序收敛点。

{docstring AnalyticNumberTheory.DirichletSeries.repTwoSquares_eq_four_mul_sum_betaCharacter}

{docstring AnalyticNumberTheory.DirichletSeries.LSeries_repTwoSquares}

{docstring AnalyticNumberTheory.DirichletSeries.tendsto_repTwoSquares_mean}

{docstring AnalyticNumberTheory.DirichletSeries.dirichletConvergesAt_repTwoSquares_iff}

{docstring AnalyticNumberTheory.DirichletSeries.LSeriesSummable_repTwoSquares_iff}

# 素数幂上的绝对和
%%%
tag := "prime-power-mass"
file := "prime-power-mass"
%%%

固定 $`s=\sigma+it`，对每个素数 $`p` 记
$$`B_p(s)=\sum_{k\ge1}|f(p^k)|p^{-k\sigma}.`
这里去掉了每个 Euler 因子中重复出现的常数项。不同的二元组 $`(p,k)` 给出不同的正素数幂，因此只要原级数绝对收敛，每个局部级数都绝对收敛，且 $`\sum_p B_p(s)<\infty`。这一方向无需乘性。

{docstring AnalyticNumberTheory.DirichletSeries.primePowerMass}

{docstring AnalyticNumberTheory.DirichletSeries.summable_primePowerTerms}

{docstring AnalyticNumberTheory.DirichletSeries.summable_primePowerMass}

{docstring AnalyticNumberTheory.DirichletSeries.summable_localTerms}

# 乘性函数的素数幂判别
%%%
tag := "prime-powers-test-for-multiplicative-series"
file := "prime-powers-test-for-multiplicative-series"
%%%

若 $`f` 乘性，检查绝对收敛只需检查素数幂上的项，有
$$`\sum_{n\ge1}|f(n)|n^{-\sigma}<\infty
 \quad\Longleftrightarrow\quad\sum_p\sum_{k\ge1}|f(p^k)|p^{-k\sigma}<\infty.`
证明充分性时，对只含给定有限个素因子的整数求和。其绝对和是 $`\prod_p(1+B_p)` 的一个有限部分积，至多为 $`\exp(\sum_p B_p)`。增大素数集合就能覆盖任意有限截断。

{docstring AnalyticNumberTheory.DirichletSeries.norm_term_coprime_mul}

{docstring AnalyticNumberTheory.DirichletSeries.summable_of_primePowerTerms}

{docstring AnalyticNumberTheory.DirichletSeries.summable_iff_primePowerTerms}

{docstring AnalyticNumberTheory.DirichletSeries.summable_iff_localTerms_and_primePowerMass}

# 完全乘性函数的素数项判别
%%%
tag := "geometric-factors-prime-test"
file := "geometric-factors-prime-test"
%%%

设 $`f` 完全乘性，在固定点 $`s` 令 $`u_p=|f(p)p^{-s}|`。原级数在此绝对收敛的充要条件为
$$`\sum_p u_p<\infty,\qquad u_p<1\ \text{对每个素数 }p.`
严格不等式保证 $`B_p=u_p/(1-u_p)`。若素数项可和，则除有限个素数外 $`u_p\le1/2`，相应的 $`B_p` 至多为 $`2u_p`，可以应用素数幂判别。

{docstring AnalyticNumberTheory.DirichletSeries.summable_primeTerms}

{docstring AnalyticNumberTheory.DirichletSeries.IsCompletelyMultiplicative.term_pow}

{docstring AnalyticNumberTheory.DirichletSeries.IsCompletelyMultiplicative.primePowerMass_eq}

{docstring AnalyticNumberTheory.DirichletSeries.IsCompletelyMultiplicative.summable_iff_primeTerms_and_local}

# Möbius 扭曲与绝对收敛
%%%
tag := "moebius-twist-convergence"
file := "moebius-twist-convergence"
%%%

给定复系数 $`f(n)`，记 $`g(n)=\mu(n)f(n)`。这个逐点乘积把含有平方因子的项全部删去，其余各项的模保持不变。因此在 $`D_f(s)=\sum_{n\ge1} f(n)n^{-s}` 绝对收敛的每一点，$`D_g(s)` 也绝对收敛，并且
$$`\sigma_a(g)\le \sigma_a(f).`
这个比较对任意系数成立。即使加上完全乘性，两个横坐标也可能不同。

{docstring AnalyticNumberTheory.DirichletSeries.moebiusTwist}

{docstring AnalyticNumberTheory.DirichletSeries.norm_moebiusTwist_le}

{docstring AnalyticNumberTheory.DirichletSeries.LSeriesSummable_moebiusTwist}

{docstring AnalyticNumberTheory.DirichletSeries.abscissaOfAbsConv_moebiusTwist_le}

# 完全乘性与 Dirichlet 级数的倒数
%%%
tag := "completely-multiplicative-reciprocal"
file := "completely-multiplicative-reciprocal"
%%%

设 $`f` 完全乘性，$`f(1)=1`，并令 $`g=\mu f`。对正整数 $`n`，卷积的每一项都能提出同一个 $`f(n)`，于是
$$`(g*f)(n)=f(n)\sum_{d\mid n}\mu(d)=\mathbf 1_{\{n=1\}}.`
只要 $`D_f(s)` 绝对收敛，$`D_g(s)` 就能与它相乘，乘积等于 $`1`。特别地，$`D_f(s)\ne0`，且
$$`\frac1{D_f(s)}=\sum_{n\ge1}\frac{\mu(n)f(n)}{n^s}.`
这个论证也适用于恰好绝对收敛的边界点。

{docstring AnalyticNumberTheory.DirichletSeries.IsCompletelyMultiplicative.moebiusTwist_convolution}

{docstring AnalyticNumberTheory.DirichletSeries.IsCompletelyMultiplicative.LSeries_mul_moebiusTwist}

{docstring AnalyticNumberTheory.DirichletSeries.IsCompletelyMultiplicative.LSeries_moebiusTwist}

# 从无平方因子的项恢复绝对收敛
%%%
tag := "squarefree-and-local-convergence"
file := "squarefree-and-local-convergence"
%%%

设 $`f` 完全乘性，$`g=\mu f`，固定 $`s` 并写 $`u_p=|f(p)p^{-s}|`。有逐点判别
$$`D_f(s)\ \text{绝对收敛}\quad\Longleftrightarrow\quad D_g(s)\ \text{绝对收敛}\ \text{且对每个素数 }p,\ u_p<1.`
必要性来自每个素数幂子级数 $`\sum_{j\ge0}u_p^j`。反过来，$`D_g(s)` 的绝对收敛保证 $`\sum_p u_p<\infty`。除有限个素数外，$`u_p\le 1/2`，于是 $`u_p/(1-u_p)\le 2u_p`。其余有限个几何级数由逐个素数的严格不等式控制。

{docstring AnalyticNumberTheory.DirichletSeries.norm_term_moebiusTwist_prime}

{docstring AnalyticNumberTheory.DirichletSeries.IsCompletelyMultiplicative.norm_term_prime_lt_one}

{docstring AnalyticNumberTheory.DirichletSeries.IsCompletelyMultiplicative.summable_of_moebiusTwist}

{docstring AnalyticNumberTheory.DirichletSeries.IsCompletelyMultiplicative.summable_iff_moebiusTwist_and_local}

# 素数幂对绝对收敛横坐标的贡献
%%%
tag := "prime-power-abscissa"
file := "prime-power-abscissa"
%%%

对 $`f(p)\ne0` 的素数，几何级数 $`\sum_{j\ge0}|f(p)p^{-s}|^j` 的收敛条件是 $`\Re s>\log|f(p)|/\log p`。令
$$`b(f)=\sup_{p:\, f(p)\ne0}\frac{\log|f(p)|}{\log p},`
其中只取素数，空集的上确界为 $`-\infty`。逐点判别给出完全乘性函数的精确公式
$$`\sigma_a(f)=\max\{\sigma_a(\mu f),b(f)\}.`
因此，Möbius 扭曲保持绝对收敛横坐标的充要条件是 $`b(f)\le\sigma_a(\mu f)`。当 $`\Re s=b(f)` 时，上确界未必取到，判断每个局部因子是否收敛仍应逐一检查严格不等式。

{docstring AnalyticNumberTheory.DirichletSeries.primePowerAbscissa}

{docstring AnalyticNumberTheory.DirichletSeries.norm_term_prime_lt_one_iff}

{docstring AnalyticNumberTheory.DirichletSeries.le_primePowerAbscissa}

{docstring AnalyticNumberTheory.DirichletSeries.norm_term_prime_lt_one_of_primePowerAbscissa_lt}

{docstring AnalyticNumberTheory.DirichletSeries.IsCompletelyMultiplicative.primePowerAbscissa_le}

{docstring AnalyticNumberTheory.DirichletSeries.IsCompletelyMultiplicative.abscissaOfAbsConv_eq_max}

{docstring AnalyticNumberTheory.DirichletSeries.IsCompletelyMultiplicative.abscissaOfAbsConv_moebiusTwist_eq_iff}

# 单个素数的幂与两项 Dirichlet 多项式
%%%
tag := "prime-power-indicator"
file := "prime-power-indicator"
%%%

固定素数 $`p`，令 $`f(n)` 为集合 $`\{1,p,p^2,\ldots\}` 的示性函数。正整数的乘积为 $`p` 的幂，当且仅当两个因子都是 $`p` 的幂，所以 $`f` 完全乘性。由于 $`\mu(p^k)=0` 对所有 $`k\ge2` 成立，扭曲后得到
$$`D_{\mu f}(s)=1-p^{-s}.`
这是在整个复平面绝对收敛的 Dirichlet 多项式。

{docstring AnalyticNumberTheory.DirichletSeries.primePowerIndicator}

{docstring AnalyticNumberTheory.DirichletSeries.primePowerIndicator_pow}

{docstring AnalyticNumberTheory.DirichletSeries.mul_eq_prime_pow_iff}

{docstring AnalyticNumberTheory.DirichletSeries.isCompletelyMultiplicative_primePowerIndicator}

{docstring AnalyticNumberTheory.DirichletSeries.moebiusTwist_primePowerIndicator_eq_zero}

{docstring AnalyticNumberTheory.DirichletSeries.summable_moebiusTwist_primePowerIndicator}

{docstring AnalyticNumberTheory.DirichletSeries.LSeries_moebiusTwist_primePowerIndicator}

# Möbius 扭曲严格降低横坐标的反例
%%%
tag := "moebius-abscissa-counterexample"
file := "moebius-abscissa-counterexample"
%%%

取任意素数 $`p` 的非负整数次幂的示性函数 $`f`。原级数是几何级数
$$`D_f(s)=\sum_{k\ge0}p^{-ks}=\frac1{1-p^{-s}}\qquad(\Re s>0).`
当 $`\Re s\le0` 时，沿素数幂的项不趋于零。另一方面，$`D_{\mu f}(s)=1-p^{-s}` 处处收敛。由此
$$`\sigma_a(\mu f)=-\infty<0=\sigma_a(f).`
这里 $`f` 取值仅为 $`0` 或 $`1`。在 $`s=0` 处，扭曲后的多项式等于零，也能直接看出为何倒数公式需要原级数的收敛条件。

{docstring AnalyticNumberTheory.DirichletSeries.primePowerAbscissa_primePowerIndicator}

{docstring AnalyticNumberTheory.DirichletSeries.abscissaOfAbsConv_moebiusTwist_primePowerIndicator}

{docstring AnalyticNumberTheory.DirichletSeries.abscissaOfAbsConv_primePowerIndicator}

{docstring AnalyticNumberTheory.DirichletSeries.moebiusTwist_strict_drop}

{docstring AnalyticNumberTheory.DirichletSeries.summable_primePowerIndicator_iff}

{docstring AnalyticNumberTheory.DirichletSeries.LSeries_primePowerIndicator}

# Euler 对数的素数幂系数
%%%
tag := "euler-logarithm-coefficients"
file := "euler-logarithm-coefficients"
%%%

记 $`\Lambda` 为 von Mangoldt 函数。取系数 $`b(1)=0`，对 $`n\ge2` 取 $`b(n)=f(n)\Lambda(n)/\log n`。它只在素数幂处可能非零，且
$$`b(p^k)=\frac{f(p^k)}{k}\qquad(k\ge1).`
因此 $`|b(n)|\le |f(n)|`。在 $`D_f(s)` 绝对收敛的每一点，级数 $`G(s)=\sum_{n\ge2} b(n)n^{-s}` 也绝对收敛。

{docstring AnalyticNumberTheory.DirichletSeries.mangoldtTwist}

{docstring AnalyticNumberTheory.DirichletSeries.eulerLog}

{docstring AnalyticNumberTheory.DirichletSeries.divLog_mangoldtTwist_prime_pow}

{docstring AnalyticNumberTheory.DirichletSeries.norm_divLog_mangoldtTwist_le}

{docstring AnalyticNumberTheory.DirichletSeries.summable_eulerLog}

{docstring AnalyticNumberTheory.DirichletSeries.abscissaOfAbsConv_eulerLog_le}

{docstring AnalyticNumberTheory.DirichletSeries.abscissaOfAbsConv_mangoldtTwist_le}

# 由局部对数选取 Euler 乘积的对数
%%%
tag := "normalized-euler-logarithm"
file := "normalized-euler-logarithm"
%%%

对于完全乘性函数 $`f`，在绝对收敛处有
$$`G(s)=-\sum_p\log(1-f(p)p^{-s}),\qquad e^{G(s)}=D_f(s).`
每个局部因子中的对数取主值。得到的 $`G` 在绝对收敛开半平面上全纯。如果这个半平面非空，则当 $`\Re s\to+\infty` 时，$`G(s)\to0`，而且这一极限对 $`\Im s` 一致成立。

{docstring AnalyticNumberTheory.DirichletSeries.analyticOnNhd_eulerLog}

{docstring AnalyticNumberTheory.DirichletSeries.IsCompletelyMultiplicative.eulerLog_eq_prime_sum}

{docstring AnalyticNumberTheory.DirichletSeries.IsCompletelyMultiplicative.exp_eulerLog}

{docstring AnalyticNumberTheory.DirichletSeries.exists_re_ge_norm_eulerLog_lt}

{docstring AnalyticNumberTheory.DirichletSeries.tendsto_eulerLog_atTop}

# 归一化对数与主值对数
%%%
tag := "euler-logarithm-branch-uniqueness"
file := "euler-logarithm-branch-uniqueness"
%%%

当 $`\Re s` 充分大时，Euler 对数 $`G(s)` 的模小于 $`\pi`，所以 $`G(s)=\operatorname{Log}D_f(s)`。继续向左时，取遍绝对收敛开半平面的连续分支由实轴上的条件 $`G(x)\to0` 唯一确定。即使 $`D_f(s)` 的值越过主值对数的割线，该分支仍满足 $`G'(s)=D_f'(s)/D_f(s)`。

{docstring AnalyticNumberTheory.DirichletSeries.IsCompletelyMultiplicative.exists_eulerLog_eq_log}

{docstring AnalyticNumberTheory.DirichletSeries.IsCompletelyMultiplicative.eulerLog_unique}

{docstring AnalyticNumberTheory.DirichletSeries.IsCompletelyMultiplicative.hasDerivAt_eulerLog}

# 对数导数的水平积分
%%%
tag := "horizontal-integral-of-logarithmic-derivative"
file := "horizontal-integral-of-logarithmic-derivative"
%%%

在完全乘性级数的绝对收敛开半平面内，记 $`F=D_f`。由卷积恒等式得到
$$`-\frac{F'(s)}{F(s)}=\sum_{n\ge2}f(n)\Lambda(n)n^{-s}.`
右侧的常数项为零，沿水平射线逐项积分时，每一项除以 $`\log n`。因此
$$`\int_0^\infty -\frac{F'(s+t)}{F(s+t)}\,dt=G(s).`
这个积分绝对收敛，积分方向与右端趋于零的归一化条件共同确定符号。

{docstring AnalyticNumberTheory.DirichletSeries.IsCompletelyMultiplicative.mangoldtTwist_eq_neg_logDeriv}

{docstring AnalyticNumberTheory.DirichletSeries.IsCompletelyMultiplicative.integral_neg_logDeriv}

# von Mangoldt 权保持绝对收敛横坐标
%%%
tag := "mangoldt-twist-abscissa"
file := "mangoldt-twist-abscissa"
%%%

设 $`f` 为乘性函数。对每个正素数幂，$`\Lambda(p^k)=\log p\ge\log 2`。因此 $`D_{\Lambda f}` 的绝对收敛可以控制 $`D_f` 在所有素数幂上的绝对和，从而控制整个级数。

反过来，$`\Lambda(n)\le\log n`，且乘以对数权保持绝对收敛横坐标。因此 $`\sigma_a(\Lambda f)=\sigma_a(f)`。这一步对一般乘性函数已经成立。

{docstring AnalyticNumberTheory.DirichletSeries.norm_term_le_mangoldtTwist_prime_pow}

{docstring AnalyticNumberTheory.DirichletSeries.summable_of_mangoldtTwist}

{docstring AnalyticNumberTheory.DirichletSeries.abscissaOfAbsConv_mangoldtTwist}

# Euler 对数在边界上的绝对收敛判别
%%%
tag := "euler-logarithm-absolute-convergence"
file := "euler-logarithm-absolute-convergence"
%%%

若 $`f` 完全乘性，则在每一点，原级数与 Euler 对数的 Dirichlet 级数同时绝对收敛或同时不绝对收敛。这一结论比绝对收敛横坐标相同更强。

写 $`u_p=|f(p)p^{-s}|`。Euler 对数在 $`p^k` 处的项取模得到 $`u_p^k/k`。若这个级数绝对收敛，取 $`k=1` 得到 $`\sum_p u_p<\infty`，固定 $`p` 则得到 $`u_p<1`，因为当 $`u_p\ge1` 时局部和至少与调和级数一样大。于是素数项判别给出原级数绝对收敛。

{docstring AnalyticNumberTheory.DirichletSeries.IsCompletelyMultiplicative.norm_term_eulerLog_prime_pow}

{docstring AnalyticNumberTheory.DirichletSeries.IsCompletelyMultiplicative.norm_term_prime_lt_one_of_eulerLog}

{docstring AnalyticNumberTheory.DirichletSeries.IsCompletelyMultiplicative.summable_eulerLog_iff}

{docstring AnalyticNumberTheory.DirichletSeries.IsCompletelyMultiplicative.abscissaOfAbsConv_eulerLog}

# 局部 Euler 级数与一致控制
%%%
tag := "uniform-local-euler-series"
file := "uniform-local-euler-series"
%%%

对素数 $`p` 定义局部级数
$$`E_p(s)=\sum_{k\ge0}\frac{f(p^k)}{p^{ks}}.`
若 $`D_f` 在 $`s_0` 绝对收敛，局部级数就在整个闭半平面 $`\Re s\ge\Re s_0` 一致收敛。若再有 $`f(1)=1`，则
$$`|E_p(s)-1|\le B_p(s_0)=\sum_{k\ge1}|f(p^k)|p^{-k\Re s_0}.`
右侧关于素数可和，所以 $`\sum_p|E_p(s)-1|` 在这个半平面上一致收敛。

{docstring AnalyticNumberTheory.DirichletSeries.localEulerSeries}

{docstring AnalyticNumberTheory.DirichletSeries.hasSumUniformlyOn_localEulerSeries}

{docstring AnalyticNumberTheory.DirichletSeries.norm_localEulerSeries_sub_one_le}

{docstring AnalyticNumberTheory.DirichletSeries.summable_norm_localEulerSeries_sub_one}

{docstring AnalyticNumberTheory.DirichletSeries.hasSumUniformlyOn_norm_localEulerSeries}

# 一般 Euler 乘积的一致收敛与零点
%%%
tag := "uniform-euler-products-and-zeros"
file := "uniform-euler-products-and-zeros"
%%%

若 $`f` 乘性，且级数在 $`s_0` 绝对收敛，则
$$`D_f(s)=\prod_p E_p(s)\qquad(\Re s\ge\Re s_0),`
乘积在所示闭半平面上一致收敛，取有限素数集合的次序可以任意选择。由于各因子与 $`1` 的偏差绝对可和，乘积趋于零当且仅当某个因子本身为零。因此，当仅有乘性时，还要逐一排除局部零点，才能推出 $`D_f(s)\ne0`。

{docstring AnalyticNumberTheory.DirichletSeries.hasProdUniformlyOn_localEulerSeries}

{docstring AnalyticNumberTheory.DirichletSeries.LSeries_eq_zero_iff_localEulerSeries}

{docstring AnalyticNumberTheory.DirichletSeries.LSeries_ne_zero_iff_localEulerSeries}

# 有限 Euler 乘积的光滑数展开
%%%
tag := "finite-euler-product-smooth-sum"
file := "finite-euler-product-smooth-sum"
%%%

对乘性函数 $`f`，在绝对收敛点截断素数集合，保留每个局部因子中的所有幂次。由唯一分解，
$$`P_N(s)=\prod_{p\le N}E_p(s)=
 \sum_{\substack{m\ge1\\ p\mid m\,\Rightarrow\,p\le N}} f(m)m^{-s}.`
这里右侧的限制只涉及素因子。比如 $`N=3` 时，$`12` 和 $`27` 的项都在乘积中，而 $`5` 的项不在。

{docstring AnalyticNumberTheory.DirichletSeries.eulerProductThrough}

{docstring AnalyticNumberTheory.DirichletSeries.term_mul_of_isMultiplicative}

{docstring AnalyticNumberTheory.DirichletSeries.eulerProductThrough_eq_smoothSum}

# 两个截断误差共用一个尾和
%%%
tag := "euler-product-truncation-errors"
file := "euler-product-truncation-errors"
%%%

记 $`S_N(s)=\sum_{n\le N}f(n)n^{-s}`。超过 $`N` 的项可以分为两组。所有素因子都不超过 $`N` 的项组成 $`P_N-S_N`，其余的项组成 $`D_f-P_N`，因此
$$`|D_f(s)-P_N(s)|+|P_N(s)-S_N(s)|\le
 \sum_{n>N}|f(n)|n^{-\Re s}.`
若级数在 $`s_0` 绝对收敛，右侧可以用 $`\Re s_0` 处的尾和一致控制 $`\Re s\ge\Re s_0` 上的两个误差。

{docstring AnalyticNumberTheory.DirichletSeries.norm_eulerProductThrough_errors_le}

{docstring AnalyticNumberTheory.DirichletSeries.norm_eulerProductThrough_errors_le_of_re_le}

{docstring AnalyticNumberTheory.DirichletSeries.tendstoUniformlyOn_eulerProductThrough}

# 完全乘性与互为倒数的局部因子
%%%
tag := "reciprocal-local-euler-series"
file := "reciprocal-local-euler-series"
%%%

若 $`f` 完全乘性，令 $`g=\mu f`。由互素时的乘法公式知 $`g` 乘性。它在 $`p^k` 处的系数对所有 $`k\ge2` 都为零，所以对任意 $`s` 都有
$$`E_{g,p}(s)=1-f(p)p^{-s}.`
原级数绝对收敛时，$`|f(p)p^{-s}|<1`，此时 $`E_{f,p}(s)=(1-f(p)p^{-s})^{-1}`。

{docstring AnalyticNumberTheory.DirichletSeries.IsCompletelyMultiplicative.moebiusTwist_mul_of_coprime}

{docstring AnalyticNumberTheory.DirichletSeries.IsCompletelyMultiplicative.localEulerSeries_moebiusTwist}

{docstring AnalyticNumberTheory.DirichletSeries.IsCompletelyMultiplicative.localEulerSeries_eq_inv}

# Euler 乘积与倒数乘积的一致收敛
%%%
tag := "uniform-reciprocal-euler-products"
file := "uniform-reciprocal-euler-products"
%%%

设 $`f` 完全乘性。以原级数的任一绝对收敛点 $`s_0` 为界，在 $`\Re s\ge\Re s_0` 上下列两个乘积都一致收敛，
$$`D_f(s)=\prod_p(1-f(p)p^{-s})^{-1},\qquad
 \frac1{D_f(s)}=\prod_p(1-f(p)p^{-s}).`
第二个乘积还可以在 $`D_{\mu f}` 自己的绝对收敛半平面内考虑。它在那里表示扭曲后的级数，可能出现零点。

{docstring AnalyticNumberTheory.DirichletSeries.IsCompletelyMultiplicative.hasProdUniformlyOn_eulerProduct}

{docstring AnalyticNumberTheory.DirichletSeries.IsCompletelyMultiplicative.hasProdUniformlyOn_moebiusTwist}

{docstring AnalyticNumberTheory.DirichletSeries.IsCompletelyMultiplicative.hasProdUniformlyOn_reciprocal}

{docstring AnalyticNumberTheory.DirichletSeries.IsCompletelyMultiplicative.moebiusTwist_eq_zero_iff}

# 扭曲级数的零点与横坐标的严格下降
%%%
tag := "twist-zeros-and-abscissa-drop"
file := "twist-zeros-and-abscissa-drop"
%%%

设 $`f` 完全乘性，$`g=\mu f`。两个绝对收敛横坐标之间的严格不等式有如下解析判别，
$$`\sigma_a(g)<\sigma_a(f)
 \quad\Longleftrightarrow\quad
 \exists s,\ \Re s>\sigma_a(g),\ D_g(s)=0.`
若横坐标下降，就存在一个素数 $`p` 使 $`\log|f(p)|/\log p>\sigma_a(g)`。取 $`s=\operatorname{Log}f(p)/\log p`，相应的局部因子正好为零。反过来，原级数若在这样的零点绝对收敛，将与 $`D_g(s)D_f(s)=1` 矛盾。

{docstring AnalyticNumberTheory.DirichletSeries.IsCompletelyMultiplicative.strict_drop_iff_exists_zero}

{docstring AnalyticNumberTheory.DirichletSeries.IsCompletelyMultiplicative.abscissa_eq_iff_zero_free_twist}

# ζ 与特征 L 函数幂的二项式因子
%%%
tag := "binomial-euler-factors"
file := "binomial-euler-factors"
%%%

对 $`|z|<1` 及 $`k\ge1`，局部生成函数为
$$`\sum_{m\ge0}d_k(p^m)z^m=\sum_{m\ge0}\binom{k+m-1}m z^m=(1-z)^{-k}.`
对完全乘性函数 $`f`，在 $`D_f(s)` 绝对收敛的每一点，$`z=f(p)p^{-s}` 都落在单位圆盘内。把各素数的局部级数相乘，便得到 $`D_f(s)^k`。取 $`f=1` 和 $`f=\chi`，分别得到 $`\zeta(s)^k` 和 $`L(s,\chi)^k` 的二项式展开。

{docstring AnalyticNumberTheory.DirichletSeries.hasSum_orderedDivisorCount_prime_pow}

{docstring AnalyticNumberTheory.DirichletSeries.orderedDivisorCount_eulerProduct}

{docstring AnalyticNumberTheory.DirichletSeries.zeta_pow_binomial_eulerProduct}

{docstring AnalyticNumberTheory.DirichletSeries.character_pow_binomial_eulerProduct}

# 无高次幂因子整数的有限几何因子
%%%
tag := "power-free-euler-factors"
file := "power-free-euler-factors"
%%%

对 $`k\ge1`，无非平凡 $`k` 次幂因子的条件只允许每个素因子的指数取 $`0,\ldots,k-1`。在 $`\Re s>1` 内，
$$`\sum_{n\ge1}\frac{q_k(n)}{n^s}=\frac{\zeta(s)}{\zeta(ks)}=\prod_p\bigl(1+p^{-s}+\cdots+p^{-(k-1)s}\bigr).`
每个因子来自 $`(1-z^k)/(1-z)`，其中 $`z=p^{-s}`。例如 $`k=2` 得 $`\sum_n\mu(n)^2n^{-s}=\prod_p(1+p^{-s})`。

{docstring AnalyticNumberTheory.DirichletSeries.zeta_div_zeta_mul_eulerProduct}

{docstring AnalyticNumberTheory.DirichletSeries.powerFreeIndicator_eulerProduct}

{docstring AnalyticNumberTheory.DirichletSeries.moebius_sq_eulerProduct}

# Euler 函数的素数幂生成函数
%%%
tag := "totient-euler-factors"
file := "totient-euler-factors"
%%%

由 $`\varphi(p^{m+1})=p^m(p-1)`，当 $`|pz|<1` 时，
$$`\sum_{m\ge0}\varphi(p^m)z^m=1+\frac{(p-1)z}{1-pz}=\frac{1-z}{1-pz}.`
令 $`z=p^{-s}`，在 $`\Re s>2` 内逐素数相乘，得到
$$`\sum_{n\ge1}\frac{\varphi(n)}{n^s}=\prod_p\frac{1-p^{-s}}{1-p^{1-s}}=\frac{\zeta(s-1)}{\zeta(s)}.`

{docstring AnalyticNumberTheory.DirichletSeries.hasSum_totient_prime_pow}

{docstring AnalyticNumberTheory.DirichletSeries.hasSum_totient_local}

{docstring AnalyticNumberTheory.DirichletSeries.totient_eulerProduct}

# Liouville 函数与无平方因子整数的互逆乘积
%%%
tag := "liouville-euler-factors"
file := "liouville-euler-factors"
%%%

设 $`\Omega(n)` 表示按重数计算的素因子个数。Liouville 函数 $`\lambda(n)=(-1)^{\Omega(n)}` 在 $`p^m` 处取值 $`(-1)^m`，所以局部几何级数之和为 $`1/(1+p^{-s})`。它与无平方因子整数的局部级数互为倒数。在 $`\Re s>1` 内，
$$`\sum_{n\ge1}\frac{\lambda(n)}{n^s}=\prod_p(1+p^{-s})^{-1}=\frac{\zeta(2s)}{\zeta(s)}.`

{docstring AnalyticNumberTheory.DirichletSeries.LSeriesSummable_liouville_iff}

{docstring AnalyticNumberTheory.DirichletSeries.LSeries_liouville_eq}

{docstring AnalyticNumberTheory.DirichletSeries.liouville_eulerProduct_tprod}

{docstring AnalyticNumberTheory.DirichletSeries.liouville_eulerProduct_hasProd}

# 从素数幂生成函数恢复卷积
%%%
tag := "recover-convolution-from-euler-factors"
file := "recover-convolution-from-euler-factors"
%%%

对乘性函数 $`a` 和素数 $`p`，记 $`A_p(z)=\sum_{m\ge0}a(p^m)z^m`。另两个函数 $`b,c` 的生成函数相应记作 $`B_p,C_p`。假设三个 Dirichlet 级数在同一右半平面绝对收敛，并且在这个半平面上对每个素数都满足
$$`A_p(p^{-s})B_p(p^{-s})=C_p(p^{-s}).`
对素数取乘积就得到 $`D_a(s)D_b(s)=D_c(s)`。由 Dirichlet 级数乘法和系数唯一性，必有 $`a*b=c`。

{docstring AnalyticNumberTheory.DirichletSeries.primePowerSeries}

{docstring AnalyticNumberTheory.DirichletSeries.convolution_of_primePowerSeries}

# Möbius 除数和的 Euler 乘积证明
%%%
tag := "moebius-inversion-from-euler-products"
file := "moebius-inversion-from-euler-products"
%%%

设 $`\mathbf 1` 为正整数上的常数列 $`1`，$`\delta_1` 为卷积单位元。由 $`\mu(p)=-1` 及 $`\mu(p^m)=0`（$`m\ge2`），三者的局部生成函数为
$$`M_p(z)=1-z,\quad U_p(z)=\frac1{1-z},\quad E_p(z)=1.`
在 $`\Re s>1` 内取 $`z=p^{-s}`，由 $`M_pU_p=E_p` 恢复 $`\mu*\mathbf 1=\delta_1`。于是
$$`\sum_{d\mid n}\mu(d)=[n=1].`
这里的绝对收敛直接由系数的模至多为 $`1` 得出，证明无须预先使用 $`D_\mu=1/\zeta`。

{docstring AnalyticNumberTheory.DirichletSeries.primePowerSeries_one}

{docstring AnalyticNumberTheory.DirichletSeries.primePowerSeries_zeta}

{docstring AnalyticNumberTheory.DirichletSeries.primePowerSeries_moebius}

{docstring AnalyticNumberTheory.DirichletSeries.moebius_inversion_via_euler_products}

{docstring AnalyticNumberTheory.DirichletSeries.sum_moebius_divisors_via_euler_products}

# 特征与倒数的 Euler 乘积
%%%
tag := "character-and-reciprocal-products"
file := "character-and-reciprocal-products"
%%%

在 $`\Re s>1` 内有
$$`L(s,\chi)=\prod_p(1-\chi(p)p^{-s})^{-1},\qquad\frac1{L(s,\chi)}=\prod_p(1-\chi(p)p^{-s}).`
当 $`\chi` 是模 $`1` 的特征时，第二个乘积变为 $`\prod_p(1-p^{-s})=1/\zeta(s)`。各式均可按任意有限素数集逐步扩大来取极限。

{docstring AnalyticNumberTheory.DirichletSeries.dirichletLSeries_eulerProduct_hasProd}

{docstring AnalyticNumberTheory.DirichletSeries.inv_dirichletLSeries_eulerProduct_hasProd}

{docstring AnalyticNumberTheory.DirichletSeries.inv_riemannZeta_eulerProduct_hasProd}

# 单个 Euler 因子的零点列
%%%
tag := "local-euler-zero-lattice"
file := "local-euler-zero-lattice"
%%%

令 $`E(s)=1-ap^{-s}`，其中 $`p>1`。若 $`a=0`，这个因子恒等于一。若 $`a\ne0`，其零点由 $`p^s=a` 给出，恰为
$$`s=\frac{\log a+2\pi i k}{\log p},\qquad k\in\mathbb Z.`
这里 $`\log a` 取复对数主值。所有零点的实部均为 $`\log|a|/\log p`，相邻虚部相差 $`2\pi/\log p`。在每个零点直接求导得到 $`E'(s)=\log p`，故它们都是单零点。

{docstring localEulerFactor}

{docstring localEulerFactor_eq_zero_iff}

{docstring localEulerFactor_eq_zero_iff_lattice}

{docstring localEulerFactor_zero_re}

{docstring hasDerivAt_localEulerFactor_at_zero}

{docstring analyticAt_localEulerFactor}

{docstring analyticOrderAt_localEulerFactor}

# 临界边界上的有序 Euler 乘积
%%%
tag := "character-boundary-euler-product"
file := "character-boundary-euler-product"
%%%

{index}[边界 Euler 乘积]对每个非主 Dirichlet 特征 $`\chi\bmod q` 和每个实数 $`t`，令 $`s=1+it`。按素数递增次序截断，有

$$`\lim_{N\to\infty}\prod_{p\le N}(1-\chi(p)p^{-s})^{-1}=L(s,\chi).`

证明将有限乘积写成指数，指数中的{ref "prime-character-series"}[一次素数项]在边界上按序收敛，{ref "prime-euler-log-remainders"}[其余各项]在闭半平面绝对一致收敛。在 $`\Re s>1`，经典 Euler 乘积给出这个指数的值。从右侧让 $`s+u` 趋于 $`s`，使用{ref "ordinary-abel-boundary"}[Abel 边界定理]与余项的连续性，便得到边界处的等式。

{docstring AnalyticNumberTheory.PrimeDistribution.LFunction_eq_exp_primeSums_of_re_eq_one}

{docstring AnalyticNumberTheory.PrimeDistribution.tendsto_primeEulerProduct_of_re_eq_one}

特别是 $`t=0` 时，$`\sum_{n\le N}\chi(n)/n` 与 $`\prod_{p\le N}(1-\chi(p)/p)^{-1}` 都趋于 $`L(1,\chi)`。例如，取模 $`3` 的非主特征，这个乘积趋于{ref "legendre-special-values"}[显式值] $`\pi/(3\sqrt3)`。

{docstring AnalyticNumberTheory.PrimeDistribution.tendsto_primeEulerProduct_one}

{docstring AnalyticNumberTheory.PrimeDistribution.harmonicSum_sub_primeEulerProduct_tendsto_zero}

# 广义 Dirichlet 级数的收敛半平面
%%%
tag := "general-dirichlet-convergence"
file := "general-dirichlet-convergence"
%%%

设 $`0\le\lambda_0<\lambda_1<\cdots` 且 $`\lambda_n\to\infty`。{index}[广义 Dirichlet 级数]的第 $`n` 项是 $`a_n e^{-\lambda_n s}`。取 $`\lambda_n=\log(n+1)`、系数取 $`a(n+1)`，前 $`N` 项的和就等于普通 Dirichlet 级数从 $`1` 到 $`N` 的部分和。

{docstring DirichletFrequency}

{docstring DirichletFrequency.logarithmic_partialSum}

在一点 $`s_0` 固定系数的权重，并令 $`A(u)=\sum_{\lambda_n\le u}a_n e^{-\lambda_n s_0}`。这个阶梯函数在每个指数处纳入对应的项。对有限和使用 Abel 求和，就能直接得到边界项 $`A(\lambda_N)e^{-z\lambda_N}` 和一段有限积分。

{docstring DirichletFrequency.partialSum_eq_boundary_add_integral}

若 $`|A(u)|\le C e^{\alpha u}` 且 $`d=\Re z-\alpha>0`，则边界项趋于零，得到

$$`F(s_0+z)=z\int_{\lambda_0}^{\infty} A(u)e^{-zu}\,du.`

截在 $`\lambda_N` 并保留该项时，误差至多为 $`C(1+|z|/d)e^{-d\lambda_N}`。这个估计也给出向右逐渐变宽的区域上的一致收敛。只要 $`d\ge\delta>0` 且 $`|z|\le Kd e^{Hd}`，就可以为整个区域选取同一个截断位置。

{docstring DirichletFrequency.tendsto_partialSum_integral}

{docstring DirichletFrequency.norm_partialSum_sub_sum_le}

{docstring DirichletFrequency.tendstoUniformlyOn_of_summatory_bound}

一点处的有序收敛使 $`A(u)` 有界。取 $`\alpha=0` 并让 $`s_0` 趋近收敛横坐标，便知在整个开收敛半平面内，部分和局部一致收敛，和函数全纯。

{docstring DirichletFrequency.analyticOnNhd_sum}

# 实截点的 Abel 求和公式
%%%
tag := "abel-real-cutoffs"
file := "real-cutoffs"
%%%

固定 $`s_0`，写 $`A_s(u)=\sum_{\lambda_n\le u}a_n e^{-s\lambda_n}`。两个实截点 $`x<y` 可以落在相邻指数之间，也可以恰好等于指数。和 $`A_{s_0+z}(y)-A_{s_0+z}(x)` 包含右端点处的项，左端点处的项已经被减去。有限 Abel 公式给出

$$`A_{s_0+z}(y)-A_{s_0+z}(x)
   =A_{s_0}(y)e^{-zy}-A_{s_0}(x)e^{-zx}+z\int_x^y A_{s_0}(u)e^{-zu}\,du.`

{docstring DirichletFrequency.summatory_sub_eq_boundary_add_integral}

在相邻指数之间，阶梯函数 $`A_{s_0}` 恒定。移动右端点时，积分新添的一段恰好补偿右边界项的变化。交换两个端点，定向积分和有限和同时变号。让实截点趋于正无穷，也得到与有序部分和相同的极限。

{docstring DirichletFrequency.tendsto_summatory_iff}

若 $`|A_{s_0}(u)|\le Ce^{\alpha u}` 且 $`d=\Re z-\alpha>0`，在任意 $`y\ge\lambda_0` 截断后，误差至多为 $`C(1+|z|/d)e^{-dy}`。指数中的 $`y` 可以直接取实际截点。

{docstring DirichletFrequency.norm_summatory_sub_sum_le}

对普通 Dirichlet 级数，截点 $`\log x` 纳入的正整数恰有 $`\lfloor x\rfloor` 个。令 $`B(t)=\sum_{1\le n\le t}a_n`，在积分中作代换 $`u=\log t`，便对所有 $`0<x<y` 得到

$$`\sum_{x<n\le y}a_n n^{-s}
   =B(y)y^{-s}-B(x)x^{-s}+s\int_x^y B(t)t^{-s-1}\,dt.`

{docstring DirichletFrequency.logarithmic_count_log}

{docstring dirichletPartialSum_sub_eq_coeffPartialSum_integral}

取 $`x=1`、$`y=2`，即使 $`a_1\ne0`，左边也只留下 $`a_2 2^{-s}`。右边积分区间内部的 $`B(t)=a_1`，其贡献与边界项中含 $`a_1` 的部分恰好抵消。

# 部分和的指数界与尾积分可积性
%%%
tag := "weighted-summatory-integrability"
file := "weighted-summatory-integrability"
%%%

令 $`A(u)=\sum_{\lambda_n\le u}a_ne^{-s_0\lambda_n}`，假定 $`|A(u)|\le Ce^{\alpha u}`。位移 $`z` 满足 $`d=\Re z-\alpha>0` 时，$`|A(u)e^{-zu}|` 由 $`Ce^{-du}` 控制。因此从任意 $`v\ge\lambda_0` 开始的积分都绝对收敛。这允许在任意实截点拆开积分。

{docstring AnalyticNumberTheory.DirichletSeries.DirichletFrequency.integrable_summatory_weight}

# 用一个基点的部分和确定收敛半平面
%%%
tag := "growth-line-half-plane"
file := "growth-line-half-plane"
%%%

若 $`|A(u)|\le Ce^{\alpha u}`，则每个满足 $`\Re z>\alpha` 的位移都给出有序收敛，且

$$`F(s_0+z)=z\int_{\lambda_0}^\infty A(u)e^{-zu}\,du.`

于是收敛横坐标至多为 $`\Re s_0+\alpha`，在这条直线的右方和函数全纯。若 $`\alpha<0`，还可代入 $`z=0`，得到 $`F(s_0)=0`，这也与部分和趋于零一致。

{docstring AnalyticNumberTheory.DirichletSeries.DirichletFrequency.convergesAt_of_summatory_bound}

{docstring AnalyticNumberTheory.DirichletSeries.DirichletFrequency.sum_eq_laplace_summatory}

{docstring AnalyticNumberTheory.DirichletSeries.DirichletFrequency.abscissa_le_of_summatory_bound}

{docstring AnalyticNumberTheory.DirichletSeries.DirichletFrequency.analyticOnNhd_sum_of_summatory_bound}

# 广义 Dirichlet 级数的精确截断余项
%%%
tag := "frequency-laplace-tail"
file := "frequency-laplace-tail"
%%%

在截点 $`v\ge\lambda_0` 保留所有 $`\lambda_n\le v` 的项。将有限 Abel 公式从全积分中减去，得到

$$`F(s_0+z)-\sum_{\lambda_n\le v} a_ne^{-(s_0+z)\lambda_n}
=z\int_v^\infty A(u)e^{-zu}\,du-A(v)e^{-zv}.`

下端点项前是负号。即使 $`v` 恰为某一频率，也可按同一公式计算。

{docstring AnalyticNumberTheory.DirichletSeries.DirichletFrequency.sum_sub_summatory_eq_laplace_tail}

# 从频率积分到普通级数的 Mellin 积分
%%%
tag := "abel-logarithmic-change"
file := "abel-logarithmic-change"
%%%

普通级数取 $`\lambda_n=\log(n+1)`。记 $`B(x)=\sum_{1\le n\le x}a_nn^{-s_0}`，则 $`A(\log x)=B(x)`。换元 $`u=\log x` 把 $`e^{-zu}du` 变为 $`x^{-z-1}dx`。

若对 $`x\ge1` 有 $`|B(x)|\le Cx^\alpha`，则 $`\Re z>\alpha` 时变换后的积分也绝对收敛。这一步适用于所有正的积分下端点处的换元，增长估计则从 $`1` 开始使用。

{docstring AnalyticNumberTheory.DirichletSeries.logarithmic_summatory_bound}

{docstring AnalyticNumberTheory.DirichletSeries.integral_logarithmic_summatory_eq_mellin}

{docstring AnalyticNumberTheory.DirichletSeries.integrableOn_dirichletPartialSum_mellin}

# 普通 Dirichlet 级数的无穷 Abel 公式
%%%
tag := "ordinary-infinite-abel"
file := "ordinary-infinite-abel"
%%%

在部分和幂次估计 $`|B(x)|\le Cx^\alpha` 下，若 $`\Re z>\alpha`，则

$$`\sum_{n\ge1}\frac{a_n}{n^{s_0+z}}
=z\int_1^\infty B(x)x^{-z-1}\,dx.`

令 $`s_0=0`，就只需要未加权的系数部分和。若已知级数在 $`s_0` 收敛，部分和有界，取 $`\alpha=0` 即得右侧开半平面内的表示。左端采用自然顺序的部分和极限，因而也适用于条件收敛。

{docstring AnalyticNumberTheory.DirichletSeries.tendsto_dirichletPartialSum_mellin}

{docstring AnalyticNumberTheory.DirichletSeries.dirichletSum_eq_mellin_partialSum}

{docstring AnalyticNumberTheory.DirichletSeries.dirichletSum_eq_mellin_coeffPartialSum}

{docstring AnalyticNumberTheory.DirichletSeries.DirichletConvergesAt.sum_eq_mellin_right}

# 普通 Dirichlet 级数的实截点余项
%%%
tag := "ordinary-mellin-tail"
file := "ordinary-mellin-tail"
%%%

对任意实数 $`x\ge1`，第一个遗漏的指标为 $`\lfloor x\rfloor+1`。记 $`d=\Re z-\alpha>0`，则余项及其估计为

$$`R(x)=z\int_x^\infty B(y)y^{-z-1}\,dy-B(x)x^{-z},\qquad
|R(x)|\le C\left(1+\frac{|z|}{d}\right)x^{-d}.`

右端使用实际截点 $`x`。当位移靠近增长界线，估计中的 $`1/d` 记录了尾积分的增长。

{docstring AnalyticNumberTheory.DirichletSeries.dirichletSum_sub_partialSum_eq_mellin_tail}

{docstring AnalyticNumberTheory.DirichletSeries.norm_dirichletPartialSum_sub_sum_le_of_power_bound}

# 向右按指数加宽的一致收敛区域
%%%
tag := "dirichlet-exponential-region"
file := "dirichlet-exponential-region"
%%%

写 $`s-s_0=x+iy`，$`d=x-\alpha`。在 $`d\ge\delta>0` 且 $`|y|\le K|x|e^{Hx}` 的区域上，取 $`K,H\ge0`，有

$$`|s-s_0|\le (1+|\alpha|/\delta)(1+Ke^{H\alpha})d e^{Hd}.`

将这个界代入截断估计，频率高度 $`u>H` 时的指数衰减至少达到 $`e^{-\delta(u-H)}`。因而按项数和按实数高度截断都得到整个区域上的一致收敛。

{docstring AnalyticNumberTheory.DirichletSeries.DirichletFrequency.exponentialRegion}

{docstring AnalyticNumberTheory.DirichletSeries.DirichletFrequency.norm_sub_le_of_mem_exponentialRegion}

{docstring AnalyticNumberTheory.DirichletSeries.DirichletFrequency.tendstoUniformlyOn_exponentialRegion}

{docstring AnalyticNumberTheory.DirichletSeries.DirichletFrequency.tendstoUniformlyOn_summatory_exponentialRegion}

# 从部分和幂次界推出区域一致收敛
%%%
tag := "ordinary-uniform-growth-region"
file := "ordinary-uniform-growth-region"
%%%

若在 $`s_0` 处的部分和为 $`O(x^\alpha)`，普通级数的收敛横坐标至多为 $`\Re s_0+\alpha`。在向右按指数加宽的区域中，只要与这条直线保持正距离，就有一致收敛。

若只给出基点处的收敛性，便可用有界性取 $`\alpha=0`。再取 $`H=0`，得到与顶点保持正距离的直边扇形情形。

{docstring AnalyticNumberTheory.DirichletSeries.abscissaOfConvergence_le_of_power_bound}

{docstring AnalyticNumberTheory.DirichletSeries.tendstoUniformlyOn_dirichletPartialSum_exponentialRegion}

{docstring AnalyticNumberTheory.DirichletSeries.DirichletConvergesAt.tendstoUniformlyOn_exponentialRegion}

# 向左平移时的区间估计
%%%
tag := "left-shift-window-estimate"
file := "left-shift-window-estimate"
%%%

记 $`A_s(t)=\sum_{\lambda_n\le t}a_ne^{-s\lambda_n}`。如果在 $`[u,v]` 上有 $`|A_s(t)-L|\le M`，则对 $`r=\Re z>0`，有

$$`|A_{s-z}(v)-A_{s-z}(u)|\le M(2+|z|/r)e^{rv}.`

对权重 $`e^{zt}` 作 Abel 求和，常数 $`L` 的贡献抵消。两个端点贡献至多 $`2Me^{rv}`，导数的积分贡献至多 $`M|z|e^{rv}/r`。

{docstring AnalyticNumberTheory.DirichletSeries.DirichletFrequency.norm_summatory_sub_le_of_close_to_const}

# 广义 Dirichlet 级数的 Kronecker 必要条件
%%%
tag := "dirichlet-kronecker-condition"
file := "dirichlet-kronecker-condition"
%%%

{index}[Kronecker 引理]若级数在 $`s` 收敛，给定 $`\Re z=r>0`，则

$$`e^{-rv}|A_{s-z}(v)|\longrightarrow 0.`

先取足够大的 $`u`，使 $`A_s(t)` 在 $`t\ge u` 时任意接近它的极限。区间估计控制 $`(u,v]` 的贡献，固定前缀除以 $`e^{rv}` 后趋于零。

若 $`\Re s>0`，可取 $`z=s` 和 $`v=\lambda_n`。于是系数部分和必须为 $`o(e^{\lambda_n\Re s})`。

{docstring AnalyticNumberTheory.DirichletSeries.DirichletFrequency.ConvergesAt.tendsto_summatory_div_exp}

{docstring AnalyticNumberTheory.DirichletSeries.DirichletFrequency.ConvergesAt.tendsto_partialSum_div_exp}

{docstring AnalyticNumberTheory.DirichletSeries.DirichletFrequency.ConvergesAt.tendsto_coeff_sum_div_exp}

# 普通 Dirichlet 级数的必要增长界
%%%
tag := "ordinary-kronecker-condition"
file := "ordinary-kronecker-condition"
%%%

级数在 $`s` 收敛，取 $`\Re s_0<\Re s`。对数频率下令 $`v=\log x`，便得到

$$`\sum_{1\le n\le x}a_n n^{-s_0}=o(x^{\Re s-\Re s_0}).`

当 $`\Re s>0` 时，令 $`s_0=0`，可以直接用系数部分和排除候选收敛点。例如系数部分和有非零线性主项时，实部等于 $`1` 的点都不可能收敛。

{docstring AnalyticNumberTheory.DirichletSeries.DirichletConvergesAt.tendsto_partialSum_div_rpow}

{docstring AnalyticNumberTheory.DirichletSeries.DirichletConvergesAt.tendsto_coeffPartialSum_div_rpow}

# Cahen 公式与收敛横坐标
%%%
tag := "cahen-convergence-abscissa"
file := "cahen-convergence-abscissa"
%%%

怎样从系数直接读出{ref "general-dirichlet-convergence"}[收敛横坐标]？设 $`0\le\lambda_0<\lambda_1<\cdots` 且 $`\lambda_n\to\infty`，令 $`P_n=\sum_{k=0}^n a_k`。当系数级数 $`\sum a_k` 发散时，{index}[Cahen 公式]给出

$$`\sigma_c=\limsup_{n\to\infty}\frac{\log|P_n|}{\lambda_n}.`

部分和包含第 $`n` 项，所以分母是最后纳入的指数 $`\lambda_n`。增长率取扩展实数值，并约定零项的对数为 $`-\infty`。当增长率为 $`+\infty` 时，级数在每个复数点都发散。

{docstring DirichletFrequency.exponentialRate}

{docstring DirichletFrequency.abscissa_eq_exponentialRate_prefix}

若系数级数收敛到 $`S`，取余项 $`R_n=S-\sum_{k<n}a_k`。此时分母取第一个遗漏的指数，即使相邻指数的间距很大，公式仍为

$$`\sigma_c=\limsup_{n\to\infty}\frac{\log|R_n|}{\lambda_n}.`

例如取 $`\lambda_n=n+1`、$`a_n=2^{-n-1}`，则 $`S=1`、$`R_n=2^{-n}`，上式给出 $`\sigma_c=-\log 2`。若系数只有有限个非零项，余项最终恒为零，横坐标为 $`-\infty`。

{docstring DirichletFrequency.abscissa_eq_exponentialRate_tail}

余项估计来自带常数项的 Abel 公式。固定 $`s_0`，写 $`A(u)=\sum_{\lambda_n\le u}a_ne^{-s_0\lambda_n}`。若 $`|A(u)-M|\le Ce^{\alpha u}`，则在 $`\Re z>\alpha` 时，

$$`F(s_0+z)=M e^{-z\lambda_0}+z\int_{\lambda_0}^{\infty}(A(u)-M)e^{-zu}\,du.`

取 $`s_0=0`、$`M=S` 和 $`\alpha<0`，就得到原点左侧的收敛。反过来，若在实数 $`r<0` 处的部分和被 $`C` 控制，让实截点从左侧趋近 $`\lambda_n`，可得 $`|R_n|\le 2Ce^{r\lambda_n}`（$`n\ge1`）。这一步说明了余项公式中指数的位置。

{docstring DirichletFrequency.tendsto_partialSum_centered_integral}

{docstring DirichletFrequency.norm_summatory_sub_sum_le_centered}

{docstring DirichletFrequency.norm_tail_le_of_bounded_left}

# 绝对收敛横坐标与普通 Dirichlet 级数
%%%
tag := "absolute-and-ordinary-cahen"
file := "absolute-and-ordinary-cahen"
%%%

把 $`a_n` 换成 $`|a_n|` 后，原级数的绝对收敛横坐标等于新级数的有序收敛横坐标。因而{ref "cahen-convergence-abscissa"}[Cahen 公式]可以直接用来计算 $`\sigma_a`。

{docstring DirichletFrequency.absoluteAbscissa_eq_abscissa_norm}

若 $`\sum_n |a_n|=\infty`，取 $`U_n=\sum_{k\le n}|a_k|`。若总和有限，取 $`V_n=\sum_{k\ge n}|a_k|`。分别有

$$`\sigma_a=\limsup_{n\to\infty}\frac{\log U_n}{\lambda_n},
\qquad
\sigma_a=\limsup_{n\to\infty}\frac{\log V_n}{\lambda_n}.`

{docstring DirichletFrequency.absoluteAbscissa_eq_exponentialRate_prefix}

{docstring DirichletFrequency.absoluteAbscissa_eq_exponentialRate_tail}

对于普通 Dirichlet 级数 $`\sum_{k\ge1} a_k k^{-s}`，令 $`A_N=\sum_{k=1}^N a_k`。若系数级数发散，分子用 $`\log|A_N|`，分母用 $`\log N`。若系数级数收敛到 $`S`，则余项 $`S-A_N` 从 $`N+1` 开始，分母用 $`\log(N+1)`。绝对收敛的对应公式同样从正整数 $`1` 起算。

{docstring abscissaOfConvergence_eq_prefix_rate}

{docstring abscissaOfConvergence_eq_tail_rate}

{docstring abscissaOfAbsConv_eq_prefix_rate}

{docstring abscissaOfAbsConv_eq_tail_rate}

取 $`\lambda_n=n+1`、$`a_n=e^{b(n+1)}`，所得几何级数的公比是 $`e^{b-s}`。任取实数 $`b`，它的两个横坐标都等于 $`b`。特别地，取 $`b=-\log 2` 就得到前一条目中的例子。

{docstring DirichletFrequency.geometric_abscissae}

两个无穷端点也有具体例子。Dirichlet 多项式在整个复平面绝对收敛。相反，对任意频率序列取 $`a_n=e^{\lambda_n^2}`，在任一固定 $`s` 处，单项的模是 $`e^{\lambda_n(\lambda_n-\Re s)}`，无法趋于零。

{docstring DirichletFrequency.abscissae_eq_bot_of_eventually_zero}

{docstring DirichletFrequency.superexponential_abscissae}

# 收敛横坐标的分界判别
%%%
tag := "abscissa-cut-criteria"
file := "abscissa-cut-criteria"
%%%

给定扩充实数 $`b`，要证明有序收敛横坐标为 $`b`，可只考察实轴。在每个 $`\sigma>b` 证明收敛，在每个 $`\sigma<b` 证明发散，这两个条件合起来既充分又必要。绝对收敛横坐标也有同样的判别。

分界判别不对 $`\sigma=b` 作要求。若要确定边界上每一点的行为，还需额外估计。

{docstring AnalyticNumberTheory.DirichletSeries.DirichletFrequency.abscissa_eq_iff_threshold}

{docstring AnalyticNumberTheory.DirichletSeries.DirichletFrequency.absoluteAbscissa_eq_iff_threshold}

# 收敛横坐标的两个无穷端点
%%%
tag := "infinite-abscissa-endpoints"
file := "infinite-abscissa-endpoints"
%%%

有序收敛横坐标等于 $`-\infty`，等价于在每个复数点按自然顺序收敛。它等于 $`+\infty`，等价于没有一个复数点给出收敛的有序部分和。

把收敛换为绝对收敛，就得到绝对收敛横坐标的两个端点。判断其中一种收敛的端点时，另一种收敛可能有不同的横坐标。

{docstring AnalyticNumberTheory.DirichletSeries.DirichletFrequency.abscissa_eq_bot_iff}

{docstring AnalyticNumberTheory.DirichletSeries.DirichletFrequency.abscissa_eq_top_iff}

{docstring AnalyticNumberTheory.DirichletSeries.DirichletFrequency.absoluteAbscissa_eq_bot_iff}

{docstring AnalyticNumberTheory.DirichletSeries.DirichletFrequency.absoluteAbscissa_eq_top_iff}

# 从绝对收敛点得到闭半平面上的一致收敛
%%%
tag := "absolute-uniform-closed-half-plane"
file := "absolute-uniform-closed-half-plane"
%%%

若级数在 $`s_0` 绝对收敛，则对所有 $`\Re s\ge\Re s_0`，由 $`\lambda_n\ge0` 得

$$`|a_ne^{-\lambda_ns}|\le |a_ne^{-\lambda_ns_0}|.`

右边的级数收敛。因此在整个闭半平面上，范数级数与原级数都一致收敛。这里包含经过 $`s_0` 的直线，虚部无需限制。

{docstring AnalyticNumberTheory.DirichletSeries.DirichletFrequency.norm_term_le_of_re_le}

{docstring AnalyticNumberTheory.DirichletSeries.DirichletFrequency.AbsConvergesAt.hasSumUniformlyOn_norm}

{docstring AnalyticNumberTheory.DirichletSeries.DirichletFrequency.AbsConvergesAt.hasSumUniformlyOn}

# 闭半平面上两种截断的一致极限
%%%
tag := "absolute-uniform-cutoffs"
file := "absolute-uniform-cutoffs"
%%%

有限子集上的一致求和可沿前 $`N` 项的集合取极限。若改为保留所有 $`\lambda_n\le u` 的项，所取项数随 $`u` 趋于无穷，同一个一致估计仍然适用。这两种截断在闭半平面上有相同的和函数。

{docstring AnalyticNumberTheory.DirichletSeries.DirichletFrequency.AbsConvergesAt.tendstoUniformlyOn_partialSum}

{docstring AnalyticNumberTheory.DirichletSeries.DirichletFrequency.AbsConvergesAt.tendstoUniformlyOn_summatory}

# 逐项趋零与系数取模后的收敛横坐标
%%%
tag := "ordinary-coefficient-norms"
file := "ordinary-coefficient-norms"
%%%

按自然次序求和的 Dirichlet 级数若在 $`s` 收敛，相邻两个部分和的差 $`a_{n+1}(n+1)^{-s}` 必须趋于零。只要找到一个子列，其项的模始终大于某个正常数，就能排除该点的收敛性。

{docstring DirichletConvergesAt.tendsto_succ_term}

记 $`\sigma_a(a)` 为绝对收敛横坐标，$`\sigma_c(a)` 为普通收敛横坐标。由于非负实项的有界部分和必收敛，在实轴上对系数逐项取模可得 $`\sigma_a(a)=\sigma_c(|a|)`。这里允许横坐标取两个无穷值。

{docstring abscissaOfAbsConv_eq_abscissaOfConvergence_norm}

# Hurwitz 级数的非负频率
%%%
tag := "shifted-logarithmic-frequency"
file := "shifted-logarithmic-frequency"
%%%

{index}[Hurwitz ζ 函数]对 $`a>0`，采用 $`\lambda_n=\log(n+a)-\log a`。首频率为零，频率严格递增并趋于无穷。即使 $`0<a<1` 时 $`\log a<0`，也能保留首项。

由 $`e^{-s\lambda_n}=a^s(n+a)^{-s}`，每个截断和只多出一个与 $`n` 无关的非零因子。因此任意系数下两种写法的有序收敛点完全相同。取 $`a=1`，频率还原为 $`\log(n+1)`。

{docstring AnalyticNumberTheory.DirichletSeries.DirichletFrequency.shiftedLogarithmic}

{docstring AnalyticNumberTheory.DirichletSeries.DirichletFrequency.shiftedLogarithmic_one}

{docstring AnalyticNumberTheory.DirichletSeries.DirichletFrequency.shiftedLogarithmic_term}

{docstring AnalyticNumberTheory.DirichletSeries.DirichletFrequency.shiftedLogarithmic_partialSum}

{docstring AnalyticNumberTheory.DirichletSeries.DirichletFrequency.shiftedLogarithmic_convergesAt_iff}

# Hurwitz 与 Riemann 级数的两个横坐标
%%%
tag := "hurwitz-riemann-abscissae"
file := "hurwitz-riemann-abscissae"
%%%

当 $`a>0` 时，$`|(n+a)^{-s}|=(n+a)^{-\Re s}`，绝对收敛恰等价于 $`\Re s>1`。由于系数非负，实轴上的有序收敛与绝对收敛一致。因此有序收敛横坐标和绝对收敛横坐标同为 $`1`。

这也给出常系数 $`1` 的普通 Dirichlet 级数，即 Riemann ζ 级数的两个横坐标。

{docstring AnalyticNumberTheory.DirichletSeries.DirichletFrequency.summable_hurwitz_iff}

{docstring AnalyticNumberTheory.DirichletSeries.DirichletFrequency.shiftedLogarithmic_absConvergesAt_iff}

{docstring AnalyticNumberTheory.DirichletSeries.DirichletFrequency.shiftedLogarithmic_abscissae}

{docstring AnalyticNumberTheory.DirichletSeries.DirichletFrequency.riemannZeta_abscissae}

# Hurwitz 级数在整条收敛边界上发散
%%%
tag := "hurwitz-boundary-divergence"
file := "hurwitz-boundary-divergence"
%%%

若在 $`\Re s=1` 的某个点有序收敛，Kronecker 必要条件会要求归一化的系数部分和趋于零。但对 $`\lambda_n=\log((n+a)/a)`，直接计算得到

$$`\frac{n+1}{e^{\lambda_n}}=\frac{a(n+1)}{n+a}\longrightarrow a>0.`

这个矛盾与虚部无关。因此每个 $`a>0` 对应的 Hurwitz 级数都在整条边界上发散。

{docstring AnalyticNumberTheory.DirichletSeries.DirichletFrequency.tendsto_shiftedLogarithmic_count_div_exp}

{docstring AnalyticNumberTheory.DirichletSeries.DirichletFrequency.shiftedLogarithmic_not_convergesAt_boundary}

{docstring AnalyticNumberTheory.DirichletSeries.DirichletFrequency.shiftedLogarithmic_convergesAt_one_iff}

# 从有序部分和到 Hurwitz ζ 函数
%%%
tag := "hurwitz-series-domain"
file := "hurwitz-series-domain"
%%%

恢复原来的权重后，$`\sum_{n\ge0}(n+a)^{-s}` 按自然顺序收敛当且仅当 $`\Re s>1`。取 $`a=1` 得到从正整数开始求和的 Riemann ζ 级数。

当 $`0<a\le1` 且 $`\Re s>1` 时，频率归一化后的和等于 $`a^s\zeta(s,a)`。这个参数区间对应 Mathlib 的圆群参数约定。级数在边界发散与函数可否解析延拓是两个不同的问题。

{docstring AnalyticNumberTheory.DirichletSeries.DirichletFrequency.hurwitz_partialSums_converge_iff}

{docstring AnalyticNumberTheory.DirichletSeries.DirichletFrequency.riemannZeta_dirichletConvergesAt_iff}

{docstring AnalyticNumberTheory.DirichletSeries.DirichletFrequency.shiftedLogarithmic_sum_eq_hurwitzZeta}

# 指数的密度与绝对收敛
%%%
tag := "dirichlet-frequency-density"
file := "frequency-density"
%%%

设 $`\sigma_c` 和 $`\sigma_a` 分别是有序收敛与绝对收敛的横坐标。到达第 $`n` 个指数时，已有 $`n+1` 项。指数的疏密可以用上极限衡量。

$$`D=\limsup_{n\to\infty}\frac{\log(n+1)}{\lambda_n}.`

{docstring DirichletFrequency.exponentDensity}

若 $`d>D`，取 $`D<\beta<d` 且 $`\beta>0`。充分大的 $`n` 满足 $`\log(n+1)\le\beta\lambda_n`，故 $`e^{-d\lambda_n}\le(n+1)^{-d/\beta}`。右侧是收敛的 $`p` 级数。

{docstring DirichletFrequency.summable_exp_of_exponentDensity_lt}

在 $`s_0` 处有序收敛时，单项 $`a_ne^{-s_0\lambda_n}` 有界。以上比较给出 $`\Re s>\Re s_0+D` 时的绝对收敛。因此有限的 $`D` 给出 $`\sigma_c\le\sigma_a\le\sigma_c+D`。Lean 的横坐标取扩展实数值，故也覆盖处处收敛或处处发散的情形。

{docstring DirichletFrequency.absoluteAbscissa_le_abscissa_add}

普通 Dirichlet 级数的 $`\lambda_n=\log(n+1)` 给出 $`D=1`。若取 $`\lambda_n=n+1`，令 $`w=e^{-s}` 就得到幂级数 $`\sum a_n w^{n+1}`。此时 $`D=0`，两种横坐标相同。

{docstring DirichletFrequency.logarithmic_exponentDensity}

{docstring DirichletFrequency.positiveIntegers_absoluteAbscissa_eq}

# 模长为一的系数与频率密度
%%%
tag := "unit-coefficient-density"
file := "unit-coefficient-density"
%%%

若 $`|a_n|=1`，绝对值部分和恰为 $`n+1`。对它应用 Cahen 公式，得到

$$`\sigma_a=\limsup_{n\to\infty}\frac{\log(n+1)}{\lambda_n}.`

若 $`\Re s\le0`，每项的模至少为 $`1`，从而级数发散。若系数部分和有界，则 Abel 求和给出 $`\Re s>0` 时的收敛性。

{docstring AnalyticNumberTheory.DirichletSeries.DirichletFrequency.absoluteAbscissa_eq_exponentDensity_of_norm_one}

{docstring AnalyticNumberTheory.DirichletSeries.DirichletFrequency.ConvergesAt.re_pos_of_norm_one}

{docstring AnalyticNumberTheory.DirichletSeries.DirichletFrequency.convergesAt_iff_re_pos_of_bounded_unit}

# 对任意频率达到横坐标差的上界
%%%
tag := "sharp-abscissa-density-gap"
file := "sharp-abscissa-density-gap"
%%%

给定任意频率列，取 $`a_n=(-1)^n`。它的部分和只在 $`0` 和 $`1` 之间变化。因此有序收敛的精确条件是 $`\Re s>0`，绝对收敛横坐标则等于频率的上指数密度。

这说明给定频率列后，两个横坐标之差的密度上界可以达到。对普通级数的对数频率，两个横坐标分别为 $`0,1`。

{docstring AnalyticNumberTheory.DirichletSeries.DirichletFrequency.alternating_convergesAt_iff}

{docstring AnalyticNumberTheory.DirichletSeries.DirichletFrequency.alternating_abscissae}

{docstring AnalyticNumberTheory.DirichletSeries.DirichletFrequency.alternating_logarithmic_abscissae}

# 用交错余项控制收敛横坐标
%%%
tag := "alternating-amplitude-abscissa"
file := "alternating-amplitude-abscissa"
%%%

取 $`a_n=(-1)^nw_n`，其中实数列 $`w_n` 单调下降到零。在原点，前 $`N` 项之后的余项模长至多为 $`w_N`。若最终有 $`w_N\le Ce^{r\lambda_N}`，用余项形式的 Cahen 公式得到 $`\sigma_c\le r`。

若对于任意实数 $`r`，最终都有 $`w_N\le e^{r\lambda_N}`，则 $`\sigma_c=-\infty`。

{docstring AnalyticNumberTheory.DirichletSeries.DirichletFrequency.alternatingWeight}

{docstring AnalyticNumberTheory.DirichletSeries.DirichletFrequency.norm_alternatingWeight}

{docstring AnalyticNumberTheory.DirichletSeries.DirichletFrequency.alternatingWeight_remainder}

{docstring AnalyticNumberTheory.DirichletSeries.DirichletFrequency.abscissa_alternatingWeight_le}

{docstring AnalyticNumberTheory.DirichletSeries.DirichletFrequency.abscissa_alternatingWeight_eq_bot}

# 双对数频率的绝对收敛判别
%%%
tag := "double-logarithmic-frequencies"
file := "double-logarithmic-frequencies"
%%%

令 $`m=n+3`，采用 $`\lambda_n=\log\log m`。从 $`3` 开始，所有频率都为正。若 $`|a_n|=m^{-p}`，则在 $`s=\sigma+it` 处的绝对值级数为

$$`\sum_{m\ge3}m^{-p}(\log m)^{-\sigma}.`

当 $`p>1` 时处处绝对收敛，$`p<1` 时处处不绝对收敛。若 $`p=1`，则恰在 $`\sigma>1` 时绝对收敛。

{docstring AnalyticNumberTheory.DirichletSeries.DirichletFrequency.doubleLogarithmic}

{docstring AnalyticNumberTheory.DirichletSeries.DirichletFrequency.exp_doubleLogarithmic}

{docstring AnalyticNumberTheory.DirichletSeries.DirichletFrequency.doubleLogarithmic_absConvergesAt_iff}

{docstring AnalyticNumberTheory.DirichletSeries.DirichletFrequency.doubleLogarithmic_absoluteAbscissa_eq_top}

{docstring AnalyticNumberTheory.DirichletSeries.DirichletFrequency.doubleLogarithmic_absoluteAbscissa_eq_one}

{docstring AnalyticNumberTheory.DirichletSeries.DirichletFrequency.doubleLogarithmic_absoluteAbscissa_eq_bot}

# 双对数频率的无穷密度
%%%
tag := "double-log-infinite-density"
file := "double-log-infinite-density"
%%%

给双对数频率配上常系数 $`1`。幂与对数级数判别表明绝对收敛横坐标是 $`+\infty`，因此这列频率的上指数密度为 $`+\infty`。

换成交错符号，模长保持不变，而系数部分和有界。于是 $`\sigma_c=0` 且 $`\sigma_a=+\infty`。

{docstring AnalyticNumberTheory.DirichletSeries.DirichletFrequency.doubleLogarithmic_exponentDensity}

{docstring AnalyticNumberTheory.DirichletSeries.DirichletFrequency.doubleLogarithmic_alternating_abscissae}

# 交错幂系数的处处有序收敛
%%%
tag := "alternating-double-log-entire"
file := "alternating-double-log-entire"
%%%

对 $`m=n+3`，取系数 $`(-1)^mm^{-p}` 与频率 $`\log\log m`。若 $`p>0`，则对每个固定的 $`r\in\mathbb R`，充分大的 $`m` 都有

$$`m^{-p}\le(\log m)^r=e^{r\lambda_n}.`

交错余项估计因而给出 $`\sigma_c=-\infty`。从下标 $`n` 换到 $`m=n+3` 只使交错符号整体变号，不影响有序收敛。

{docstring AnalyticNumberTheory.DirichletSeries.DirichletFrequency.ConvergesAt.neg}

{docstring AnalyticNumberTheory.DirichletSeries.DirichletFrequency.alternatingPower}

{docstring AnalyticNumberTheory.DirichletSeries.DirichletFrequency.norm_alternatingPower}

{docstring AnalyticNumberTheory.DirichletSeries.DirichletFrequency.eventually_power_le_exp_doubleLogarithmic}

{docstring AnalyticNumberTheory.DirichletSeries.DirichletFrequency.alternatingPower_abscissa}

# 两个相反的无穷收敛横坐标
%%%
tag := "opposite-infinite-abscissae"
file := "opposite-infinite-abscissae"
%%%

若 $`0<p<1`，双对数频率与交错幂系数组成的级数在整个复平面上按序收敛，但处处不绝对收敛。取 $`p=1/2`，得到一个具体例子

$$`\sum_{m\ge3}\frac{(-1)^m}{\sqrt m\,(\log m)^s},\qquad
\sigma_c=-\infty,\quad \sigma_a=+\infty.`

当 $`p=1` 时有序横坐标不变，绝对横坐标降到 $`1`。当 $`p>1` 时两者都为 $`-\infty`。

{docstring AnalyticNumberTheory.DirichletSeries.DirichletFrequency.alternatingPower_abscissae_of_lt_one}

{docstring AnalyticNumberTheory.DirichletSeries.DirichletFrequency.alternatingPower_half_abscissae}

{docstring AnalyticNumberTheory.DirichletSeries.DirichletFrequency.alternatingPower_one_abscissae}

{docstring AnalyticNumberTheory.DirichletSeries.DirichletFrequency.alternatingPower_abscissae_of_one_lt}

# 双对数频率下振幅不衰减的情形
%%%
tag := "double-log-growing-amplitudes"
file := "double-log-growing-amplitudes"
%%%

系数为 $`(-1)^m m^{-p}` 时，$`p=0` 对应常振幅交错符号，有序收敛横坐标等于零。

若 $`p<0`，则任何固定次的对数衰减都抵不过振幅的幂次增长。对每个复数 $`s`，项的模最终至少为 $`1`，因此两个横坐标都是 $`+\infty`。

{docstring AnalyticNumberTheory.DirichletSeries.DirichletFrequency.alternatingPower_zero_abscissae}

{docstring AnalyticNumberTheory.DirichletSeries.DirichletFrequency.alternatingPower_not_convergesAt_of_neg}

{docstring AnalyticNumberTheory.DirichletSeries.DirichletFrequency.alternatingPower_abscissae_of_neg}

# 阶乘与倒阶乘的收敛横坐标
%%%
tag := "factorial-abscissae"
file := "factorial-abscissae"
%%%

设两列系数满足 $`a_nb_n=1` 对充分大的 $`n` 成立。若同一频率下相应级数分别在 $`s` 和 $`-s` 收敛，则两个通项都趋于零，而它们的乘积最终为 $`1`，矛盾。

普通级数中，$`n^{-\sigma}/n!\le (e^{|\sigma|})^n/n!`，故倒阶乘系数给出处处绝对收敛的级数。由上述乘积判别，阶乘系数给出处处发散的级数。

{docstring AnalyticNumberTheory.DirichletSeries.DirichletFrequency.ConvergesAt.not_reciprocal_neg}

{docstring AnalyticNumberTheory.DirichletSeries.DirichletFrequency.logarithmic_absConvergesAt_inv_factorial}

{docstring AnalyticNumberTheory.DirichletSeries.DirichletFrequency.reciprocal_factorial_abscissae}

{docstring AnalyticNumberTheory.DirichletSeries.DirichletFrequency.factorial_abscissae}

# 从实轴上的函数值恢复系数
%%%
tag := "general-dirichlet-uniqueness"
file := "general-dirichlet-uniqueness"
%%%

在{ref "general-dirichlet-convergence"}[广义 Dirichlet 级数]中，各指数严格递增。在实轴上取 $`t\to+\infty`，减去前 $`n` 项后，首个尚未减去的指数为 $`\lambda_n`。乘以 $`e^{t\lambda_n}`，所得极限就是对应系数。

$$`a_n=\lim_{t\to+\infty}e^{t\lambda_n}
  \left(F(t)-\sum_{k<n}a_k e^{-t\lambda_k}\right).`

{docstring DirichletFrequency.tendsto_coefficient}

例如 $`F(t)=2+3e^{-\sqrt{2}\,t}`，先令 $`t\to+\infty` 得到常数项 $`2`，再把 $`F(t)-2` 乘以 $`e^{\sqrt{2}\,t}` 即得 $`3`。一般情形由下一指数 $`\lambda_{n+1}` 控制剩余项。由此可以在任意趋于正无穷的实数列上逐项比较两个具有相同指数的级数。

{docstring DirichletFrequency.ConvergesAt.real_remainder}

{docstring DirichletFrequency.eq_of_sum_eq_on_seq}

# 不同指数列的唯一性
%%%
tag := "uniqueness-of-exponents"
file := "uniqueness-of-exponents"
%%%

设 $`A(s)=\sum_n a_ne^{-\lambda_n s}` 和 $`B(s)=\sum_m b_me^{-\mu_m s}` 各自至少在一个实数点有序收敛。和函数能确定哪些指数和系数？对每个实数 $`u`，将 $`c_A(u)` 定义成指数 $`u` 处的系数。若 $`u` 没有出现在指数列中，则取 $`c_A(u)=0`。

{docstring DirichletFrequency.coefficientAt}

若存在实数列 $`t_k\to+\infty`，使得充分大的 $`k` 满足 $`A(t_k)=B(t_k)`，则每个实数 $`u` 都满足 $`c_A(u)=c_B(u)`。若两个展开列出的系数全部非零，由于指数严格递增，两列指数和系数便逐项相同。

{docstring DirichletFrequency.coefficientAt_eq_of_sum_eq}

{docstring DirichletFrequency.exponents_and_coefficients_eq_of_nonzero}

证明时固定截点 $`U`，合并两列中不超过 $`U` 的有限多个指数。若系数有差异，记其中最小的指数为 $`v`。两式之差乘以 $`e^{vt}` 后，更大指数的项趋于零。截点以上的余项也趋于零，因为每列第一个遗漏的指数都严格大于 $`U`。这样取得的极限既等于零，又等于 $`c_A(v)-c_B(v)`，得到矛盾。

{docstring DirichletFrequency.ConvergesAt.tendsto_scaled_cutoff_remainder}

例如 $`\sum_{n\ge1}e^{-2ns}` 可以用所有正整数作指数，并在奇数处填零。两种写法在每个实截点纳入的项数可以不同，截断和始终相等。一般地，实指数上的系数函数相同，两种表示就有相同的收敛点、和函数、有序收敛横坐标与绝对收敛横坐标。

{docstring DirichletFrequency.summatory_eq_of_coefficientAt_eq}

{docstring DirichletFrequency.convergesAt_iff_of_coefficientAt_eq}

{docstring DirichletFrequency.abscissae_eq_of_coefficientAt_eq}

# 竖直线上的系数反演与二次均值
%%%
tag := "general-dirichlet-vertical-means"
file := "vertical-means"
%%%

固定一条绝对收敛线 $`\Re s=\sigma`，令 $`s=\sigma+it`。第 $`n` 项的高度因子是 $`e^{-i\lambda_n t}`。若要读出频率 $`u` 的系数，可先乘以 $`e^{us}`，再取从 $`-T` 到 $`T` 的积分平均。此时各项的频率变为 $`u-\lambda_n`。

{docstring DirichletFrequency.AbsConvergesAt.vertical_expansion}

一个频率 $`r` 的平均值为 $`\sin(rT)/(rT)`，在 $`r=0` 处取值为 $`1`。这个核的绝对值至多为 $`1`。当 $`T\to\infty` 时，每个非零频率的平均趋于零，绝对可和性允许逐项取极限。

{docstring AnalyticNumberTheory.AnalyticTools.symmetricMean_exp}

{docstring AnalyticNumberTheory.AnalyticTools.tendsto_symmetricMean_expansion}

因此当 $`u=\lambda_k` 时，

$$`a_k=\lim_{T\to\infty}\frac{1}{2T}\int_{-T}^{T}
 F(\sigma+it)e^{\lambda_k(\sigma+it)}\,dt.`

当 $`u` 不在指数列中时，极限为零。这里固定的是一条{ref "dirichlet-frequency-density"}[绝对收敛线]，即使恰好在绝对收敛半平面的边界，只要该线上的级数绝对收敛，公式仍然成立。

{docstring DirichletFrequency.tendsto_vertical_frequency_mean}

{docstring DirichletFrequency.tendsto_vertical_coefficient}

对具有相同频率的两个级数，把 $`F_a(\sigma+it)` 乘以 $`\overline{F_b(\tau+it)}`。展开后配对 $`(n,m)` 的振荡频率是 $`\lambda_m-\lambda_n`，所以均值只保留 $`n=m` 的项。两条绝对收敛线可以独立选择。

{docstring DirichletFrequency.tendsto_vertical_mixed_mean}

取同一级数和同一条线，便得到

$$`\lim_{T\to\infty}\frac{1}{2T}\int_{-T}^{T}|F(\sigma+it)|^2\,dt
 =\sum_{n\ge0}|a_n|^2e^{-2\sigma\lambda_n}.`

例如 $`F(s)=2+3e^{-\sqrt{2}s}` 的二次均值是 $`4+9e^{-2\sqrt{2}\sigma}`。交叉项在对称平均中趋于零。

{docstring DirichletFrequency.tendsto_vertical_mean_square}

# 远离零频率的指数级数积分
%%%
tag := "interval-integrals-with-a-frequency-gap"
file := "interval-integrals-with-a-frequency-gap"
%%%

若 $`r\ne0`，直接求原函数给出 $`|\int_a^b e^{irt}\,dt|\le 2/|r|`。若指数级数绝对收敛，且每个频率的绝对值至少为 $`\delta>0`，则逐项积分后的上界为 $`(2/\delta)\sum_j|c_j|`。界与积分区间的长度、位置和方向均无关。

{docstring AnalyticNumberTheory.AnalyticTools.norm_integral_exp_frequency_le}

{docstring AnalyticNumberTheory.AnalyticTools.norm_integral_exponentialSeries_le_of_gap}

# 绝对收敛指数级数的带权积分
%%%
tag := "weighted-integrals-of-exponential-series"
file := "weighted-integrals-of-exponential-series"
%%%

设 $`\sum_j|c_j|<\infty`，权函数 $`w` 在积分区间上可积。把 $`w(t)\sum_jc_je^{i\omega_jt}` 逐项积分，可将整体估计化为单个频率的问题。若每个带权指数积分的模都至多为 $`H`，则整体积分的模至多为 $`H\sum_j|c_j|`。频率可以重复，区间也可以反向。

{docstring AnalyticNumberTheory.AnalyticTools.hasSum_weighted_exponential_integrals}

{docstring AnalyticNumberTheory.AnalyticTools.norm_integral_weighted_exponentialSeries_le}

# 移动区间上的系数反演与混合均值
%%%
tag := "moving-vertical-means"
file := "moving-vertical-means"
%%%

在{ref "general-dirichlet-vertical-means"}[竖直均值公式]中，积分区间可以随参数移动。设 $`L=Y-X>0`、$`m=(X+Y)/2`。单个频率的平均为

$$`\frac1L\int_X^Y e^{irt}\,dt=e^{irm}\operatorname{sinc}(rL/2).`

其中 $`\operatorname{sinc} v=\sin(v)/v`，在零点取值为 $`1`。平移只改变模长为一的相位。只要 $`Y-X\to\infty`，每个非零频率的均值都趋于零。因此以下公式可以用于 $`[T^2,T^2+T]`，也可以用于对称区间。

{docstring AnalyticNumberTheory.AnalyticTools.intervalMean_exp}

{docstring AnalyticNumberTheory.AnalyticTools.tendsto_intervalMean_expansion}

若 $`A(s)=\sum_n a_ne^{-\lambda_n s}` 在 $`\Re s=\sigma` 上绝对收敛，令 $`s=\sigma+it`，则 $`A(s)e^{\lambda_k s}` 的移动区间均值趋于 $`a_k`。换成序列以外的实频率，均值趋于零。

{docstring DirichletFrequency.tendsto_vertical_interval_frequency_mean}

{docstring DirichletFrequency.tendsto_vertical_interval_coefficient}

再取 $`B(s)=\sum_j b_je^{-\mu_j s}`，它在 $`\Re s=\tau` 上绝对收敛。乘积 $`A(\sigma+it)B(\tau-it)` 中的高度频率为 $`\mu_j-\lambda_n`，于是

$$`\frac1L\int_X^Y A(\sigma+it)B(\tau-it)\,dt
 \longrightarrow \sum_{\lambda_n=\mu_j}a_n b_j e^{-(\sigma+\tau)\lambda_n}.`

两个指数集合互不相交时，极限为零。若两列指数相同，严格递增性使 $`\lambda_n=\lambda_j` 等价于 $`n=j`，右侧化为单一对角和。取第二列系数为第一列系数的复共轭且 $`\tau=\sigma`，便得到 $`|A(\sigma+it)|^2` 的均值。

{docstring DirichletFrequency.tendsto_vertical_interval_matching_mean}

{docstring DirichletFrequency.tendsto_vertical_interval_bilinear_mean}

{docstring DirichletFrequency.tendsto_vertical_interval_mean_square}

# 竖直增长阶与右半平面的无零性
%%%
tag := "general-vertical-growth"
file := "general-vertical-growth"
%%%

设 $`A(s)=\sum_{n\ge0}a_ne^{-\lambda_n s}` 的有序收敛横坐标是 $`\sigma_c`。固定 $`\beta>\sigma_c`。对每个 $`\varepsilon>0`，存在只依赖于级数、$`\beta` 和 $`\varepsilon` 的高度 $`T`，使得

$$`\Re s\ge\beta,\quad |\Im s|\ge T \quad\Longrightarrow\quad |A(s)|\le\varepsilon|\Im s|.`

实部可以随高度一起变化。证明先在 $`\sigma_c<r<\beta` 处作 Abel 求和，用 $`K(1+|\Im s|)e^{-(\beta-r)\lambda_n}` 控制余项。先选取截断位置使指数因子足够小，再提高 $`T`，有限部分和对高度的贡献就可忽略。

{docstring DirichletFrequency.ConvergesAt.uniform_vertical_remainder}

{docstring DirichletFrequency.uniform_sublinear_vertical_growth}

在竖直线 $`\Re s=\sigma` 上，把满足 $`A(\sigma+it)=O((|t|+2)^u)` 的非负指数 $`u` 的下确界记作 $`\mu(\sigma)`。在 $`\sigma>\sigma_c` 上，$`0\le\mu(\sigma)\le1`。对竖直带应用 Phragmén–Lindelöf 定理得到凸性，因此增长阶连续。在右侧无界的区间上，有上界的凸函数必定单调不增。凡是绝对收敛的竖直线都有 $`\mu(\sigma)=0`，其中也包括恰好绝对收敛的边界线。

{docstring DirichletFrequency.verticalOrder_sum_le_one}

{docstring DirichletFrequency.convexOn_verticalOrder_sum}

{docstring DirichletFrequency.continuousOn_verticalOrder_sum}

{docstring DirichletFrequency.antitoneOn_verticalOrder_sum}

{docstring DirichletFrequency.verticalOrder_sum_eq_zero}

若级数在某点绝对收敛，记 $`P_n(s)=\sum_{j<n}a_je^{-\lambda_j s}`。当 $`\Re s\to+\infty` 时，$`e^{\lambda_n s}(A(s)-P_n(s))\to a_n`，虚部可以任意变化。若 $`a_k` 是首个非零系数，则在某个右半平面内有

$$`|A(s)|\ge \tfrac12 |a_k|e^{-\lambda_k\Re s}>0.`

例如 $`A(s)=\zeta(s)-1` 的首项是 $`2^{-s}`，所以在实部充分大时，所有高度都满足 $`|\zeta(s)-1|\ge 2^{-\Re s}/2`。

{docstring DirichletFrequency.AbsConvergesAt.tendsto_scaled_remainder_re_atTop}

{docstring DirichletFrequency.AbsConvergesAt.exists_halfPlane_lower_bound}

{docstring DirichletFrequency.AbsConvergesAt.exists_zeroFree_halfPlane}

# 双边幂估计与精确增长阶
%%%
tag := "vertical-two-sided-power-comparison"
file := "vertical-two-sided-power-comparison"
%%%

若一条竖直线上有 $`c|t|^\mu\le |F(\sigma+it)|\le C|t|^\mu`，其中 $`c>0`，则 $`|F(\sigma+it)|=O(|t|^\nu)` 的充分必要条件是 $`\nu\ge\mu`。这个判别允许负指数。当 $`\mu\ge0` 时，它给出按非负容许指数的下确界定义的竖直增长阶。

{docstring hasVerticalOrder_iff_of_power_bounds}

{docstring verticalOrder_eq_of_power_bounds}

# 非负阶与允许负值的增长阶
%%%
tag := "signed-order-comparison"
file := "signed-order-comparison"
%%%

竖线上的渐近估计 $`f(x+it)=O((|t|+2)^\lambda)` 与充分大高度处的显式 $`|t|^\lambda` 型界等价，即使 $`\lambda<0` 也成立。狄利克雷级数中常用的非负阶只让 $`\lambda\ge0` 参与下确界。在存在至少一个可用指数的前提下，它与{ref "signed-vertical-order"}[允许负值的增长阶]满足
$$`\mu_+(x)=\max(0,\mu_f(x)).`

因此只在带域上下两端要求全纯性、连续性和共同的幂界，就足以推出非负阶的凸性。若模与 $`|t|^\lambda` 有双边比较，带符号的阶恰为 $`\lambda`。

{docstring AnalyticNumberTheory.DirichletSeries.hasHeightPower_iff_hasVerticalOrder}

{docstring AnalyticNumberTheory.DirichletSeries.verticalOrder_eq_truncated}

{docstring AnalyticNumberTheory.DirichletSeries.signedVerticalOrder_eq_of_power_bounds}

{docstring AnalyticNumberTheory.DirichletSeries.convexOn_verticalOrder_of_high_strip}

# 实数幂与指数函数的竖线增长阶
%%%
tag := "vertical-orders-powers-and-exponentials"
file := "vertical-orders-powers-and-exponentials"
%%%

若 $`|F(s)|=|s|^\lambda`，则 $`|t|\le|x+it|\le2|t|` 在高处给出双边比较。负指数时两个不等号随取幂而反向，但增长阶仍为 $`\lambda`。这包括主值实数幂和所有整数幂。

沿固定竖线，$`|e^s|=e^x`，增长阶恰为零。相比之下，$`|e^{s^2}|=e^{x^2-t^2}`，增长阶为 $`-\infty`。

{docstring AnalyticNumberTheory.DirichletSeries.signedVerticalOrder_of_norm_rpow}

{docstring AnalyticNumberTheory.DirichletSeries.signedVerticalOrder_cpow_real}

{docstring AnalyticNumberTheory.DirichletSeries.signedVerticalOrder_zpow}

{docstring AnalyticNumberTheory.DirichletSeries.signedVerticalOrder_exp}

{docstring AnalyticNumberTheory.DirichletSeries.signedVerticalOrder_exp_sq}

# 逐带多项式控制与增长阶的凸性
%%%
tag := "global-vertical-order-convexity"
file := "global-vertical-order-convexity"
%%%

若整函数在每个固定闭竖直带上都满足一个多项式增长估计，则其竖直增长阶在整个实轴上是凸函数。证明把 Phragmén–Lindelöf 插值用于任意三个实部，再比较两条相邻割线的斜率。各带可以使用不同的常数和幂指数。

{docstring convexOn_verticalOrder_of_strip_power}

# 广义 Dirichlet 级数的逐项微分
%%%
tag := "general-dirichlet-derivatives"
file := "termwise-derivatives"
%%%

频率 $`\lambda_n` 的指数项每求一次导数，就多出一个因子 $`-\lambda_n`。在{ref "general-dirichlet-convergence"}[有序收敛的开半平面]内，这给出任意阶导数的展开

$$`F^{(k)}(s)=\sum_{n\ge0}(-\lambda_n)^k a_n e^{-\lambda_n s}.`

{docstring DirichletFrequency.iteratedDeriv_sum}

先对有限部分和求导，再用全纯函数序列的局部一致收敛把导数传到极限。每一阶加权部分和都在原来的开半平面内局部一致收敛。

{docstring DirichletFrequency.tendstoLocallyUniformlyOn_weighted_partialSum}

# 有限项改动与收敛横坐标
%%%
tag := "finite-coefficient-changes"
file := "finite-coefficient-changes"
%%%

若两列系数从第 $`m` 项起相同，它们在同一点的部分和之差从截点 $`m` 起保持不变。因此逐点的有序收敛性不变，通常收敛横坐标和绝对收敛横坐标也都不变。应用这一事实可以先移去零频率的项，再讨论积分。

{docstring AnalyticNumberTheory.DirichletSeries.DirichletFrequency.partialSum_sub_const_of_tail_eq}

{docstring AnalyticNumberTheory.DirichletSeries.DirichletFrequency.ConvergesAt.congr}

{docstring AnalyticNumberTheory.DirichletSeries.DirichletFrequency.abscissa_congr}

{docstring AnalyticNumberTheory.DirichletSeries.DirichletFrequency.absoluteAbscissa_congr}

{docstring AnalyticNumberTheory.DirichletSeries.DirichletFrequency.abscissa_neg}

# 水平射线上的指数衰减
%%%
tag := "horizontal-ray-decay"
file := "horizontal-ray-decay"
%%%

设 $`S_N(s)=\sum_{n<N}a_ne^{-\lambda_n s}`，所有非零系数的频率满足 $`\lambda_n\ge\delta>0`。若 $`\|S_k(s)\|\le C` 对 $`k\le N` 成立，则
$$`|S_N(s+t)|\le Ce^{-\delta t}\qquad(t\ge0).`
把 $`e^{-t\max(\delta,\lambda_n)}` 作为递减权代入分部求和。改动的权只作用在零系数上。若级数在 $`s` 有序收敛，就可选取对所有 $`N` 有效的同一个 $`C`，并对极限函数得到相同的界。

{docstring AnalyticNumberTheory.DirichletSeries.DirichletFrequency.term_add_real}

{docstring AnalyticNumberTheory.DirichletSeries.DirichletFrequency.norm_partialSum_add_real_le}

{docstring AnalyticNumberTheory.DirichletSeries.DirichletFrequency.ConvergesAt.exists_ray_bound}

{docstring AnalyticNumberTheory.DirichletSeries.DirichletFrequency.ConvergesAt.norm_sum_add_real_le}

# 对广义级数沿水平射线逐项积分
%%%
tag := "general-horizontal-ray-integral"
file := "general-horizontal-ray-integral"
%%%

考虑 $`D(s)=\sum_n a_ne^{-\lambda_n s}`。若 $`\lambda_0=0`，要求 $`a_0=0`。频率严格递增，因此所有非零项的频率与零有正距离。有限和可以逐项积分，单项满足
$$`\int_0^\infty a_ne^{-\lambda_n(s+t)}\,dt=\frac{a_n}{\lambda_n}e^{-\lambda_n s}\qquad(\lambda_n>0).`
当起点级数仅有序收敛时，部分和仍有共同可积上界 $`Ce^{-\delta t}`。控制收敛定理遂给出各截断积分的极限。

{docstring AnalyticNumberTheory.DirichletSeries.DirichletFrequency.divFrequency}

{docstring AnalyticNumberTheory.DirichletSeries.DirichletFrequency.exists_frequency_gap}

{docstring AnalyticNumberTheory.DirichletSeries.DirichletFrequency.integral_partialSum_ray}

{docstring AnalyticNumberTheory.DirichletSeries.DirichletFrequency.ConvergesAt.integrable_tendsto_integral_ray}

# 积分级数的收敛与定量估计
%%%
tag := "integrated-series-bound"
file := "integrated-series-bound"
%%%

设常数项为零，且广义 Dirichlet 级数在 $`s` 有序收敛。除以频率后得到的级数在 $`s` 仍收敛，而且
$$`\lim_{T\to\infty}\int_0^T D(s+t)\,dt
 =\int_0^\infty D(s+t)\,dt
 =\sum_{\lambda_n>0}\frac{a_n}{\lambda_n}e^{-\lambda_n s}.`
如果所有起点部分和的模不超过 $`C`，而非零项的频率都至少为 $`\delta>0`，则这个值的模不超过 $`C/\delta`。这里允许 $`s` 在收敛边界上。

{docstring AnalyticNumberTheory.DirichletSeries.DirichletFrequency.ConvergesAt.divFrequency}

{docstring AnalyticNumberTheory.DirichletSeries.DirichletFrequency.ConvergesAt.integral_ray}

{docstring AnalyticNumberTheory.DirichletSeries.DirichletFrequency.ConvergesAt.tendsto_integral_ray}

{docstring AnalyticNumberTheory.DirichletSeries.DirichletFrequency.ConvergesAt.norm_divFrequency_sum_le}

# 微分和积分保持两种收敛横坐标
%%%
tag := "frequency-calculus-abscissae"
file := "frequency-calculus-abscissae"
%%%

逐项微分把 $`a_n` 换成 $`-\lambda_n a_n`。逆向操作是除以频率并改变符号，至多遗失一个零频率项。逐项微分和积分各自都不会把收敛横坐标向右推，因此
$$`\sigma_c\big((-\lambda_n)^ka_n\big)=\sigma_c(a)
 =\sigma_c\big(a_n/\lambda_n\big).`
在零频率处将商约定为零。取系数的模即可得到绝对收敛横坐标的相同结论。这里讨论的是横坐标，边界线上的收敛性仍可能改变。

{docstring AnalyticNumberTheory.DirichletSeries.DirichletFrequency.abscissa_divFrequency}

{docstring AnalyticNumberTheory.DirichletSeries.DirichletFrequency.abscissa_mul_frequency}

{docstring AnalyticNumberTheory.DirichletSeries.DirichletFrequency.abscissa_frequencyPower}

{docstring AnalyticNumberTheory.DirichletSeries.DirichletFrequency.absoluteAbscissa_divFrequency}

{docstring AnalyticNumberTheory.DirichletSeries.DirichletFrequency.absoluteAbscissa_frequencyPower}

# 普通 Dirichlet 级数的水平积分
%%%
tag := "ordinary-horizontal-ray-integral"
file := "ordinary-horizontal-ray-integral"
%%%

设 $`D_f(s)=\sum_{n\ge1}f(n)n^{-s}` 在 $`s` 依自然顺序收敛，且 $`f(1)=0`。取频率 $`\log n`，正频率的最小值为 $`\log 2`，因此
$$`\int_0^\infty D_f(s+t)\,dt=\sum_{n\ge2}\frac{f(n)}{\log n}\,n^{-s}.`
左边沿水平射线积分，积分绝对收敛。公式适用于整个开收敛半平面，也适用于边界上的每个收敛点。若 $`f(1)\ne0`，应用公式前应先减去常数项。

{docstring AnalyticNumberTheory.DirichletSeries.divLog}

{docstring AnalyticNumberTheory.DirichletSeries.DirichletConvergesAt.div_log}

{docstring AnalyticNumberTheory.DirichletSeries.DirichletConvergesAt.integrableOn_ray}

{docstring AnalyticNumberTheory.DirichletSeries.DirichletConvergesAt.integral_ray}

{docstring AnalyticNumberTheory.DirichletSeries.DirichletConvergesAt.tendsto_integral_ray}

{docstring AnalyticNumberTheory.DirichletSeries.integral_ray_dirichletSum}

# 普通 Dirichlet 级数的各阶导数
%%%
tag := "ordinary-iterated-derivatives"
file := "ordinary-iterated-derivatives"
%%%

在 $`\Re s>\sigma_c(f)` 内可以任意次逐项微分，有
$$`D_f^{(k)}(s)=\sum_{n\ge1}(-\log n)^k f(n)n^{-s}.`
乘以 $`(-\log n)^k` 或在 $`n\ge2` 时除以 $`\log n`，都精确保留通常收敛横坐标与绝对收敛横坐标。这里只要求原级数在起点的实部左侧某处收敛。

{docstring AnalyticNumberTheory.DirichletSeries.logDerivativeCoeff}

{docstring AnalyticNumberTheory.DirichletSeries.iteratedDeriv_dirichletSum}

{docstring AnalyticNumberTheory.DirichletSeries.abscissaOfConvergence_divLog}

{docstring AnalyticNumberTheory.DirichletSeries.abscissaOfAbsConv_divLog}

{docstring AnalyticNumberTheory.DirichletSeries.abscissaOfConvergence_logDerivativeCoeff}

{docstring AnalyticNumberTheory.DirichletSeries.abscissaOfAbsConv_logDerivativeCoeff}

# 有限 Dirichlet 多项式的各阶导数
%%%
tag := "finite-polynomial-derivatives"
file := "finite-polynomial-derivatives"
%%%

对 $`P(s)=\sum_{n\le M}a_n n^{-s}` 求 $`k` 次导数，第 $`n` 项的系数变为 $`(-\log n)^k a_n`。若 $`|a_n|\le1`，其模可由 $`\log^k(M+1)\sum_{n\le M}n^{-\sigma}` 控制，其中 $`\sigma=\operatorname{Re}s`。

{docstring hasDerivAt_dirichletPoly}

{docstring iteratedDeriv_dirichletPoly}

{docstring norm_iteratedDeriv_dirichletPoly_le}

# 正系数级数的 Landau 奇点定理
%%%
tag := "landau-general-dirichlet"
file := "landau-singularity"
%%%

设 $`a_n\ge0`。在实轴上，各项同号，因此有序收敛与绝对收敛具有相同的横坐标。在有限的收敛横坐标 $`\sigma_c` 处，和函数必有奇点。这里的结论也排除了与右半平面上的和函数相符的任何圆盘全纯延拓。

{docstring DirichletFrequency.absoluteAbscissa_eq_of_nonneg}

设级数在 $`\Re s>\sigma` 内收敛，并且能延拓到以 $`\sigma` 为中心、半径为 $`r` 的开圆盘。取实数 $`x<c`，其中 $`c>\sigma`，在 $`c` 处向左展开 Taylor 级数。由{ref "general-dirichlet-derivatives"}[逐项微分]，Taylor 展开中每个频率对第 $`k` 项的贡献为

$$`a_n e^{-c\lambda_n}\frac{((c-x)\lambda_n)^k}{k!}.`

{docstring DirichletFrequency.hasSum_taylorMoment_frequency}

这些数非负。对 $`k` 求和得到 $`a_n e^{-x\lambda_n}`，于是 Taylor 级数的收敛给出原级数在 $`x` 处的绝对收敛。令 $`c` 从右方趋于 $`\sigma`，可使 $`x` 遍历圆盘内的左半段。因此 $`\sigma_a\le\sigma-r`，而且和函数在整个开圆盘上与给定的延拓相等。取 $`\sigma=\sigma_c` 就得到矛盾。

{docstring DirichletFrequency.landau_absoluteAbscissa_le}

{docstring DirichletFrequency.landau_eqOn_ball}

有限个任意复系数只贡献一个整的指数多项式。去掉这些项后，以上奇点结论适用于最终为非负实数的系数。例如 $`\sum_{n\ge0}2^{-ns}=1/(1-2^{-s})` 的收敛横坐标为零。改变有限个系数，在 $`s=0` 的极点仍然存在。

{docstring DirichletFrequency.sum_tail_eq_sub}

{docstring DirichletFrequency.no_continuation_of_eventually_nonneg}

# 指数平滑与 Ramachandra 公式
%%%
tag := "ramachandra-smoothing"
file := "ramachandra-smoothing"
%%%

对 $`F(s)=\sum a_n n^{-s}`，用 Gamma 函数的 Mellin 反演在每一项引入权 $`e^{-n/X}`。设 $`X>0`，在右侧绝对收敛线上，以 $`F(s+w)\Gamma(w)X^w` 的积分表示这个平滑和。

{docstring hasSum_exponentiallySmoothed}

设在左侧直线 $`\Re w=l` 上有函数方程 $`F(s+w)=\psi(s+w)G(1-s-w)`，其中 $`-1<l<0` 且对偶级数在该线上绝对收敛。把对偶级数截为前 $`N` 项和尾和。若 $`F` 和 $`\psi` 在各自移动的带域内全纯且沿竖直方向至多按多项式增长，分别移动积分线便得到平滑和、有限对偶和与两个余项积分之间的恒等式。两条右侧积分线可独立选取。移动时越过 $`\Gamma(w)` 在零点的极点，这解释了公式中 $`F(s)` 和有限对偶和的来源。

{docstring ramachandra_smoothed_functional_equation}

# 有限阶极点对平滑公式的贡献
%%%
tag := "ramachandra-polar-residue"
file := "polar-remainder"
%%%

若围道越过 $`F` 在 $`q` 处的极点，设其阶数至多为 $`k+1`。在平移坐标 $`w` 中，极点位于 $`p=q-s`。将被积函数乘以 $`(w-p)^{k+1}` 后，取其在 $`p` 处的 $`k` 阶导数，再除以 $`k!`，即为{ref "ramachandra-smoothing"}[两条围道公式]中要扣除的留数。

{docstring ramachandra_smoothed_functional_equation_with_pole}

设 $`H=1+|\Im(q-s)|`。在定理给定的紧实部区间内，当 $`1\le X\le H^A` 时，留数对每个自然数 $`m` 均为 $`O(H^{-m})`。同一常数适用于所有对偶截断长度 $`N`。

{docstring gammaSmoothingResidue_rapid_decay}

{docstring ramachandra_smoothed_functional_equation_error}

# Möbius 部分和的无条件估计
%%%
tag := "mertens-unconditional-cancellation"
file := "mertens-cancellation"
%%%

{index}[Mertens 函数]令 $`M(x)=\sum_{n\le x}\mu(n)`。存在绝对常数 $`C,\gamma>0`，使得对充分大的实数 $`x` 有
$`|M(x)|\le Cx\exp(-\gamma\sqrt{\log x})`。这个估计来自 ζ 函数的经典无零区，对零点是否都在临界线上没有要求。

{docstring AnalyticNumberTheory.RiemannZeta.mertensM_exp_sqrt_log_bound}

在 $`\Re s>1`，Möbius 级数的和为 $`1/\zeta(s)`。将它写成 $`(s-1)/((s-1)\zeta(s))`，在 $`s=1` 处可直接读出解析延拓的值为零。对半整数截点使用{ref "perron-half-integer-rectangles"}[Perron 截断和矩形移线]，再取 $`T=\exp(\sqrt{\log x})`，左侧积分和截断误差便同时得到指数衰减因子。对一般实数截点，取 $`\lfloor x\rfloor+1/2` 即可保留同一组求和项。

{docstring AnalyticNumberTheory.RiemannZeta.riemannZetaInv_eq_div_zetaOne}

{ref "rh-moebius-series"}[Möbius 级数的普通收敛]进一步给出收敛横坐标与黎曼猜想的关系。

分部求和把上面的消去估计带到直线 $`\Re s=1`。由指数衰减，对每个固定的自然数 $`m`，充分大的 $`x` 都满足 $`|M(x)|\le x/(\log x)^m`。取 $`m=2`，便能对任意 $`s=1+it` 使用{ref "ordinary-abel-boundary"}[边界收敛准则]。部分和的极限为 ζ 函数的正则倒数。这条直线上的每一点都是条件收敛点。

{docstring AnalyticNumberTheory.RiemannZeta.tendsto_moebiusDirichletPartialSum_of_re_eq_one}

{docstring AnalyticNumberTheory.RiemannZeta.moebius_conditionally_converges_of_re_eq_one}

具体取 $`t=0`，便得到按自然顺序求和的恒等式 $`\sum_{n=1}^{\infty}\mu(n)/n=0`。

{docstring AnalyticNumberTheory.RiemannZeta.tendsto_sum_moebius_div_natCast}

# Dirichlet 级数在收敛边界上的 Abel 极限
%%%
tag := "ordinary-abel-boundary"
file := "abel-boundary"
%%%

{index}[Abel 边界定理]设 $`\sum a_n n^{-s}` 在点 $`s_0` 按自然次序收敛，和为 $`F(s_0)`。在其右侧沿满足 $`|s-s_0|\le K\Re(s-s_0)` 的任意固定扇形趋近 $`s_0`，都有 $`F(s)\to F(s_0)`。分部求和把右侧部分和的尾项控制在边界点尾项的 $`K` 倍以内，而有限部分和在 $`s_0` 连续。

{docstring DirichletConvergesAt.tendsto_dirichletSum_of_sector}

如何判断普通收敛能否到达边界？设 $`A(x)=\sum_{n\le x}a_n`。若 $`|A(x)|\le Cx/(\log x)^2` 对充分大的 $`x` 成立，分部求和的边界项 $`A(x)x^{-s}` 在 $`\Re s=1` 上趋于零，余下的积分由可积函数 $`C/(x(\log x)^2)` 控制。因此该直线的每一点都有普通收敛。

{docstring dirichletConvergesAt_of_coeffPartialSum_log_sq}

# 从边界点出发的闭扇形一致收敛
%%%
tag := "dirichlet-closed-sector"
file := "closed-sector"
%%%

设 $`D_N(s)=\sum_{n\le N}a_n n^{-s}` 在 $`s_0` 收敛。取 $`K\ge1`，考虑含顶点的整个扇形 $`|s-s_0|\le K\Re(s-s_0)`。若从截点 $`M` 出发的所有顶点尾和都满足 $`|D_j(s_0)-D_M(s_0)|\le B`，则扇形上每一点都有

$$`|D(s)-D_M(s)|\le KB.`

分部求和先给出同一个界对每段有限尾和成立。让右端截点趋于无穷，再在顶点使用 Cauchy 判据，就得到整个无界扇形上的一致收敛。

{docstring norm_dirichletPartialSum_sub_le_on_sector}

{docstring DirichletConvergesAt.norm_dirichletSum_sub_partialSum_le_on_sector}

{docstring DirichletConvergesAt.tendstoUniformlyOn_dirichletPartialSum_sector}

当 $`K=1` 且顶点是实数 $`\sigma_0` 时，扇形恰为实射线 $`[\sigma_0,\infty)`。此时右移不会放大一个统一的部分和界。即使只知道顶点部分和有界，也可以把这个界原样带到整条射线。

{docstring DirichletConvergesAt.tendstoUniformlyOn_dirichletPartialSum_realRay}

{docstring norm_dirichletPartialSum_le_on_realRay}
