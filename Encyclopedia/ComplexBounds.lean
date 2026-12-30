import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.LogDerivativeResidues
import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.FiniteZeroLogarithm
import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.StechkinKernel
import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.PoleSumSelection
import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.BinomialRemainder
import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.WeightedArgumentPrinciple
import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.HorizontalLogMean
import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.Jensen
import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.BorelCaratheodory
import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.HadamardThreeCircles
import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.PhragmenLindelof
import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.GaussianStripInterpolation
import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.VerticalSimpleResidues
import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.TwoRealPoles
import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.RectangleBoundaryAdd
import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.RectangleSubdivision
import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.HorizontalPerronIntegral
import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.ThreeCircles
import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.DiskLogInterpolation
import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.GaussianRectangle
import AnalyticNumberTheory.AnalyticTools.ComplexPowerIncrements
import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.JensenCircleMeans
import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.RadialCounting
import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.DiskDivisorCount
import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.ZeroPoleCounts
import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.JensenCounts
import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.NormalizedJensen
import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.JensenGrowth
import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.CaratheodorySharpness
import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.CauchyMeanCoefficients
import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.CaratheodoryCoefficients
import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.InteriorCauchyKernel
import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.ReflectedCauchyKernel
import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.CaratheodoryInterior
import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.CaratheodoryDerivatives
import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.CaratheodoryExtremal
import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.StripEquality
import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.ThreeLinesEquality
import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.AnnulusEquality
import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.ThreeCirclesWeights
import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.CircleMaxEquality
import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.ThreeCirclesEquality
import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.HalfStripGaussian
import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.HalfStripInterpolation
import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.HalfStripFamilies
import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.HalfStripBoundaryExample
import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.HalfStripHeightPowers
import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.HighStripInterpolation
import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.SignedVerticalOrder
import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.LogarithmVerticalOrder
import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.FiniteStripOrder
import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.SignedOrderConvexity
import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.RapidDecayPropagation
import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.VerticalOrderInversion
import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.ShiftedZeroCount
import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.LogarithmAtInfinity
import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.DerivativeQuotients
import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.LocalResidue
import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.ResidueCalculus
import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.RectangleResidues
import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.MeromorphicRectangle
import VersoManual

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open AnalyticNumberTheory.AnalyticTools.ComplexAnalysis

#doc (Manual) "圆盘上的零点计数与增长估计" =>
%%%
tag := "complex-bounds"
file := "complex-bounds"
%%%

{index}[Jensen 公式]设 $`f` 在半径 $`R` 的闭圆盘邻域内解析，且 $`f(z_0)\ne0`。Jensen 公式把边界上 $`\log|f|` 的圆周平均写成中心值与零点贡献之和。一个重数为 $`m` 的内点零点 $`\rho` 贡献 $`m\log(R/|\rho-z_0|)`。

{docstring jensen_formula}

若只数半径 $`r<R` 内的零点，每个零点贡献至少 $`\log(R/r)`。已知外圆上的模不超过 $`M`，便可用 $`(\log M-\log|f(z_0)|)/\log(R/r)` 控制其中互异零点的个数。

{docstring finset_card_zeros_le_sub_log_div_log}

另一种局部估计从对数导数中逐项扣除附近零点的极点。Landau 引理用边界上 $`|f(z)/f(z_0)|` 的上界控制余项。这一步见于{ref "primes-in-progressions"}[素数分布的无零矩形]的证明。

{docstring landau_logDeriv_center_le}

若已知内外两个同心圆上的最大模，Hadamard 三圆定理还给出中间圆上的界。正最大模的对数关于半径的对数具有凸性。

{docstring hadamard_three_circles_log_convex}

# 互异零点与计重零点
%%%
tag := "distinct-and-counted-zeros"
file := "distinct-and-counted-zeros"
%%%

在以 $`c` 为中心、半径为 $`r` 的闭圆盘里，$`Z(r)` 记互异零点的集合，$`n(r)` 记按重数计入的零点总数。若 $`f` 在闭圆盘邻域内全纯且 $`f(c)\ne0`，则零点集有限，而且
$$`\# Z(r)\le n(r)=\sum_{\rho\in Z(r)}\operatorname{ord}_{\rho} f.`
例如 $`(z-1)^2(z+1)` 在闭单位圆盘里有两个不同零点，计重后为三个。

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.zeroSet}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.zeroCount}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.zeroSet_finite}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.zeroCount_eq_sum_analyticOrderNatAt}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.ncard_zeroSet_le_zeroCount}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.zeroCount_mono}

# 对数距离的圆周平均
%%%
tag := "circle-mean-of-log-distance"
file := "circle-mean-of-log-distance"
%%%

点 $`a` 关于圆周的对数距离满足
$$`\frac1{2\pi}\int_0^{2\pi}\log|c+Re^{i\theta}-a|\,d\theta
=\log\max\{R,|c-a|\}.`
当 $`a` 在圆盘外时，这就是圆心处的值。当 $`a` 在盘内或圆周上时，右端等于 $`\log R`。边界情形的对数奇点仍可积，与 $`(2/\pi)\int_0^{\pi/2}\log(\sin t)\,dt=-\log 2` 有关。

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.circleAverage_log_distance}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.mean_log_sin_half_period}

# 单个半径的对数权
%%%
tag := "radial-log-kernel"
file := "radial-log-kernel"
%%%

距圆心 $`d>0` 的点在 $`t\ge d` 时进入闭圆盘。对 $`0<d\le R`，把它的计数贡献乘以 $`1/t` 后积分，得到
$$`\int_0^R \mathbf 1_{\{d\le t\}}\frac{dt}{t}=\log(R/d).`
位于外圆周的点贡献为零。圆心处的点会在全部正半径上被计入，必须单独处理。这里把 $`d=0` 的核定义为零，留待中心项补回。

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.radialLogKernel}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.integrableOn_radialLogKernel}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.integral_radialLogKernel}

# 加权计数函数的径向积分
%%%
tag := "integrating-weighted-radial-counts"
file := "integrating-weighted-radial-counts"
%%%

给定有限个半径 $`0\le d_i\le R` 和实权 $`w_i`，令 $`N(t)=\sum_{d_i\le t}w_i`。把每个点的{ref "radial-log-kernel"}[对数权]相加可得
$$`\int_0^R\frac{N(t)-N(0)}{t}\,dt=\sum_{d_i>0}w_i\log(R/d_i).`
减去 $`N(0)` 后，被积函数在靠近零的一小段区间内恒为零。多个点可以有相同半径，权也可以为负。

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.radialCount}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.radialCount_sub_div_eq}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.radialCount_integral}

# 用外圆盘的除子计算所有内圆盘
%%%
tag := "disk-divisor-radial-counts"
file := "disk-divisor-radial-counts"
%%%

把 $`f` 在外圆盘内的零点与极点放在同一个有限集合里。记 $`\nu_z` 为带符号的阶数，取满足 $`w(0)=0` 的权函数，定义
$$`N_w(t)=\sum_{|z-c|\le t} w(\nu_z).`
亚纯函数的阶数由局部行为确定，缩小圆盘只会改变哪些点被计入。因此一个固定的有限集合就能计算所有 $`0\le t\le R` 的计数，继而应用{ref "integrating-weighted-radial-counts"}[加权积分公式]。

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.diskDivisorSupport}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.mem_diskDivisorSupport}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.norm_mem_of_mem_diskDivisorSupport}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.weightedDivisorCount}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.weightedDivisorCount_eq_radialCount}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.weightedDivisorCount_integral}

# 零点、极点和带符号计数
%%%
tag := "signed-zero-and-pole-counts"
file := "signed-zero-and-pole-counts"
%%%

若 $`\nu_z` 为除子在 $`z` 处的值，则 $`\max(\nu_z,0)` 是零点重数，$`\max(-\nu_z,0)` 是极点重数。分别求和得 $`n(t),m(t)`。取倒数使除子变号，因此极点数可以复用倒数的零点计数。
$$`n(t)-m(t)=\sum_{|z-c|\le t}\nu_z.`
当 $`f` 在闭圆盘上全纯时，$`m(t)=0`。

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.poleCount}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.weightedDivisorCount_eq_sum}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.weightedDivisorCount_zero}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.zeroCount_eq_weighted}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.poleCount_eq_weighted}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.zeroCount_sub_poleCount}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.poleCount_eq_zero_of_analytic}

# 零点数和极点数的对数积分
%%%
tag := "log-integrals-of-zero-and-pole-counts"
file := "log-integrals-of-zero-and-pole-counts"
%%%

零点和极点的对数权可以分别计算。例如，记 $`\nu_z^+=\max(\nu_z,0)`，则
$$`\int_0^R\frac{n(t)-n(0)}t\,dt
=\sum_{0<|z-c|\le R}\nu_z^+\log\frac{R}{|z-c|}.`
把 $`n` 换成 $`m`、把 $`\nu_z^+` 换成 $`\max(-\nu_z,0)` 就得到极点公式。若圆心是解析的非零点，两个初始计数都为零。

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.zeroCount_integral}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.poleCount_integral}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.zeroCount_sub_poleCount_zero}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.zeroCount_poleCount_zero}

# 亚纯函数的 Jensen 公式
%%%
tag := "meromorphic-jensen-formula"
file := "meromorphic-jensen-formula"
%%%

在圆心 $`c` 附近写 $`f(z)=(z-c)^q g(z)`，其中 $`g(c)\ne0`。令 $`J(R)` 为外圆周上 $`\log|f|` 的平均值。则
$$`J(R)=\log|g(c)|+q\log R+\sum_{0<|z-c|\le R}\nu_z\log\frac{R}{|z-c|}.`
左侧允许圆周上有孤立的零点或极点。右侧圆心项既包含阶数，也包含 Laurent 展开的首个非零系数。全纯且 $`f(c)\ne0` 时，$`q=0` 且 $`g(c)=f(c)`。

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.jensen_formula_meromorphic}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.jensen_formula_integral}

# Jensen 公式的径向计数形式
%%%
tag := "radial-jensen-formula"
file := "radial-jensen-formula"
%%%

把{ref "meromorphic-jensen-formula"}[亚纯 Jensen 公式]中的带符号对数和写成积分，得到
$$`J(R)=\log|g(c)|+q\log R+\int_0^R\frac{n(t)-m(t)-q}{t}\,dt,`
其中 $`q=n(0)-m(0)`。若 $`f(z)=(z-c)^3`，那么 $`q=3`，积分恒为零，全部增长都来自 $`3\log R`。

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.jensen_formula_radial_meromorphic}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.jensen_formula_radial}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.jensen_formula_radial_analytic}

# 归一化 Jensen 公式的角积分与径向积分
%%%
tag := "normalized-jensen-angular-radial"
file := "normalized-jensen-angular-radial"
%%%

设 $`f` 在闭圆盘邻域内亚纯，在圆心处解析且 $`f(c)\ne0`。对 $`f(z)/f(c)` 应用 Jensen 公式，圆心常数消失，得到
$$`\frac1{2\pi}\int_0^{2\pi}\log\left|\frac{f(c+Re^{i\theta})}{f(c)}\right|\,d\theta
=\int_0^R\frac{n(t)-m(t)}{t}\,dt.`
证明直接对整个商应用公式。这样即使圆周穿过零点，也无需在该点拆分对数。

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.weightedDivisorCount_const_smul}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.jensen_formula_ratio}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.jensen_formula_ratio_radial}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.jensen_angular_eq_radial}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.jensen_formula_ratio_analytic}

# Jensen 公式中零点和极点的贡献
%%%
tag := "jensen-zero-and-pole-contributions"
file := "jensen-zero-and-pole-contributions"
%%%

在{ref "normalized-jensen-angular-radial"}[归一化公式]中，一个 $`h` 重零点 $`a` 贡献 $`h\log(R/|a-c|)`，一个 $`k` 阶极点 $`b` 贡献 $`-k\log(R/|b-c|)`。例如 $`f(z)=(z-1)^2/(z+2)`，取 $`c=0,R=4`，平均值为 $`2\log 4-\log 2=\log 8`。无极点时，归一化的平均值必非负。

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.jensen_formula_zero_sub_pole_sum}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.jensen_normalized_nonneg}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.jensen_annulus}

# 对数模均值的斜率与零点数
%%%
tag := "jensen-log-mean-slopes"
file := "jensen-log-mean-slopes"
%%%

设 $`f` 在闭圆盘邻域内全纯，$`f(c)\ne0`。两次使用{ref "radial-jensen-formula"}[径向公式]并相减，得到 $`J(R)-J(r)=\int_r^R n(t)\,dt/t`。零点数随半径单调不减，因此
$$`n(r)\le\frac{J(R)-J(r)}{\log(R/r)}\le n(R)\qquad(0<r<R).`
取三个递增半径，前一段斜率至多为中间圆盘的零点数，后一段斜率至少是这个数。这给出了对数模均值关于对数半径的凸性。

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.logModulusMean}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.integrableOn_zeroCount_div}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.logModulusMean_sub_bounds}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.logModulusMean_slope_bounds}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.logModulusMean_slope_mono}

# Jensen 零点估计与半径减半
%%%
tag := "jensen-zero-count-and-half-radius"
file := "jensen-zero-count-and-half-radius"
%%%

若 $`f` 全纯、$`f(c)\ne0`，外圆上 $`|f|\le M`，则由每个内盘零点至少贡献 $`\log(R/r)` 得到
$$`n(r)\le\frac{\log(M/|f(c)|)}{\log(R/r)}.`
当 $`r=R/2` 时，分母化成 $`\log 2`。下列开圆盘版本只要求内部全纯和统一模长上界，证明可先在较小的闭圆盘上应用估计，再令外半径增大到 $`R`。

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.zeroCount_le_log_div_log}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.zeroCount_half_le}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.zeroCount_le_of_ball}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.zeroCount_half_le_of_ball}

# Borel–Carathéodory 的函数差估计
%%%
tag := "borel-caratheodory-difference"
file := "borel-caratheodory-difference"
%%%

设 $`f` 在 $`|z-c|<R` 内全纯，且 $`\Re f\le M`。对 $`|z-c|\le r<R`，有
$$`|f(z)-f(c)|\le\frac{2r}{R-r}(M-\Re f(c)).`
这里的自然尺度是实部从中心值到上界之间的差。若该差为零，右端对每个小圆盘都为零，因而 $`f` 是常函数。

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.borel_caratheodory_sub}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.borel_caratheodory_sub_on_closedBall}

# 从实部上界到模长上界
%%%
tag := "borel-caratheodory-modulus"
file := "borel-caratheodory-modulus"
%%%

对{ref "borel-caratheodory-difference"}[函数差估计]使用三角不等式，再用 $`-\Re f(c)\le|f(c)|`，得到
$$`|f(z)|\le\frac{2r}{R-r}M+\frac{R+r}{R-r}|f(c)|,\qquad |z-c|\le r<R.`
证明中先控制整个非负量 $`M-\Re f(c)`，因此 $`M` 为负也可以使用这个结论。

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.borel_caratheodory_modulus}

# 用圆周平均提取 Taylor 系数
%%%
tag := "cauchy-taylor-coefficient-means"
file := "cauchy-taylor-coefficient-means"
%%%

记 $`\langle h\rangle_R` 为 $`h` 在 $`|z-c|=R` 上关于角度的平均值。若 $`f` 在圆内全纯、在闭圆盘上连续，则
$$`\frac{f^{(k)}(c)}{k!}=\left\langle\frac{f(z)}{(z-c)^k}\right\rangle_R.`
对 $`k\ge1`，将分子换成 $`\overline{f(z)}`，平均值为零。理由是圆周上 $`\overline{z-c}=R^2/(z-c)`，可把共轭后的平均化为在圆心消失的全纯函数的平均。

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.circleAverage_div_sub_pow}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.circleIntegrable_div_sub_pow}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.continuousOn_sphere_of_diffContOnCl}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.circleAverage_conj_div_sub_pow}

# 仅由边界实部恢复正阶系数
%%%
tag := "taylor-coefficients-from-real-parts"
file := "taylor-coefficients-from-real-parts"
%%%

对任意实常数 $`M` 和正整数 $`k`，把 $`2\Re f=f+\bar f` 代入{ref "cauchy-taylor-coefficient-means"}[圆周平均公式]，得到
$$`\frac{f^{(k)}(c)}{k!}=\left\langle\frac{2(\Re f(z)-M)}{(z-c)^k}\right\rangle_R.`
若边界满足 $`\Re f\le M`，则 $`M-\Re f` 非负，其平均值为 $`M-\Re f(c)`。由此
$$`|f^{(k)}(c)|\le\frac{2k!}{R^k}(M-\Re f(c)).`

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.circleAverage_re_sub_div_sub_pow}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.circleAverage_sub_re}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.norm_taylorCoeff_le_of_re_le}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.norm_iteratedDeriv_center_le_of_re_le_sphere}

# 内点导数的 Cauchy 角积分核
%%%
tag := "interior-cauchy-mean-kernel"
file := "interior-cauchy-mean-kernel"
%%%

将求导点移到 $`w`，仍沿 $`|z-c|=R` 作角平均。Cauchy 公式中的核变为
$$`K_k(z,w)=\frac{z-c}{(z-w)^{k+1}},\qquad
\frac{f^{(k)}(w)}{k!}=\langle K_k(z,w)f(z)\rangle_R.`
分子 $`z-c` 来自沿圆周积分时的微分。若 $`|w-c|\le r<R`，则 $`|z-w|\ge R-r`，所以 $`|K_k|\le R/(R-r)^{k+1}`。

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.interiorCauchyKernel}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.circleAverage_interiorCauchyKernel_mul}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.continuousOn_interiorCauchyKernel}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.norm_interiorCauchyKernel_le}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.reflectedCauchyDenominator_ne_zero}

# 圆周反射与共轭项的消去
%%%
tag := "reflected-cauchy-kernel"
file := "reflected-cauchy-kernel"
%%%

在 $`|z-c|=R` 上，{ref "interior-cauchy-mean-kernel"}[内点导数核]的共轭可以写成
$$`\overline{K_k(z,w)}=\frac{R^2(z-c)^k}
{(R^2-\overline{w-c}(z-c))^{k+1}}.`
只要 $`|w-c|<R`，右端分母在闭圆盘上处处非零。对 $`k>0`，右端延拓得到的全纯函数还在 $`c` 处为零。乘以 $`f` 后用均值性质并取共轭，可得 $`\langle K_k(z,w)\overline{f(z)}\rangle_R=0`。

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.reflectedCauchyKernel}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.reflectedCauchyKernel_on_sphere}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.differentiableOn_reflectedCauchyKernel}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.reflectedCauchyKernel_center}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.circleAverage_interiorCauchyKernel_mul_conj}

# 内圆盘的高阶导数估计
%%%
tag := "borel-caratheodory-interior-derivatives"
file := "borel-caratheodory-interior-derivatives"
%%%

对 $`|w-c|\le r<R` 和 $`k\ge1`，消去共轭项后得到
$$`\frac{f^{(k)}(w)}{k!}=2\langle K_k(z,w)(\Re f(z)-M)\rangle_R.`
若 $`f` 在圆内全纯，在闭圆盘上连续，且圆周上 $`\Re f\le M`，由核的模长上界及均值性质得到
$$`|f^{(k)}(w)|\le \frac{2k!R}{(R-r)^{k+1}}(M-\Re f(c)).`
在 $`r=0` 时就回到了{ref "taylor-coefficients-from-real-parts"}[圆心的系数估计]。

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.circleAverage_interiorCauchyKernel_mul_re_sub}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.norm_iteratedDeriv_le_of_re_le_sphere}

# 开圆盘上的高阶 Borel–Carathéodory 定理
%%%
tag := "borel-caratheodory-open-disk"
file := "borel-caratheodory-open-disk"
%%%

当 $`f` 只在 $`|z-c|<R` 全纯，且在这个开圆盘内有 $`\Re f\le M` 时，可以对半径 $`r<\rho<R` 应用{ref "borel-caratheodory-interior-derivatives"}[内圆盘估计]。固定 $`r` 并令 $`\rho\uparrow R`，即得
$$`\max_{|w-c|\le r}|f^{(k)}(w)|\le
\frac{2k!R}{(R-r)^{k+1}}(M-\Re f(c)).`
这个极限只涉及右侧的显式函数，允许 $`f` 在外圆周上有奇点。

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.norm_iteratedDeriv_le_of_re_le_sharp}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.norm_iteratedDeriv_center_le_of_re_le_sharp}

# Carathéodory 系数界的最优性
%%%
tag := "sharp-caratheodory-constant"
file := "sharp-caratheodory-constant"
%%%

对任意 $`k\ge1`，在单位圆盘内取
$$`F_k(z)=\frac{2z^k}{1+z^k}.`
由于 $`1-\Re F_k(z)=(1-|z|^{2k})/|1+z^k|^2>0`，可以取 $`M=1`。又有 $`F_k(0)=0`，且 $`F_k^{(k)}(0)/k!=2`。因此在开圆盘上，系数估计中的常数 $`2` 对每一阶都无法缩小。

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.taylorCoeff_of_pow_mul}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.caratheodoryExtremal}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.differentiableOn_caratheodoryExtremal}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.caratheodoryExtremal_re_lt_one}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.taylorCoeff_caratheodoryExtremal}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.two_le_caratheodory_constant}

# 内点导数界的等号例子
%%%
tag := "extremal-for-interior-derivative-estimates"
file := "extremal-for-interior-derivative-estimates"
%%%

同一个函数可以同时达到所有正阶导数的界。取 $`F(z)=2+2/(z-1)`，则 $`F(0)=0`，且 $`\Re F<1` 于单位圆盘内。对 $`0\le r<1`，
$$`|F^{(k)}(r)|=\frac{2k!}{(1-r)^{k+1}},\qquad k\ge1.`
这恰是{ref "borel-caratheodory-open-disk"}[开圆盘导数界]中 $`R=M=1` 时的右端。等号例子在 $`z=1` 处有极点。

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.caratheodoryDiskExample}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.caratheodoryDiskExample_spec}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.norm_iteratedDeriv_caratheodoryDiskExample}

# 用正实轴上的极限确定对数分支
%%%
tag := "logarithm-normalization-at-infinity"
file := "logarithm-normalization-at-infinity"
%%%

设连通开集 $`U` 包含正实轴的一段尾部，$`F` 在 $`U` 全纯。若连续函数 $`G` 满足
$$`e^{G(z)}=F(z),\qquad \lim_{x\to+\infty}G(x)=0,`
则这个分支在 $`U` 上唯一。事实上，当 $`x` 充分大时，$`|\Im G(x)|<\pi`，所以 $`G(x)` 必等于 $`F(x)` 的主值对数。两个满足归一化条件的分支由此在同一点相等，继而在整个连通域相等。

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.eventually_eq_principal_log}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.eqOn_logarithms_of_tendsto_zero}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.eqOn_logarithms_halfPlane}

# 无零圆盘中的归一化对数
%%%
tag := "landau-logarithm-on-zero-free-disk"
file := "landau-logarithm-on-zero-free-disk"
%%%

设 $`f` 在 $`|z-c|<R` 内全纯且无零点。取全纯函数 $`h` 满足 $`h(c)=0`、$`e^{h(z)}=f(z)/f(c)`。若 $`|f(z)/f(c)|\le M`，则 $`\Re h\le\log M`，并且 $`h'=f'/f`。在圆心使用一阶导数估计，得到 $`|f'(c)/f(c)|\le 2\log M/R`。

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.exists_holomorphic_log_on_ball}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.landau_logDeriv_center_le_of_ne_zero}

# 高阶导数与原函数之商的递推
%%%
tag := "higher-derivative-quotients"
file := "higher-derivative-quotients"
%%%

设 $`f` 在 $`z` 处解析且 $`f(z)\ne0`。记 $`R_k=f^{(k)}/f`，则商的求导法则给出 $`R_{k+1}=R_k'+R_kR_1`。特别地，
$$`\frac{f''}{f}=\left(\frac{f'}f\right)'+\left(\frac{f'}f\right)^2.`
等式只用到该点附近的解析性，无须先选取对数分支。

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.deriv_quotient_add_mul_logDeriv}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.deriv_logDeriv_add_sq}

# 无零圆盘中对数导数的高阶界
%%%
tag := "landau-higher-logarithmic-derivatives"
file := "landau-higher-logarithmic-derivatives"
%%%

对{ref "landau-logarithm-on-zero-free-disk"}[归一化对数]应用 $`m+1` 阶导数估计。对每个 $`m\ge0` 和 $`|w-c|\le r<R`，有
$$`\left|\left(\frac{f'}{f}\right)^{(m)}(w)\right|
\le\frac{2(m+1)!\,R}{(R-r)^{m+2}}\log M.`
取 $`m=0`，得到内圆盘上的统一界 $`2R\log M/(R-r)^2`。

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.norm_iteratedDeriv_logDeriv_le_of_ne_zero}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.landau_logDeriv_le_of_ne_zero_improved}

# 允许圆心为零点的 Jensen 计数界
%%%
tag := "shifted-jensen-zero-count"
file := "shifted-jensen-zero-count"
%%%

若 $`f(c)=0`，可以另选 $`d` 使 $`f(d)\ne0`。取 $`s\ge r+|c-d|`，则以 $`c` 为中心、半径为 $`r` 的闭盘包含在以 $`d` 为中心、半径为 $`s` 的闭盘中。按重数计零点时，包含关系仍然给出计数的不等式。

若 $`R>s>0` 且外圆 $`|z-d|=R` 上有 $`|f(z)|\le M`，则
$$`n_f(c,r)\le \frac{\log M-\log|f(d)|}{\log(R/s)}.`
这样就把需要计数的圆盘和 Jensen 公式使用的中心分开了。

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.zeroCount_le_of_closedBall_subset}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.shifted_zeroCount_le}

# 相邻正实截点的复幂差
%%%
tag := "complex-powers-at-neighboring-real-cutoffs"
file := "complex-powers-at-neighboring-real-cutoffs"
%%%

在 $`0\le h\le x`、$`x>0`、$`\sigma=\Re s\le2` 时，沿正实轴积分导数给出 $`|(x+h)^{s+1}-x^{s+1}|\le4h|s+1|x^\sigma`。直接分别估计两项又给出 $`|(x+h)^{s+1}|+|x^{s+1}|\le9x^{\sigma+1}`。除以 Riesz 分母 $`s(s+1)` 后，第一个估计约去一个因子，第二个在高处保留两个因子的衰减。

{docstring AnalyticNumberTheory.AnalyticTools.norm_cpow_increment_le_derivative}

{docstring AnalyticNumberTheory.AnalyticTools.norm_cpow_increment_endpoints}

{docstring AnalyticNumberTheory.AnalyticTools.norm_cpow_increment_div_riesz_le_min}

# 复指数二项式展开的最优余项
%%%
tag := "complex-binomial-remainder"
file := "binomial-remainder"
%%%

{index}[复指数二项式余项]取复数 $`m,s`，设 $`|s|\le\tfrac12`、$`|ms|\le2`。对主值复幂，有
$$`\big|(1+s)^m-1-ms\big|\le\frac{13}{5}\,|m|(|m|+1)|s|^2.`
常数 $`13/5` 可以达到。取 $`m=-4`、$`s=-1/2`，左边等于 $`16-1-2=13`，而 $`|m|(|m|+1)|s|^2=5`。

{docstring norm_cpow_one_add_sub_linear_le}

{docstring binomial_remainder_constant_optimal}

令 $`f(u)=(1+us)^m`，其中 $`0\le u\le1`。二阶导数含有 $`(1+us)^{m-2}`。因为 $`|(m-2)s|\le3` 且 $`|1+us|\ge1-u/2`，函数
$$`u\longmapsto\Re\!\big((m-2)\log(1+us)\big)+6\log(1-u/2)`
的导数非正。在 $`u=0` 处取值为零，故 $`|(1+us)^{m-2}|\le(1-u/2)^{-6}`。把这个界代入带权余项 $`\int_0^1(1-u)f''(u)\,du`，得到系数
$$`\int_0^1\frac{1-u}{(1-u/2)^6}\,du=\frac{13}{5}.`

{docstring norm_cpow_scaled_le_inv_six}

# 一条射线上的有限极点和
%%%
tag := "common-ray-pole-sum"
file := "common-ray-pole-sum"
%%%

{index}[有限极点和的共同高度]设 $`d>0`，实数 $`\gamma_1,\ldots,\gamma_N` 都在 $`[T-2d,T+2d]` 内，允许有重数。可以在 $`[T,T+d]` 中选出一个 $`t`，避开这些点，并使
$$`\left|\sum_{n\in W}\frac{1}{x+i(t-\gamma_n)}\right|
   \le \frac{3100(N+1)}{d}\qquad(x\ge0).`
这里 $`W` 可以保留全部极点，也可以删去与 $`t` 距离至少为 $`d` 的任意一些极点。高度 $`t` 对所有 $`x` 和这些 $`W` 同时有效。

{docstring exists_point_window_poleSum_le}

证明先作仿射变换，再考虑有理函数
$$`F(z)=\frac{\prod_n(z-i\gamma_n)}{(z+1)^m}.`
取 $`m=N+128(N+1)`。实区间上的对数平均给出一个点，在该点分子的模至少为 $`e^{-(8N+1)}`。分母的额外次数使轴上远处的函数值更小，因而可以在指定区间内取到 $`|F|` 在整条虚轴上的最大值 $`M=|F(it)|>0`。

{docstring regularizedPoleProduct}

{docstring exists_boundary_max_regularizedPoleProduct}

右半平面上的最大模原理给出 $`|F|\le M`。从 $`it` 向右走 $`x` 时，分子的每个因子都增大或保持原值，而分母至多增长 $`e^{mx}` 倍。故在这条射线上有 $`Me^{-mx}\le |F(x+it)|\le M`。以 $`x+it` 为圆心，取半径 $`x` 应用 Landau 对数导数引理，得到 $`|F'/F|\le2m`。加回 $`m/(z+1)` 就得到极点和的估计，令 $`x\downarrow0` 得到边界值。

{docstring norm_logDeriv_le_of_inward_modulus}

{docstring norm_poleSum_le_at_boundary_max}

# 用高斯因子把最大模原理局部化
%%%
tag := "gaussian-localization-in-a-rectangle"
file := "gaussian-localization-in-a-rectangle"
%%%

设矩形宽为 $`b-a`，上下边距中线均为 $`H`。若全纯函数在两条竖边上的模至多为 $`M`，在上下边上允许放宽到 $`Me^{H^2}`，则中线上仍有 $`|f(x+iy)|\le Me^{(b-a)^2}`。证明在待估点 $`s_0=x+iy` 乘上 $`e^{(s-s_0)^2}`。这个因子在上下边提供相同的衰减，所得界与矩形的高度无关。

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.norm_le_on_gaussian_rectangle}

# 在指定高度做竖直带插值
%%%
tag := "gaussian-conductor-height-interpolation"
file := "gaussian-conductor-height-interpolation"
%%%

考虑 $`a\le\Re z\le b` 内的全纯函数，其内部有多项式增长。在左边界假设
$`|f(a+iv)|\le D[Q(|v|+2)]^\alpha`，在右边界假设 $`|f(b+iv)|\le D`，其中 $`Q\ge1`、$`0\le\alpha\le1`。
对带内一点 $`s`，乘上以它为中心的高斯因子 $`\exp((z-s)^2)`，边界上的高度差便产生衰减 $`\exp(-(v-\Im s)^2)`。再乘上一个实底数的复幂，即可应用带形域上的 Phragmén–Lindelöf 定理。所得界为
$`|f(s)|\le 2e^{(b-a)^2}D[Q(|\Im s|+2)]^{\alpha(b-\Re s)/(b-a)}`，其常数对 $`Q` 和 $`\alpha` 都统一。

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.norm_le_conductor_height_interpolation}

# 半带域上的 Phragmén–Lindelöf 原理
%%%
tag := "phragmen-lindelof-half-strip"
file := "phragmen-lindelof-half-strip"
%%%

{index}[Phragmén–Lindelöf 原理]设 $`a<b`，在 $`a\le\Re z\le b,\ \Im z\ge T` 上考虑连续且内部全纯的函数。边界有左、右两条射线和一条底边。若三条边上都有 $`|f|\le M`，并且开半带中有
$$`|f(z)|\le A\exp(B\exp(c\Im z)),\qquad c<\frac{\pi}{b-a},`
则整个闭半带上都有 $`|f|\le M`。反射 $`z\mapsto -z` 将下半带的同一问题化为上半带的问题。

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.upperHalfStripOpen}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.upperHalfStripClosed}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.closure_upperHalfStripOpen}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.phragmen_lindelof_upper_half_strip}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.phragmen_lindelof_lower_half_strip}

# 从两条竖边插值增长指数
%%%
tag := "affine-strip-exponent"
file := "affine-strip-exponent"
%%%

若两条竖边上给出的增长指数为 $`\alpha,\beta`，内部竖线 $`\Re z=x` 上的插值指数为
$$`k(x)=\alpha\frac{b-x}{b-a}+\beta\frac{x-a}{b-a}.`

当 $`a\le x\le b` 时，它介于两端指数之间，因而 $`|k(x)|\le K=\max(|\alpha|,|\beta|)`。若高度从零开始，可以用 $`(t+2)^{k(x)}` 估计增长，负指数也不会在底边产生奇点。

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.linearInterp}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.linearInterp_left}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.linearInterp_right}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.linearInterp_symm}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.linearInterp_between}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.abs_linearInterp_le}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.phragmen_lindelof_upper_half_strip_poly}

# 半带插值的高斯权
%%%
tag := "half-strip-gaussian-weight"
file := "half-strip-gaussian-weight"
%%%

固定 $`s=x+it`，令 $`Q>0`，将实仿射函数 $`k` 延伸为复仿射函数。取整函数
$$`W_s(z)=\exp\bigl((z-s)^2-k(z)\log(Qt)\bigr).`

它在 $`z=s` 处恰好消去待证幂因子。在另一点 $`z=u+iv`，模的对数为 $`(u-x)^2-(v-t)^2-k(u)\log(Qt)`。负平方项可以吸收边界高度变化引起的损失。

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.halfStripGaussian}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.differentiable_halfStripGaussian}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.norm_halfStripGaussian}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.norm_halfStripGaussian_self}

# 控制不同高度的幂因子
%%%
tag := "gaussian-height-loss"
file := "gaussian-height-loss"
%%%

对 $`t,v\ge1` 有 $`|\log(Qv)-\log(Qt)|\le|v-t|`。当 $`x,u\in[a,b]` 时，取 $`d=|v-t|`，有
$$`\log\bigl(|W_s(u+iv)|(Qv)^{k(u)}\bigr)
\le (b-a)^2-d^2+Kd\le (b-a)^2+K^2/4.`

在半带内部，只需对每个固定的 $`Q,s` 证明权函数有界。上式则用于边界，常数与 $`Q,s` 都无关。

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.abs_log_scaled_height_sub_le}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.norm_halfStripGaussian_le}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.norm_halfStripGaussian_mul_rpow_le}

# 带尺度参数的显式半带估计
%%%
tag := "scaled-half-strip-interpolation"
file := "scaled-half-strip-interpolation"
%%%

设 $`T\ge1`，在两条竖边和底边上都有 $`|f(x+it)|\le D(Qt)^{k(x)}`。将半带最大模原理用于 $`W_s f`，再在中心 $`s` 处消去权，得
$$`|f(x+it)|\le D e^{(b-a)^2+K^2/4}(Qt)^{k(x)}.`

内部的增长假设可用单个 $`A e^{Bt}` 作上界。若只知道对每个 $`\varepsilon>0` 有 $`M(\varepsilon)e^{\varepsilon Qt}` 型界，固定一个正的 $`\varepsilon` 就足够。

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.HasHalfStripBoundaryBound}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.HasHalfStripBoundaryBound.of_edges}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.phragmen_lindelof_upper_half_strip_scaled}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.phragmen_lindelof_half_strip_of_exp}

# 函数族的统一估计与底边条件
%%%
tag := "half-strip-family-bottom-criterion"
file := "half-strip-family-bottom-criterion"
%%%

{index}[半带上的函数族]设每个 $`f_q` 在上半带内部全纯，在闭半带上连续，并分别满足 $`|f_q(x+it)|\le A_q e^{B_q t}`。允许 $`A_q,B_q` 随指标变化。若两条竖边有统一的 $`D(Q_q t)^\alpha` 和 $`D(Q_q t)^\beta` 型界，则要使整个半带上的插值常数统一，充要条件是
$$`\sup_{q,\ a\le x\le b}
\frac{|f_q(x+iT)|}{(Q_qT)^{k(x)}}<\infty.`

必要性由限制到底边得到，充分性由显式估计得到。

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.phragmen_lindelof_half_strip_family}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.half_strip_family_bound_iff_bottom}

# 两条竖边的统一界为何不够
%%%
tag := "half-strip-family-counterexample"
file := "half-strip-family-counterexample"
%%%

在 $`-2\le\Re s\le2,\ \Im s\ge1` 上取 $`f_n(s)=(2/s)^n`，令 $`Q_n=2^n`。两侧竖边上 $`|s|\ge2`，故 $`|f_n(s)|\le1`。对 $`t=\Im s\ge1` 和每个 $`\varepsilon>0`，还有
$$`|f_n(s)|\le Q_n\le \varepsilon^{-1}e^{\varepsilon Q_n t}.`

若仅凭这两项就能统一插值，两端指数取零将给出全半带的常数界。但底边中点有 $`|f_n(i)|=2^n`，随 $`n` 无界。

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.halfStripExample}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.halfStripExample_regular}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.halfStripExample_side}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.halfStripExample_growth}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.halfStripExample_bottom}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.halfStripExample_not_bounded}

# 上下半带的精确高度幂
%%%
tag := "half-strip-height-powers"
file := "half-strip-height-powers"
%%%

对单个函数，连续函数 $`|f(x+iT)|/T^{k(x)}` 在紧区间 $`[a,b]` 上有界。因此 $`T\ge1` 时，若上半带中至多指数增长，左右竖边上分别有 $`t^\alpha,t^\beta` 型界，便在整个上半带得到 $`|f(x+it)|\le C t^{k(x)}`。

反射后两端指数对调。于是 $`t\le-T` 时同样可以直接使用 $`(-t)^{k(x)}`。两侧指数都可以是负数。

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.exists_half_strip_bottom_bound}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.phragmen_lindelof_upper_half_strip_rpow}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.phragmen_lindelof_lower_half_strip_rpow}

# 避开低处极点的双向插值
%%%
tag := "high-strip-interpolation"
file := "high-strip-interpolation"
%%%

设 $`a\le x\le b,\ |t|\ge T\ge1`。只在这两个分离的半带上假设连续、内部全纯，并在内部有一个共同的粗略幂界 $`A|t|^\gamma`。若两条竖边的高处分别有 $`|t|^\alpha, |t|^\beta` 型界，则
$$`|f(x+it)|\le C |t|^{k(x)}\quad (|t|\ge T).`

上、下半带可以各自估计，再取两个常数的较大者。中间矩形里允许出现极点。提高截断高度或缩窄带宽可将已有的正则性和粗界限制到更小的区域。

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.highStripOpen}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.highStripClosed}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.highStripOpen_mono}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.highStripClosed_mono}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.rpow_le_exp_abs_mul_height}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.phragmen_lindelof_high_strip}

# 竖线上的增长阶与可用指数
%%%
tag := "signed-vertical-order"
file := "signed-vertical-order"
%%%

{index}[竖线增长阶]固定 $`x`。若存在 $`C\ge0` 和 $`T\ge1`，使 $`|t|\ge T` 时有 $`|f(x+it)|\le C|t|^\lambda`，就称 $`\lambda` 为这条竖线上的可用指数。定义
$$`\mu_f(x)=\inf\{\lambda\in\mathbb R:\lambda\text{ 是可用指数}\}.`

下确界取在扩展实数中。若每个实指数都可用，阶为 $`-\infty`。若所有实指数都不可用，阶为 $`+\infty`。例如 $`1/s^2` 在高处的模与 $`|t|^{-2}` 同阶，故其阶为 $`-2`。

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.HasHeightPower}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.signedVerticalOrder}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.HasHeightPower.mono}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.HasHeightPower.order_le}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.signedVerticalOrder_eq_bot_iff}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.signedVerticalOrder_eq_top_iff}

# 下确界与任意小的指数损失
%%%
tag := "vertical-order-epsilon"
file := "vertical-order-epsilon"
%%%

当 $`\lambda>\mu_f(x)` 时，存在严格小于 $`\lambda` 的可用指数。利用 $`|t|\ge1`，可以把指数提高到 $`\lambda`。由此得到
$$`\mu_f(x)\le u\quad\Longleftrightarrow\quad
\forall\varepsilon>0,\quad f(x+it)=O_\varepsilon(|t|^{u+\varepsilon}).`

这里每个 $`\varepsilon` 可以有自己的常数与起始高度。若可用指数恰好组成闭射线 $`[u,\infty)`，下确界等于 $`u` 且能取到。

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.hasHeightPower_of_order_lt}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.signedVerticalOrder_le_iff}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.signedVerticalOrder_eq_of_iff}

# 阶为零却无界的对数函数
%%%
tag := "vertical-order-logarithm"
file := "vertical-order-logarithm"
%%%

主值对数满足 $`\Re\log s=\log|s|` 与 $`|\Im\log s|\le\pi`。沿任意竖线 $`s=x+it`，当 $`|t|\ge\max(1,|x|)` 时，有 $`|t|\le|s|\le2|t|`。前一个不等式说明实部无界，后一个不等式与 $`\log u\le u^\varepsilon/\varepsilon` 说明每个正指数都可用。

因此可用指数集合恰为 $`(0,\infty)`。增长阶是零，取指数零却无法控制函数。

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.not_hasHeightPower_log_zero}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.hasHeightPower_log_iff}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.signedVerticalOrder_log}

# 带域高处的有限阶条件
%%%
tag := "finite-order-on-a-strip"
file := "finite-order-on-a-strip"
%%%

只要求在 $`a\le x\le b,\ |t|\ge T` 上有共同的幂界 $`A|t|^\gamma`，并在这两个半带上连续、内部全纯。这个条件在缩小横坐标区间后仍成立，也为每一条竖线提供可用指数 $`\gamma`。

在此处，“有限阶”表示存在某个有限的上界，允许某些竖线上的增长阶等于 $`-\infty`。

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.HasFiniteStripOrder}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.HasFiniteStripOrder.mono}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.HasFiniteStripOrder.exists_height_power}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.HasFiniteStripOrder.order_ne_top}

# 从可用指数到增长阶插值
%%%
tag := "signed-order-interpolation"
file := "signed-order-interpolation"
%%%

若 $`\alpha,\beta` 是两条边界竖线上的可用指数，取足够大的共同起始高度后，双向半带插值给出中间竖线上的可用指数
$$`k(x)=\alpha\frac{b-x}{b-a}+\beta\frac{x-a}{b-a}.`

若只知道 $`\mu_f(a)\le\alpha`、$`\mu_f(b)\le\beta`，在两端同时加 $`\varepsilon>0`，插值得到 $`k(x)+\varepsilon`。对任意正的 $`\varepsilon` 都成立，故 $`\mu_f(x)\le k(x)`。

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.HasFiniteStripOrder.interpolate}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.linearInterp_add_same}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.HasFiniteStripOrder.order_le_linearInterp}

# 用实数下界截断增长阶
%%%
tag := "truncated-vertical-order"
file := "truncated-vertical-order"
%%%

给定实数 $`m`，令 $`\mu_m(x)=\max(m,\mu_f(x))`。在有限阶带域上，这个截断将可能出现的 $`-\infty` 替换为有限值，保留 $`m` 以上的所有阶。

用 $`\mu_m` 的两个端点值作插值。所得直线既控制 $`\mu_f`，又处处不低于 $`m`，因此控制 $`\mu_m`。这证明每个 $`\mu_m` 都是实值凸函数。

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.truncatedVerticalOrder}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.coe_truncatedVerticalOrder}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.truncatedVerticalOrder_le_iff}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.HasFiniteStripOrder.convexOn_truncated}

# 扩展实数值增长阶的凸性
%%%
tag := "vertical-order-epigraph"
file := "vertical-order-epigraph"
%%%

{index}[增长阶的凸性]考虑增长阶的上图集
$$`\{(x,u)\in[a,b]\times\mathbb R:\mu_f(x)\le u\}.`

任取其中两点，把截断下界选为两点纵坐标的较小者。这两点仍在截断函数的上图集中。该集合是凸的，故整条线段也在原上图集中。这个论证允许增长阶等于 $`-\infty`。若所有阶都是实数，便得到通常的实值凸性。

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.HasFiniteStripOrder.convex_order_epigraph}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.HasFiniteStripOrder.convexOn_order}

# 快速衰减如何传到带域内部
%%%
tag := "rapid-decay-propagation"
file := "rapid-decay-propagation"
%%%

若左边界线上任意负指数都可用，固定右边界的一个可用指数，再令左端指数充分小，就能在每条内部竖线上得到任意负幂界。右边界的情形同理。

若已知快速衰减的竖线位于内部，沿它把带域分成两个较小带域。这样，闭带中任一条竖线上的快速衰减都会传到所有内部竖线。这个论证不对另一条外边界作推断。

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.HasFiniteStripOrder.bot_of_left}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.HasFiniteStripOrder.bot_of_right}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.HasFiniteStripOrder.bot_on_interior}

# 增长阶在开区间内的连续性
%%%
tag := "signed-order-continuity"
file := "signed-order-continuity"
%%%

在有限阶带域中，若一条内部竖线的阶为实数，则整个闭区间上都没有 $`-\infty`。否则快速衰减会传到这条内部竖线，产生矛盾。此时增长阶是实值凸函数，因而在开区间 $`(a,b)` 上连续。

无论是否有快速衰减，每个从下方截断的增长阶在开区间内都连续。

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.HasFiniteStripOrder.continuousOn_order_of_ne_bot}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.HasFiniteStripOrder.continuousOn_truncated}

# 乘积幂界与快速衰减函数的倒数
%%%
tag := "signed-order-inversion"
file := "signed-order-inversion"
%%%

两个因子的可用指数相加，得到乘积的可用指数。若 $`f` 在高处非零，且 $`\mu_f(x)=-\infty`，则 $`1/f` 不可能有任何多项式上界。否则取倒数的可用指数 $`\nu`，再为 $`f` 取指数 $`-1-\nu`，就会得到 $`1=O(|t|^{-1})`。

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.HasHeightPower.mul}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.signedVerticalOrder_inv_eq_top_of_bot}

# Stechkin 的反射极点不等式
%%%
tag := "stechkin-reflected-poles"
file := "stechkin-reflected-poles"
%%%

将临界带中的点 $`\rho=\beta+i\gamma` 与 $`1-\bar\rho` 配对，在相同高度上对两项简单极点取实部之和，记为 $`K(\sigma,\beta,t-\gamma)`。令 $`v=(1+\sqrt{1+4\sigma^2})/2`。当 $`\sigma>1` 时有
$$`K(\sigma,\beta,u)\ge \frac1{\sqrt5}K(v,\beta,u)\qquad(0\le\beta\le1).`
原来的核至少为 $`(2\sigma-1)/(\sigma^2+u^2)`。对移位后的核，写 $`a=v-\beta,\ b=v-1+\beta`，则 $`ab=\sigma^2+\beta(1-\beta)\ge\sigma^2`。利用恒等式 $`(a^2+u^2)(b^2+u^2)-(ab+u^2)^2=(a-b)^2u^2` 即可直接比较两个核。

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.stechkinShift}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.stechkinShift_spec}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.reflectedPoleKernel}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.reflectedPoleKernel_eq_re_inv}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.stechkin_reflected_kernel_le}

# 竖线上的模上确界
%%%
tag := "line-supremum-norm"
file := "line-supremum-norm"
%%%

在直线 $`\Re s=\sigma` 上记 $`L(\sigma)=\sup_{t\in\mathbb R}|f(\sigma+it)|`。竖线无界，所以上确界未必能取到。用 $`L(\sigma)` 控制每一点时，Lean 的实数上确界还要求先验证这一列模值有上界。

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.lineSupNorm}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.lineSupNorm_eq_sSupNormIm}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.lineSupNorm_nonneg}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.lineSupNorm_le}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.norm_le_lineSupNorm}

# Hadamard 三线定理
%%%
tag := "hadamard-three-lines"
file := "hadamard-three-lines"
%%%

{index}[Hadamard 三线定理]设 $`f` 在闭带 $`a\le\Re s\le b` 上连续有界，在内部全纯。若左、右边界分别有模界 $`P,Q`，则令 $`\theta=(\sigma-a)/(b-a)` 可得
$$`|f(\sigma+it)|\le P^{1-\theta}Q^\theta.`

右边与 $`t` 无关。对整条竖线取上确界，再选取左右边界的最小上界，就得到 $`L` 的几何插值不等式。在 $`L` 为正的区间上，$`\log L` 是凸函数。

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.hadamard_three_lines}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.hadamard_three_lines_lineSupNorm}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.hadamard_three_lines_log_convex}

# 内点达到指数型上界
%%%
tag := "strip-exponential-contact"
file := "strip-exponential-contact"
%%%

若复值全纯函数在开带中满足 $`|f(s)|\le C e^{\alpha\Re s}`，可考察 $`g(s)=f(s)e^{-\alpha s}`。任一内点取等就使 $`|g|` 在那里达到最大值 $`C`。开带是凸集，因而连通，最大模原理给出 $`g\equiv A`。若 $`f` 在闭带上连续，等式 $`f(s)=Ae^{\alpha s}` 还延伸到两条边界。

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.convex_verticalStripOpen}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.eq_exp_of_strip_contact}

# 三线定理何时取等
%%%
tag := "hadamard-three-lines-equality"
file := "hadamard-three-lines-equality"
%%%

取 $`P,Q>0`，将通过 $`(a,\log P)` 和 $`(b,\log Q)` 的直线写成 $`\log C+\alpha\sigma`。于是
$$`\alpha=\frac{\log Q-\log P}{b-a},\qquad C=Pe^{-\alpha a}.`

在三线定理的假设下，只要有一个内点达到几何插值上界，就有 $`f(s)=Ae^{\alpha s}` 且 $`|A|=C`。反过来，这样的函数处处取等。这里要求在一个具体点上取等，仅知一条竖线上的上确界等于该界并不能直接套用。

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.hadamardSlope}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.hadamardScale}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.hadamard_interpolation_eq_exp}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.hadamard_three_lines_eq_iff}

# 圆周最大模与三圆不等式
%%%
tag := "hadamard-three-circles"
file := "hadamard-three-circles"
%%%

{index}[Hadamard 三圆定理]记 $`M(r)=\max_{|z-c|=r}|f(z)|`。设 $`0<r_1<r_2`，$`f` 在两圆之间全纯且在闭圆环上连续。令 $`z=c+e^s`，则半径 $`r` 的圆周对应直线 $`\Re s=\log r`。对 $`f(c+e^s)` 使用三线定理，得
$$`M(r)\le M(r_1)^{1-\theta}M(r_2)^\theta,\qquad
\theta=\frac{\log(r/r_1)}{\log(r_2/r_1)}.`

知道两个边界的任意模界时，也可以先写出环内逐点估计，再取圆周最大值。

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.circleMax}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.circleMax_nonneg}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.norm_le_circleMax}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.circleMax_le}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.hadamard_three_circles_pointwise}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.hadamard_three_circles_bound}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.hadamard_three_circles}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.hadamard_three_circles_rpow}

# 绕圆一周与指数的整数性
%%%
tag := "strip-period-integer-slope"
file := "strip-period-integer-slope"
%%%

在对数坐标 $`s` 中，函数 $`Ae^{\alpha s}` 对任意实数 $`\alpha` 都有模 $`|A|e^{\alpha\Re s}`。若它来自圆环上的单值函数，$`s` 与 $`s+2\pi i` 对应同一点。只要 $`A\ne0`，在这一对点的函数值相等便推出 $`e^{2\pi i\alpha}=1`，从而 $`\alpha\in\mathbb Z`。

例如，$`e^{s/2}` 在带内处处达到相应的界，绕原点一周却变号，不能给出整个圆环上的单值平方根。

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.integer_slope_of_exp_period}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.eq_zpow_exp_of_periodic_strip_contact}

# 圆环内一点达到径向幂界
%%%
tag := "annulus-radial-power-contact"
file := "annulus-radial-power-contact"
%%%

设开圆环中有 $`|f(z)|\le C|z-c|^\alpha`，并且在某个内点取等。将函数提升到竖带，应用指数型上界的等号条件与周期性，再取 $`s=\log(z-c)` 回到圆环，便得 $`f(z)=A(z-c)^n`，其中 $`|A|=C`。当 $`C>0` 时，$`n=\alpha`。

对正的边界模界 $`P,Q`，取 $`\alpha=(\log Q-\log P)/\log(r_2/r_1)` 即得三圆定理的逐点等号条件。取对数只用来给每个点选一个原像，证明不要求在整个圆环上连续选取对数。

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.eq_zpow_of_annulus_contact}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.hadamard_three_circles_pointwise_eq}

# 三圆公式的权重与乘幂形式
%%%
tag := "three-circles-power-weights"
file := "three-circles-power-weights"
%%%

严格位于两圆之间时，插值权重 $`\theta,1-\theta` 都为正。把两边同时提升到正实幂 $`\log(r_2/r_1)`，取等条件化为
$$`M(r)^{\log(r_2/r_1)}
=M(r_1)^{\log(r_2/r)}M(r_2)^{\log(r/r_1)}.`

这种写法也适用于某个最大模为零的情况。代入 $`M(r)=Cr^n` 可直接验证等式，其中 $`C\ge0`，$`n` 可取负整数。

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.three_circles_weight_mem_Ioo}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.three_circles_weights_eq_iff}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.mul_zpow_three_circles_eq}

# 最大模的取得与边界消失
%%%
tag := "circle-maximum-attainment"
file := "circle-maximum-attainment"
%%%

圆周紧致，连续函数的模必在某一点取得最大值。若内圆或外圆上的最大模为零，任一中间半径对应的权重都严格为正，三圆不等式迫使全部内点处的模为零。利用闭圆环上的连续性，另一条边界上也恒为零。

对 $`f(z)=A(z-c)^n`，同一圆周上处处有 $`|f(z)|=|A|r^n`。这一计算给出三圆等号条件的逆向证明。

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.exists_norm_eq_circleMax}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.continuousOn_sphere_of_annulus}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.circleMax_eq_of_eq_zpow}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.eq_zero_on_annulus_of_circleMax_eq_zero}

# 三圆定理的等号条件与严格不等式
%%%
tag := "hadamard-three-circles-equality"
file := "hadamard-three-circles-equality"
%%%

{index}[三圆定理的等号条件]设 $`f` 在闭圆环 $`r_1\le |z-c|\le r_2` 上连续，在内部全纯，并且 $`0<r_1<r<r_2`。半径 $`r` 处三圆不等式取等，当且仅当整个闭圆环上
$$`f(z)=A(z-c)^n,\qquad A\in\mathbb C,\quad n\in\mathbb Z.`

当两条边界的最大模都为正时，在中间圆周上选取最大模点，逐点等号条件就确定了 $`n`。若一个边界最大模为零，可取 $`A=0`。因此一个中间半径取等便使所有中间半径同时取等，其余函数在每个中间半径处都满足严格不等式。

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.hadamard_three_circles_eq_iff}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.hadamard_three_circles_rpow_eq_iff}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.hadamard_three_circles_strict}

# 从两条圆周控制整个中间圆盘
%%%
tag := "hadamard-three-circles-on-closed-disks"
file := "hadamard-three-circles-on-closed-disks"
%%%

设 $`h` 在较大圆盘上全纯，在两个同心圆 $`r_1<r_3` 上的模分别至多为 $`M_1,M_3`。当 $`r_1\le q\le r_3` 时，取 $`\theta=\log(q/r_1)/\log(r_3/r_1)`，则半径 $`q` 的整个闭盘上都有 $`|h|\le M_1^{1-\theta}M_3^\theta`。圆周上的界来自对数坐标中的竖带插值，最大模原理再将它推广到闭盘内。

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.norm_le_three_circles_annulus}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.norm_le_three_circles_closedBall}

# 无零圆盘上全纯对数的插值
%%%
tag := "interpolating-a-holomorphic-logarithm"
file := "interpolating-a-holomorphic-logarithm"
%%%

当 $`f` 在圆盘内全纯且处处非零时，可以选取满足 $`h(z_0)=0`、$`e^{h(z)}=f(z)/f(z_0)` 的对数。给定实部 $`\log|f(z)/f(z_0)|` 在两个圆盘上的上界，Borel–Carathéodory 不等式分别给出内、外两个较小闭盘上的模界。三圆定理随后控制它们之间任一半径上的 $`|h|`，插值指数只取决于三个半径。

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.exists_interpolated_log_on_ball}

# 分离有限个零点后的全纯对数
%%%
tag := "finite-zero-logarithm"
file := "finite-zero-logarithm"
%%%

设 $`f` 为整函数，在一个单连通开集内的所有零点都属于给定的有限集。各自除去与零点重数相同的线性因子幂，并在相应点填上可去值，就得到一个处处非零的全纯因子。可以在选定的基点指定对数值，构造这个因子的全纯对数 $`g`。

在原函数的非零点，$`g'` 等于 $`f'/f` 减去所分离的简单极点和。$`g` 本身也在被分离的零点处全纯。把有限个主值对数加回去，再取指数，就恢复原函数。

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.exp_sum_log_linear_factors}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.exists_normalized_logarithmic_remainder}

# 穿过零点的水平对数积分
%%%
tag := "horizontal-logarithmic-mean"
file := "horizontal-logarithmic-mean"
%%%

在圆盘内分解全纯函数的零点，对数模可写成有限个 $`m_\rho\log|z-\rho|` 的和，加上无零点因子的对数模。Jensen 公式用圆周上的增长控制这些重数之和。

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.disk_log_norm_factorization}

单个核在穿过 $`\rho` 时有对数奇性，但沿有限水平线段可积。随高度移动线段，积分在穿过零点时仍连续。在实部从二分之一到二的线段上，将这一点逐个应用于圆盘中的零点，就得到全纯函数对数模积分的连续性。

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.continuous_integral_horizontalLogKernel}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.continuousAt_horizontalLogMean}

# 小圆积分定义的留数
%%%
tag := "local-circle-residue"
file := "local-circle-residue"
%%%

在孤立奇点 $`p` 附近取逆时针方向的小圆，定义
$$`\operatorname{Res}_{p}f=\lim_{R\downarrow0}\frac{1}{2\pi i}
\int_{|z-p|=R}f(z)\,dz.`
两个函数只要在某个去心邻域内相同，留数就相同。特别地，函数在 $`p` 处指定的值不参与计算。若 $`f` 在 $`p` 亚纯，充分小的每个正半径都给出同一个积分值，因而无需通过近似取极限来求留数。

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.residueAt}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.residueAt_congr}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.eventually_circleIntegral_eq_residueAt}

# 高阶极点的局部导数公式
%%%
tag := "higher-pole-residue"
file := "higher-pole-residue"
%%%

若在 $`p` 的某去心邻域内有 $`f(z)=g(z)/(z-p)^{k+1}+h(z)`，其中 $`g,h` 在 $`p` 解析，则
$$`\operatorname{Res}_{p}f=\frac{g^{(k)}(p)}{k!}.`
这直接来自高阶 Cauchy 积分公式及解析余项的闭路积分为零。分母次数只需给出极点阶数的上界。例如对 $`e^z/z^3` 取 $`k=2`，可得原点留数 $`1/2`。

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.eventually_circleIntegral_principalPart}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.residueAt_of_principalPart}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.residueAt_of_div_pow}

# 亚纯函数的局部分子与可去奇点
%%%
tag := "meromorphic-pole-numerator"
file := "meromorphic-pole-numerator"
%%%

若 $`f` 在 $`p` 处亚纯，可选 $`k\ge0` 和在 $`p` 解析的 $`g`，使 $`f(z)=g(z)/(z-p)^{k+1}` 在去心邻域中成立。允许 $`g(p)=0`，因此该表示也适用于正则点。
若 $`f(z)=r/(z-p)+h(z)`，则留数恰为 $`r`。可去奇点的留数为零。其逆命题不成立，例如 $`1/z^2` 在原点的留数为零。

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.exists_poleNumerator}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.HasSimplePrincipalPartAt.residueAt_eq}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.residueAt_eq_zero_of_analytic}

# 留数的线性运算
%%%
tag := "residue-linearity"
file := "residue-linearity"
%%%

对在同一点 $`p` 亚纯的 $`f,g`，可以取一个共同的充分小圆周，在其上逐项积分。这给出
$$`\operatorname{Res}_p(af+bg)=a\operatorname{Res}_p f+b\operatorname{Res}_p g.`
即使相加使最高阶的极点项消去，等式仍然成立。特别地，减去局部主部后留数为零。

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.eventually_circleIntegrable_of_meromorphicAt}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.residueAt_add}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.residueAt_const_mul}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.residueAt_sub}

# 从全局围道中逐点减去主部
%%%
tag := "rectangular-principal-parts"
file := "rectangular-principal-parts"
%%%

设矩形内部的例外点组成有限集 $`Z`。对每个 $`p\in Z`，选一个在 $`p` 以外全纯的函数 $`L_p`，使 $`f-L_p` 在 $`p` 附近可以解析延拓。若 $`f` 在闭矩形除 $`Z` 外的各点全纯，就有
$$`\int_{\partial R} f(z)\,dz=\sum_{p\in Z}\int_{\partial R}L_p(z)\,dz.`
证明在每个奇点补上 $`f-\sum_p L_p` 的可去值，然后对正则部分使用 Cauchy 定理。每个主部只需在对应奇点附近与原函数匹配。

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.rectangleBoundary_eq_sum_principalParts}

# 任意阶极点的矩形留数定理
%%%
tag := "meromorphic-rectangle-residues"
file := "meromorphic-rectangle-residues"
%%%

对局部分子 $`g` 在 $`p` 展开到 $`k` 阶。将 Taylor 多项式记为 $`P`，则 $`(g-P)/(z-p)^{k+1}` 可解析延拓到 $`p`。这样得到的 $`P(z)/(z-p)^{k+1}` 可在整个矩形边界上积分，即使原分子的展开只在很小的圆盘内有效。
若闭矩形中仅有有限个内部亚纯奇点，按正向积分可得
$$`\int_{\partial R} f(z)\,dz=2\pi i\sum_{p\in Z}\operatorname{Res}_p f.`
各点的极点阶数可以互不相同，给定的 $`Z` 也允许包含可去奇点。

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.exists_entire_principalPart}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.rectangleBoundary_eq_sum_residueAt}

# 闭矩形中奇点集的有限性
%%%
tag := "compact-meromorphic-singularities"
file := "compact-meromorphic-singularities"
%%%

亚纯函数的非解析点局部孤立。若 $`f` 在紧集 $`K` 的每一点亚纯，这些非解析点在 $`K` 中只能有有限个。这里保留了因函数赋值而产生的可去奇点，它们在求和中贡献零。
据此，只要给出闭矩形上的亚纯性和边界上每一点的解析性，留数公式就能使用由 $`f` 与矩形确定的有限集，无需再列举极点或指定极点阶数。

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.compactSingularities}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.mem_compactSingularities}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.rectangleBoundary_meromorphic}

# 对数导数的留数与带符号的重数
%%%
tag := "signed-logarithmic-residue"
file := "signed-logarithmic-residue"
%%%

设 $`f(z)=(z-p)^m u(z)`，其中 $`m\in\mathbb Z`，$`u` 在 $`p` 解析且 $`u(p)\ne0`。对数求导得到
$$`\frac{f'(z)}{f(z)}=\frac{m}{z-p}+\frac{u'(z)}{u(z)}.`
所以零点贡献正重数，极点贡献负重数，正则非零点贡献零。这里有限的整数阶假设排除了局部恒为零的情形。

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.hasSimplePrincipalPartAt_meromorphic_logDeriv}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.residueAt_logDeriv}

# 亚纯函数的加权辐角原理
%%%
tag := "signed-weighted-argument"
file := "signed-weighted-argument"
%%%

设 $`R` 为闭矩形，$`f` 在其上亚纯且在边界解析、非零。将内部零点和极点列在 $`Z` 中，记相应的带符号阶数为 $`m_p`。对在闭矩形各点解析的权函数 $`g`，有
$$`\frac1{2\pi i}\int_{\partial R}g(z)\frac{f'(z)}{f(z)}\,dz
=\sum_{p\in Z}m_p g(p).`
令 $`g=1` 得到按重数计算的零点总数减去极点总数。取 $`g(z)=z` 则得到位置的一阶加权和。

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.rectangleBoundary_signed_argument}

# 矩形上的加权辐角原理
%%%
tag := "weighted-argument-principle"
file := "weighted-argument-principle"
%%%

{index}[加权辐角原理]设 $`f,g` 为整函数，矩形 $`R` 的边界上 $`f` 处处非零。沿边界按逆时针方向积分，可得

$$`\frac{1}{2\pi i}\int_{\partial R}g(s)\frac{f'(s)}{f(s)}\,ds
 =\sum_{\rho\in R^\circ,\,f(\rho)=0}m_\rho\,g(\rho).`

其中 $`m_\rho` 是解析零点阶数。取 $`g=1` 时，积分数出内部零点的总重数；取 $`g(s)=s` 时，积分给出计重数的零点之和。

{docstring weighted_argument_principle_rect_entire}

证明先从 $`f` 中提出有限乘积 $`\prod_\rho(s-\rho)^{m_\rho}`。剩余因子在闭矩形上处处非零，其对数导数乘以 $`g` 后的边界积分为零。对其余各项 $`m_\rho g(s)/(s-\rho)` 使用柯西积分公式即可。

{docstring factor_entire_finite_zeros}

# 跨过有限个简单极点的无穷竖线积分
%%%
tag := "vertical-lines-across-simple-poles"
file := "vertical-lines-across-simple-poles"
%%%

设两条竖线上的积分绝对收敛，带内仅有有限个简单极点。在足够大的高度上若有一致界 $`|f(\sigma+it)|\le D/(1+t^2)`，用高度 $`t` 作积分变量，则右线积分减左线积分等于 $`2\pi\sum_p\operatorname{Res}_{s=p}f(s)`。极点可以处在不同的高度。

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.integral_verticalLines_sub_sum_residues}

# 跨过两个实极点的留数差商
%%%
tag := "vertical-shift-across-two-real-poles"
file := "vertical-shift-across-two-real-poles"
%%%

设 $`a<0<p<b`，且 $`g` 在闭带内解析。将 $`g(w)/[w(w-p)]` 的积分从 $`\Re w=b` 移到 $`\Re w=a`，所经过的两个留数之和是 $`(g(p)-g(0))/p`。这个公式也允许某个留数为零，即相应的奇点可以消去。

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.integral_verticalLines_two_real_poles}

# 矩形边界积分的可加性
%%%
tag := "additivity-along-rectangle-edges"
file := "additivity-along-rectangle-edges"
%%%

若 $`f,g` 在矩形边界各点连续，则 $`f+g` 的边界积分等于两项边界积分之和。沿四条边分别应用区间积分的可加性即可，矩形内部允许有极点。

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.rectangleBoundary_add_on_edges}

# 将矩形沿竖线分割
%%%
tag := "vertical-subdivision-of-contours"
file := "vertical-subdivision-of-contours"
%%%

两块相邻矩形的公共竖边方向相反，相加后消去。若两条候选右边界之间的带内全纯，就可将积分右边界从一条移到另一条。原矩形的其余部分仍允许有极点。

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.continuous_horizontal_of_differentiableAt}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.rectangleBoundary_add_adjacent_vertical}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.rectangleBoundary_eq_of_holomorphic_right_strip}

# 任意右纵线上的水平 Perron 积分
%%%
tag := "horizontal-perron-weight-on-variable-lines"
file := "horizontal-perron-weight-on-variable-lines"
%%%

在高度 $`t\ne0` 的横边上，若 $`|F|\le M`，则 $`F(s)x^s/s` 从实部 $`a` 到 $`b` 的积分模至多 $`Mx^b/(|t|\log x)`。这里 $`a\le b` 且 $`x>1`。直接积分 $`x^\sigma` 去掉了与横边宽度成正比的因子。

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.integral_horizontal_rpow_to_le}

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.norm_horizontal_perron_integral_le}

# 矩形留数与带 Cauchy 核的辐角原理
%%%
tag := "rectangular-simple-residues"
file := "rectangular-simple-residues"
%%%

{index}[矩形围道的留数定理]设 $`F` 在闭矩形 $`R` 内除有限个内点 $`p` 外全纯，并且在每个 $`p` 的去心邻域中可以写成 $`r_p/(s-p)+H_p(s)`，其中 $`H_p` 在 $`p` 处解析。正向沿矩形的四边积分，得到

$$`\int_{\partial R} F(s)\,ds=2\pi i\sum_{p\in R}r_p.`

这个形式只需要知道每个极点附近的主部。例如把 $`F` 乘以在 $`p` 处解析的 $`g`，新的留数就是 $`r_p g(p)`。在 Lean 的表述中，可去奇点对应 $`r_p=0`。

{docstring HasSimplePrincipalPartAt}

{docstring HasSimplePrincipalPartAt.mul_analytic}

{docstring rectangleBoundary_eq_sum_simpleResidues}

若 $`f` 在 $`p` 处有 $`m` 阶零点，则局部可写为 $`f(s)=(s-p)^m v(s)`，其中 $`v(p)\ne0`。因此 $`f'/f` 的留数为 $`m`。在{ref "weighted-argument-principle"}[带权辐角原理]中允许权函数带有一个简单极点，取 $`q` 为矩形内满足 $`f(q)\ne0` 的点，就有

$$`\frac1{2\pi i}\int_{\partial R}\frac{g(s)}{s-q}\frac{f'(s)}{f(s)}\,ds
=g(q)\frac{f'(q)}{f(q)}+\sum_{p:f(p)=0}m_p\frac{g(p)}{p-q}.`

例如 $`f(s)=s-2`，$`g(s)=1`，且矩形包住 $`q=0` 和 $`p=2` 时，两项为 $`-1/2` 与 $`1/2`，围道积分为零。

{docstring hasSimplePrincipalPartAt_logDeriv}

{docstring cauchy_weighted_argument_principle_rect}
