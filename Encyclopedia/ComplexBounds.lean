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
