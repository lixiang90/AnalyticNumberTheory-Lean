import AnalyticNumberTheory.PrimeDistribution.SelbergLocalLogarithm
import AnalyticNumberTheory.PrimeDistribution.SelectedZetaOrdinates
import AnalyticNumberTheory.PrimeDistribution.SelbergSelectedLogDerivative
import AnalyticNumberTheory.PrimeDistribution.LittlewoodArgument
import AnalyticNumberTheory.PrimeDistribution.SelbergLocalExpansion
import AnalyticNumberTheory.PrimeDistribution.SelbergZeroWindows
import AnalyticNumberTheory.PrimeDistribution.ShiftedMangoldtMean
import AnalyticNumberTheory.PrimeDistribution.ZeroTailAsymptotic
import AnalyticNumberTheory.PrimeDistribution.SymmetricZeroCounts
import AnalyticNumberTheory.RiemannZeta.PoissonZeroAsymptotic
import AnalyticNumberTheory.RiemannZeta.LogDerivativeLeft
import AnalyticNumberTheory.RiemannZeta.CenteredPartialFractions
import AnalyticNumberTheory.RiemannZeta.IntegratedArgument
import AnalyticNumberTheory.RiemannZeta.ZeroCounting
import AnalyticNumberTheory.RiemannZeta.ZeroFreeRegion
import AnalyticNumberTheory.PrimeDistribution.ZetaZeroDetector
import AnalyticNumberTheory.RiemannZeta.RightHalfPlaneDisk
import AnalyticNumberTheory.RiemannZeta.ReflectedGrowth
import AnalyticNumberTheory.RiemannZeta.ZeroFreeDiskLog
import AnalyticNumberTheory.RiemannZeta.ZeroGapsFromDisks
import AnalyticNumberTheory.RiemannZeta.RegularLogDerivative
import AnalyticNumberTheory.RiemannZeta.ZeroFreeHalfPlaneDerivative
import VersoManual

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open AnalyticNumberTheory.RiemannZeta

#doc (Manual) "ζ 函数的零点计数与无零区域" =>
%%%
tag := "zeta-zeros"
file := "zeta-zeros"
%%%

{index}[Riemann–von Mangoldt 公式]设 $`N(T)` 按重数计入临界带中所有满足 $`0<\operatorname{Im}(\rho)\le T` 的零点。辐角原理把这个整数与边界上的辐角变化联系起来。Gamma 因子的 Stirling 展开给出光滑主项，在 $`T\ge2` 时有

$$`N(T)=\frac{T}{2\pi}\log\frac{T}{2\pi e}+\frac78+O(\log T).`

{docstring riemannVonMangoldt_asymptotic}

{index}[无零区域]计数控制零点的总数，无零区域则限制它们能靠实部一多近。存在 $`c>0` 使 $`\sigma\ge 1-c/\log(|t|+2)` 的区域没有零点。取素数计数的积分路径时，这条边界决定了能将路径向左移动的距离。

{docstring riemannZeta_zero_free_region}

# 右半平面中 ζ 的值所在的圆盘
%%%
tag := "disk-of-zeta-values-in-the-right-half-plane"
file := "disk-of-zeta-values-in-the-right-half-plane"
%%%

当 $`\operatorname{Re}s\ge2` 时，把 Dirichlet 级数的常数项移到左边，逐项取模得到 $`|\zeta(s)-1|\le\pi^2/6-1`。这个半径在 $`s=2` 处取到，且严格小于 $`3/4`。因此在整个半平面中有 $`\operatorname{Re}\zeta(s)>1/4` 和 $`1/4<|\zeta(s)|<7/4`。

{docstring AnalyticNumberTheory.RiemannZeta.norm_riemannZeta_sub_one_le_basel}

{docstring AnalyticNumberTheory.RiemannZeta.riemannZeta_right_half_plane_disk}

# 函数方程与左半平面的双边增长估计
%%%
tag := "two-sided-zeta-growth-on-left-vertical-lines"
file := "two-sided-zeta-growth-on-left-vertical-lines"
%%%

在固定竖带内，函数方程乘子的模与 $`|t|^{1/2-\sigma}` 同阶。上界来自 Stirling 公式，下界来自同一上界和反射乘子的倒数关系。对固定 $`\sigma<0`，反射后的 ζ 值处于绝对收敛区，因此 $`|\zeta(\sigma+it)|\asymp_\sigma |t|^{1/2-\sigma}`。特别地，在 $`\sigma=-1` 时增长阶为 $`3/2`。给定左界线也能得到其右侧整个半平面上的一致多项式上界。

{docstring AnalyticNumberTheory.RiemannZeta.norm_riemannDualGamma_two_sided_on_strip}

{docstring AnalyticNumberTheory.RiemannZeta.norm_riemannZeta_left_vertical_line}

{docstring AnalyticNumberTheory.RiemannZeta.norm_riemannZeta_half_plane_polynomial}

# 以高处为中心的无零圆盘与 ζ 的对数
%%%
tag := "sublogarithmic-zeta-logarithm-in-a-disk"
file := "sublogarithmic-zeta-logarithm-in-a-disk"
%%%

假设以 $`3+iT` 为中心、半径为 $`6` 的开盘内没有 ζ 零点。从中心的 Euler 对数出发，选择一个全纯分支。在半径 $`5` 的闭盘上其模为 $`O(\log T)`，缩小到半径 $`4` 后得到 $`O((\log T)^\beta)`，其中 $`\beta=\log 4/\log 5<1`。小圆周的常数界来自绝对收敛区。

{docstring AnalyticNumberTheory.RiemannZeta.zetaDiskLogExponent}

{docstring AnalyticNumberTheory.RiemannZeta.zetaDiskLogExponent_mem_Ioo}

{docstring AnalyticNumberTheory.RiemannZeta.exists_log_riemannZeta_on_zero_free_disk}

# 非平凡零点纵坐标之间的有界间距
%%%
tag := "bounded-zero-gaps-from-local-disks"
file := "bounded-zero-gaps-from-local-disks"
%%%

若上述大圆盘无零点，则在 $`-1+iT` 处，对每个固定的 $`\varepsilon>0` 有 $`|\zeta(-1+iT)|\le T^\varepsilon`。函数方程却给出 $`|\zeta(-1+iT)|\gg T^{3/2}`。故当 $`T` 足够大时，该开盘必有非平凡零点。将圆心移至 $`3+i(T+6)`，即得开区间 $`(T,T+12)` 包含零点纵坐标。这里数的是整个临界带里的零点，相邻不同纵坐标之差最终严格小于 $`12`。

{docstring AnalyticNumberTheory.RiemannZeta.subpower_growth_of_zero_free_zeta_disk}

{docstring AnalyticNumberTheory.RiemannZeta.eventually_exists_zero_in_zeta_disk}

{docstring AnalyticNumberTheory.RiemannZeta.eventually_exists_zeta_zero_in_twelve}

{docstring AnalyticNumberTheory.RiemannZeta.eventually_zeta_zero_gap_lt_twelve}

# 用 Dirichlet 多项式探测零点
%%%
file := "zero-detection"
tag := "zero-detection"
%%%

用截断的 Möbius 级数乘以 ζ 函数的有限 Dirichlet 近似。除常数项外，乘积中 $`n\le N` 的系数全部抵消。对于充分大的 $`N`，若 $`\rho` 是零点、$`\Re\rho\ge3/4` 且 $`N\le |\Im\rho|\le 2N`，则剩下的多项式在 $`\rho` 处的模至少为 $`1/2`。这将计数这些零点的问题转化为估计多项式取大值的次数。

{docstring AnalyticNumberTheory.PrimeDistribution.zetaDetector_large_at_zero}

# ζ 函数辐角的一次积分
%%%
tag := "integrated-zeta-argument"
file := "integrated-argument"
%%%

{index}[辐角的一次积分]在零点计数公式中，$`S(t)` 记录 ζ 函数沿折线的辐角变化除以 $`\pi` 的值，在零点高度取右极限。逐点估计 $`S(t)=O(\log t)` 只能直接给出积分的 $`O(T\log T)` 上界。实际上，正负变化相互抵消，$`S_1(T)=\int_0^T S(t)\,dt` 满足

$$`|S_1(T)|\le C\log T\qquad(T\ge8).`

{docstring integratedArgument_abs_le_log}

为看出抵消，引入水平积分 $`P(t)=\int_{1/2}^2\log|\zeta(\sigma+it)|\,d\sigma`。从 ζ 函数中逐一提出局部零点因子后，$`P` 在零点高度仍连续，且 $`P(t)=O(\log t)`。避开零点高度时，$`P'(t)=\pi S(t)-\arg\zeta(2+it)`。有限高度带只有有限个零点高度，因此可以跨过它们积分。

{docstring zeta_horizontalLogMean_bound}

{docstring hasDerivAt_zeta_horizontalLogMean}

在实部二的直线上，Euler 乘积的对数有绝对收敛的 Dirichlet 级数。再除一次对数得到有界原函数，故任意区间上 $`\arg\zeta(2+it)` 的积分绝对值至多为 $`\pi^2/(3\log2)`。这给出 $`S_1` 在两个高度间的精确增量公式。

{docstring abs_integral_arg_riemannZeta_two_le}

{docstring integratedArgument_increment}

# 移除极点后的 ζ 对数导数
%%%
tag := "regular-logarithmic-derivative-of-zeta"
file := "regular-logarithmic-derivative-of-zeta"
%%%

取 $`Z_1(s)=(s-1)\zeta(s)` 在 $`s=1` 的全纯延拓，则 $`Z_1(1)=1`。在 $`s\ne1` 且 $`\zeta(s)\ne0` 处有 $`Z_1'/Z_1=\zeta'/\zeta+1/(s-1)`。该对数导数在 $`1` 处的值是 Euler 常数，在 $`0` 处的值是 $`\log(2\pi)-1`。这两个归一化值可直接用于移线和留数计算。

{docstring AnalyticNumberTheory.RiemannZeta.logDeriv_riemannZeta₁_eq}

{docstring AnalyticNumberTheory.RiemannZeta.differentiableAt_logDeriv_riemannZeta₁}

{docstring AnalyticNumberTheory.RiemannZeta.logDeriv_riemannZeta₁_one}

{docstring AnalyticNumberTheory.RiemannZeta.logDeriv_riemannZeta₁_zero}

# 无零半平面内正则对数导数的高度界
%%%
tag := "regular-logarithmic-derivative-in-a-zero-free-half-plane"
file := "regular-logarithmic-derivative-in-a-zero-free-half-plane"
%%%

令 $`Z_1(s)=(s-1)\zeta(s)`，并在 $`s=1` 取延拓值。若 $`-2\le\theta\le1` 且 $`Z_1` 在 $`\Re s>\theta` 内无零点，则对 $`\theta<\sigma\le2` 及所有实高度有 $`|Z_1'(\sigma+it)/Z_1(\sigma+it)|\le C\log(|t|+2)/(\sigma-\theta)^2`。在圆心 $`3+it` 处归一化后，半径五的圆盘上有一致多项式界。在半径 $`3-\theta` 的无零圆盘内估计对数导数，两个半径之差给出分母中的平方。

{docstring AnalyticNumberTheory.RiemannZeta.norm_riemannZeta₁_on_height_disk}

{docstring AnalyticNumberTheory.RiemannZeta.norm_logDeriv_riemannZeta₁_of_zero_free_half_plane}

# 分离 ζ 对数导数的全部极点
%%%
tag := "centered-zeta-partial-fractions"
file := "centered-partial-fractions"
%%%

{index}[对数导数的部分分式展开]对一个非零位置 $`\omega`，先从 $`1/(s-\omega)` 减去它在原点的值，得到

$$`K_\omega(s)=\frac1{s-\omega}+\frac1\omega
              =\frac{s}{\omega(s-\omega)}.`

这样每个分式在 $`s=0` 消失。当 $`|\omega|\ge 2|s|` 时，它的模至多是 $`2|s|/|\omega|^2`。因此临界带内非平凡零点的倒平方和就足以保证绝对收敛。在原点附近，各项可以使用同一个可求和的上界。

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.centeredPole_eq}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.norm_centeredPole_le}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.tendsto_tsum_centeredPole_zero}

在 $`s\ne 1` 且 $`\zeta(s)\ne0` 时，完整公式为

$$`-\frac{\zeta'}{\zeta}(s)=-\log(2\pi)+K_1(s)
       -\sum_{\rho}K_{\rho}(s)-\sum_{k=1}^\infty K_{-2k}(s).`

每个非平凡零点按解析重数重复，负偶整数各出现一次。$`s=1` 是 ζ 的极点，在负对数导数中留数为 $`+1`；每个零点则贡献其重数的负值。取 $`s=0`，两个无穷级数与 $`K_1` 都消失，所以常数恰是 $`-\log(2\pi)`。

{docstring ZetaZeroEnumeration.summable_centered}

{docstring summable_centered_trivialZetaZero}

{docstring neg_logDeriv_riemannZeta_zero}

{docstring exists_centered_logDeriv_riemannZeta}

# Selberg 平滑公式
%%%
tag := "selberg-log-derivative"
file := "selberg-explicit-formula"
%%%

{index}[Selberg 平滑公式]取 $`x>1`。给 $`n\le x` 的系数以权重一，给 $`x<n\le x^2` 的系数以权重 $`\log(x^2/n)/\log x`，其余系数的权重为零。记这些权重为 $`w_x(n)`。以 $`x=2` 为例，$`n=2` 的权重是一，$`n=3` 的权重是 $`\log(4/3)/\log2`，$`n=4` 的权重是零。这个有限和可以从两个截断处的{ref "integrated-explicit-formula"}[对数加权和]相减得到。

{docstring AnalyticNumberTheory.DirichletSeries.logTaperedSum_eq_difference}

取 $`s\ne 1` 且 $`\zeta(s)\ne0`。将{ref "centered-zeta-partial-fractions"}[对数导数的部分分式展开]平移到 $`s`，新中心处的常数就是 $`-\zeta'(s)/\zeta(s)`。对平移后的展开作 Laplace 反演，得到系数 $`\Lambda(n)n^{-s}` 的对数加权和。

{docstring neg_logDeriv_riemannZeta_translate}

{docstring AnalyticNumberTheory.PrimeDistribution.logWeightedSum_shifted_vonMangoldt}

写 $`K_x(z)=(x^{2z}-x^z)/(z^2\log x)`。在 $`x` 和 $`x^2` 处取差、除以 $`\log x`，便得到
$$`-\frac{\zeta'}{\zeta}(s)=\sum_{n\le x^2}\frac{\Lambda(n)w_x(n)}{n^s}
-K_x(1-s)+\sum_\rho K_x(\rho-s)+\sum_{m\ge1}K_x(-2m-s).`
其中 $`\rho` 遍历所有非平凡零点，按重数计入。两个零点级数都绝对收敛。这个恒等式无需假设黎曼猜想。

{docstring AnalyticNumberTheory.PrimeDistribution.selberg_logDeriv_explicit_formula}

{docstring AnalyticNumberTheory.PrimeDistribution.summable_selberg_zero_slopes}

# 临界线上的 Poisson 零点和
%%%
tag := "critical-line-poisson-mass"
file := "poisson-zero-sum"
%%%

{index}[Poisson 零点和]设黎曼猜想成立，写 $`s=\sigma+it`、$`\delta=\sigma-\tfrac12`。每个零点 $`\rho=\tfrac12+i\gamma` 对 $`\Re(1/(s-\rho))` 的贡献为 $`\delta/(\delta^2+(t-\gamma)^2)`。将这些项按重数相加，记为 $`F(s)`。当 $`\delta>0` 时各项都为正。满足 $`|t-\gamma|\le\delta` 的每个零点至少贡献 $`1/(2\delta)`。

{docstring ZetaZeroEnumeration.poissonMass}

在 $`s\ne 0` 且 $`\xi(s)\ne0` 处有 $`F(s)=\Re(\xi'/\xi)(s)`。证明对 ξ 的 Hadamard 展开取实部，并减去它在 $`1/2` 处的值。泛函方程 $`\xi(s)=\xi(1-s)` 给出 $`\xi'(1/2)=0`，而每个零点在该处的上述贡献也为零。这样便确定了展开中的实常数。

{docstring deriv_xi_half}

{docstring ZetaZeroEnumeration.re_logDeriv_xi_eq_poissonMass}

把 ξ 的 Gamma 因子展开，可得
$$`F(s)=\Re\frac{\zeta'}{\zeta}(s)+\frac12\log\frac{|t|}{2\pi}
+O\!\left(\frac1{|t|}\right).`
这一余项对 $`0<\sigma\le2`、$`|t|\ge2` 内所有满足 $`\zeta(s)\ne0` 的点一致。即使 $`s` 接近零点，误差常数也相同。这里用到的 Gamma 估计是有界竖直带上 $`\Re\psi(z)=\log|\Im z|+O(1/|\Im z|)`，其中 $`\psi=\Gamma'/\Gamma`。

{docstring poissonMass_sub_re_logDeriv_estimate}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.abs_re_digamma_sub_log_height_le}

# 临界线附近短区间中的零点数
%%%
tag := "inverse-loglog-zero-window"
file := "short-zero-windows"
%%%

{index}[短区间中的零点数]在黎曼猜想下，高度 $`T` 附近宽度为 $`2/\log\log T` 的区间里有多少个零点？令 $`L=\log\log T`，则对一切充分大的实数 $`T` 有
$$`N(T+1/L)-N(T-1/L)\ll\frac{\log T}{L}.`
计数按解析重数进行，右端点恰为零点纵坐标时也照常计入。

{docstring AnalyticNumberTheory.PrimeDistribution.zeroCountUpTo_inverse_loglog_window_of_rh}

取 $`s=\tfrac12+\delta+it` 和对数截断参数 $`u\ge1`。若 $`\delta u\ge2`，{ref "selberg-log-derivative"}[Selberg 平滑公式]中所有非平凡零点的总贡献至多为 $`e^{-\delta u}F(s)`，其中 $`F(s)` 是{ref "critical-line-poisson-mass"}[Poisson 零点和]。有限素数幂和由 Chebyshev 的上界控制。把两式结合，由 $`e^{-\delta u}\le e^{-2}` 可将含 $`F(s)` 的项移到同一边，得到
$$`F(s)\ll e^{2u}+\log|t|,\qquad
\left|\frac{\zeta'}{\zeta}(s)\right|\ll e^{2u}+e^{-\delta u}\log|t|.`
估计对 $`\tfrac12<\Re s\le2`、$`|t|\ge2` 一致。

{docstring AnalyticNumberTheory.PrimeDistribution.norm_selberg_zero_sum_le}

{docstring AnalyticNumberTheory.PrimeDistribution.selberg_poissonMass_and_logDeriv_le}

每个满足 $`|\gamma-t|\le\delta` 的零点在 $`F(s)` 中至少贡献 $`1/(2\delta)`。取 $`u=L/4`、$`\delta=8/L`，则 $`\delta u=2`，且 $`e^{2u}=\sqrt{\log T}`。将窗口内的每一项相加，便得到开头的零点数上界。

{docstring AnalyticNumberTheory.PrimeDistribution.sum_multiplicity_le_poissonMass}

{docstring AnalyticNumberTheory.PrimeDistribution.zeroCountUpTo_sub_le_poissonMass}

# ζ 对数导数的局部零点展开
%%%
tag := "selberg-local-log-derivative"
file := "local-log-derivative"
%%%

{index}[ζ 对数导数的局部零点展开]设黎曼猜想成立，$`s=\sigma+it`，$`L=\log\log|t|`。在 $`-1\le\sigma\le2` 内，对所有充分大的 $`|t|` 和满足 $`\zeta(s)\ne0` 的点，一致有
$$`\frac{\zeta'}{\zeta}(s)=
\sum_{|\gamma-t|<1/L}\frac1{s-(\tfrac12+i\gamma)}+O(\log|t|).`
求和窗口是开区间，零点按重数计入。这一展开在逼近某个零点时仍然有效，因为该零点的极点项已单独写出。

{docstring AnalyticNumberTheory.PrimeDistribution.logDeriv_zeta_local_inverse_loglog_strip_of_rh}

{docstring ZetaZeroEnumeration.ordinateWindow}

令 $`\delta=8/L`，取参考点 $`w=\tfrac12+\delta+it`。当 $`|\sigma-\tfrac12|\le\delta` 时，把 ξ 对数导数在 $`s` 和 $`w` 处的展开相减。对于窗口外的零点，$`|w-\rho|\le9|s-\rho|`，所以差值可由 $`\delta/|w-\rho|^2` 的常数倍控制。在窗口内，扣掉 $`1/(s-\rho)` 后留下 $`-1/(w-\rho)`，同样可以求和。两部分的总误差至多为参考点处{ref "critical-line-poisson-mass"}[Poisson 和]的十八倍。

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.norm_centeredPole_sub_window_le}

{docstring ZetaZeroEnumeration.norm_logDeriv_xi_sub_window_le}

在参考点及其右侧，{ref "inverse-loglog-zero-window"}[Selberg 估计]给出对数大小的上界。利用 ξ 的泛函方程可将右半边的估计反射到左半边。最后从 ξ 换回 ζ，Gamma 因子带来的对数导数修正一致为 $`O(\log|t|)`。

{docstring norm_logDeriv_xi_sub_zeta_le}

# 黎曼猜想下的辐角及其积分
%%%
tag := "littlewood-zeta-argument"
file := "littlewood-argument"
%%%

{index}[Littlewood 辐角估计]令 $`S(t)` 为从 $`2` 经 $`2+it` 到 $`\tfrac12+it` 的 ζ 函数连续辐角除以 $`\pi`，令 $`S_1(t)=\int_0^t S(v)\,dv`。在黎曼猜想下，对所有充分大的正高度都有
$$`S(t)=O\!\left(\frac{\log t}{\log\log t}\right),\qquad
S_1(t)=O\!\left(\frac{\log t}{(\log\log t)^2}\right).`
这里沿用{ref "integrated-zeta-argument"}[辐角积分]中的约定，在零点高度给 $`S(t)` 取右极限。

{docstring AnalyticNumberTheory.PrimeDistribution.argumentS_isBigO_log_div_loglog_of_rh}

{docstring AnalyticNumberTheory.PrimeDistribution.integratedArgument_isBigO_log_div_loglog_sq_of_rh}

取 $`u=\tfrac14\log\log t`，在 $`\sigma=\tfrac12+2/u` 处分开水平积分。在靠近临界线的一段，{ref "selberg-local-log-derivative"}[对数导数展开]给出有限个极点。每个极点的虚部积分都是两个反正切之差，绝对值至多为 $`\pi`。窗口内按重数计有 $`O(\log t/u)` 个零点。

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.abs_integral_im_horizontal_pole_le}

对 $`S_1`，水平对数均值的分部积分引入权重 $`\sigma-\tfrac12`。单个极点满足 $`|(\sigma-\tfrac12)\Re(1/(s-\rho))|\le1`，再乘以这段的长度 $`2/u`，就多出一个 $`1/u` 因子。在右边一段，指数衰减项的零阶和一阶矩分别至多为 $`1/u` 和 $`1/u^2`。水平对数均值在零点高度仍连续，因而积分辐角的界也延伸到这些高度。

{docstring horizontalLogMean_zeta_eq_real_moment}

{docstring AnalyticNumberTheory.PrimeDistribution.selberg_horizontal_logDeriv_integrals}

# ζ 对数的局部零点展开
%%%
tag := "selberg-local-logarithm"
file := "local-logarithm"
%%%

{index}[ζ 对数的局部零点展开]在黎曼猜想下，令 $`s=\sigma+it`、$`L=\log\log|t|`。当 $`|t|` 充分大、$`\tfrac12\le\sigma\le2` 且 $`\zeta(s)\ne0` 时，有一致估计
$$`\log\zeta(s)=\sum_{|\gamma-t|<1/L}\log(s-\rho)
+O\!\left(\frac{\log|t|\,\log L}{L}\right).`
零点按重数计入。左边从 $`2+it` 处的 Euler 对数沿水平线延拓，右边每一项取主值对数。这个约定也给出了临界线上每个正则点的值，适用于正、负两种高度。

{docstring AnalyticNumberTheory.PrimeDistribution.horizontalLogZeta_local_inverse_loglog_of_rh}

{docstring horizontalLogZeta}

{docstring exp_horizontalLogZeta}

在 $`\sigma>\tfrac12` 时，水平延拓与{ref "rh-zeta-logarithm"}[Euler 乘积确定的全纯分支]相同。为估计误差，取 $`u=L/4` 和 $`b=\max(\sigma,\tfrac12+2/u)`。对{ref "selberg-local-log-derivative"}[对数导数的局部展开]从 $`\sigma` 积到 $`b`，每个极点给出 $`\log(s-\rho)-\log(b+it-\rho)`，剩余误差为 $`O(\log|t|/L)`。从 $`b` 再积到 $`2`，Selberg 估计给出同阶的界。

{docstring horizontalLogZeta_eq_slitLogZeta}

{docstring AnalyticNumberTheory.PrimeDistribution.horizontalLogZeta_sub_normalized_window_le_of_rh}

窗口内至多有 $`O(\log|t|/L)` 个零点。参考点与其中每个零点的距离介于 $`1/L` 和 $`3` 之间，因而 $`|\log(b+it-\rho)|=O(\log L)`。将这些参考值逐项加回，就得到绝对误差中的 $`\log L=\log\log\log|t|`。

{docstring AnalyticNumberTheory.PrimeDistribution.selberg_horizontalLogZeta_and_window_le}

# 在单位区间内选取一个共同高度
%%%
tag := "zeta-selected-ordinate"
file := "selected-ordinate"
%%%

{index}[ζ 函数的共同高度]假设黎曼猜想成立。对每个充分大的 $`|T|`，在 $`[T,T+1]` 中都能选到一个 $`t`，使同一条水平线上的每一个 $`\tfrac12\le\sigma\le2` 同时满足
$$`|\log\zeta(\sigma+it)|\le B,\qquad e^{-B}\le|\zeta(\sigma+it)|\le e^B,\qquad
B=C\,\frac{\log|t|}{\log\log|t|}.`
对数从 Euler 乘积所在半平面沿水平线延拓。高度的选择使下界一直延伸到临界线。区间可以在正半轴或负半轴上。

{docstring AnalyticNumberTheory.PrimeDistribution.exists_ordinate_horizontalLogZeta_and_modulus_of_rh}

取 $`d=1/(4u)`。在 $`[T,T+d]` 中选择 $`t` 时，所有可能落入 $`|t-\gamma|<d` 的零点都属于固定窗口 $`|\gamma-T|<2d`。设这个大窗口按重数含有 $`N` 个纵坐标。对数奇点可积，在一个实区间上取平均，能找到 $`t` 避开所有这些纵坐标，且
$$`\sum_{|\gamma-T|<2d}-\log\!\left(\frac{|t-\gamma|}{4d}\right)\le 8N+1.`

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.exists_point_logarithmic_separation}

在{ref "selberg-local-logarithm"}[局部零点展开]中，从 $`s=\sigma+it` 向右移至参考点，移动距离至多 $`8d`。每项对数增量的范数至多为 $`\log 3+2\pi-\log(|t-\gamma|/(4d))`。将其求和，再用{ref "inverse-loglog-zero-window"}[短窗口零点计数]给出的 $`N\ll\log|T|/u`，就得到整条水平线上的估计。最后取 $`u=\tfrac14\log\log(|T|-1)`。

{docstring AnalyticNumberTheory.PrimeDistribution.norm_horizontalLogZeta_le_logarithmic_distances}

{docstring AnalyticNumberTheory.PrimeDistribution.exists_ordinate_horizontalLogZeta_le_of_cutoff}


还可以要求同一个 $`t` 对整段 $`\tfrac12\le\sigma\le2` 同时满足
$$`\left|\frac{\zeta'}{\zeta}(\sigma+it)\right|\le C\log|t|.`
为此，把大窗口中的零点纵坐标作为{ref "common-ray-pole-sum"}[有限极点和]的参数。该引理选出的 $`t` 使近邻极点和一致为 $`O((N+1)/d)`。按重数有 $`N\ll\log|t|/u` 且 $`d=1/(4u)`，所以这项为 $`O(\log|t|)`。{ref "selberg-local-log-derivative"}[Selberg 对数导数展开]的余项也是这个量级。

{docstring AnalyticNumberTheory.PrimeDistribution.exists_ordinate_logDeriv_logZeta_and_modulus_of_rh}

在此高度，从 $`\sigma` 向右积分到 $`\max(\sigma,\tfrac12+2/u)`，长度至多 $`2/u`，因此对数变化量为 $`O(\log|t|/u)`。参考点处的 Euler 对数已有同阶上界。这样选出的高度同时给出对数估计和模长下界。

{docstring AnalyticNumberTheory.PrimeDistribution.exists_ordinate_logDeriv_and_horizontalLogZeta_le_of_cutoff}

{docstring AnalyticNumberTheory.PrimeDistribution.selberg_window_bounds_on_short_interval}

# ζ 对数导数在左半平面的增长
%%%
tag := "zeta-left-log-derivative"
file := "left-log-derivative"
%%%

{index}[ζ 对数导数的反射]记 $`D=\zeta'/\zeta`，$`\psi_\Gamma=\Gamma'/\Gamma`。实无穷位的因子为
$`\Gamma_{\mathbb R}(s)=\pi^{-s/2}\Gamma(s/2)`。对其取对数导数，再对完成的 ζ 函数使用函数方程，就得到在 $`\Re s<0` 且避开负偶整数时成立的反射公式

$$`D(s)=\log\pi-D(1-s)-\tfrac12\psi_\Gamma(s/2)-\tfrac12\psi_\Gamma((1-s)/2).`

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.logDeriv_gammaReal}

{docstring logDeriv_zeta_reflect_gamma}

在 $`\Re s\le-1/2` 内，反射点满足 $`\Re(1-s)\ge3/2`，此时 $`D(1-s)` 由绝对收敛的 von Mangoldt 级数一致控制。若 $`s` 与所有非正偶整数的距离至少为 $`d>0`，则存在同一个绝对常数 $`C`，使得

$$`|D(s)|\le d^{-1}+5\log(|s|+3)+C.`

{docstring norm_logDeriv_zeta_left_le_inv_add_log}

取 $`|\Im s|\ge1` 时可用 $`d=1`。取 $`\Re s=-1,-3,-5,\ldots` 时也可用 $`d=1`，即使 $`\Im s=0`。这些水平线和竖线可用作往左移动 Perron 积分时的矩形边界。

{docstring norm_logDeriv_zeta_left_edges}

# 零点纵坐标的平方倒数尾和
%%%
tag := "positive-zero-reciprocal-tail"
file := "reciprocal-square-tail"
%%%

记 $`\rho=\beta+i\gamma`，每个非平凡零点按重数计。正纵坐标超过 $`T\ge2` 的零点满足精确的分部求和公式

$$`\sum_{\gamma>T}\frac{1}{\gamma^2}
=\int_T^\infty \frac{2(N(u)-N(T))}{u^3}\,du.`

对于 $`\gamma>T`，单个零点对积分的贡献是从 $`u=\gamma` 起累积的，恰为 $`1/\gamma^2`。这个写法也适用于 $`T` 本身是零点纵坐标的情形。

{docstring AnalyticNumberTheory.PrimeDistribution.positiveZeroReciprocalSquareTail_eq_integral}

将 Riemann–von Mangoldt 公式代入，得到

$$`\sum_{\gamma>T}\frac{1}{\gamma^2}
=\frac{\log(T/(2\pi))+1}{2\pi T}
+O\!\left(\frac{\log T}{T^2}\right).`

{docstring AnalyticNumberTheory.PrimeDistribution.positiveZeroReciprocalSquareTail_two_term}

计入所有 $`\gamma=T` 的零点，只会增加该高度的总重数除以 $`T^2`。单位高度区间的零点计数为 $`O(\log T)`，所以两项展开和误差界都保留。取首项就得到 $`\sum_{\gamma\ge T}\gamma^{-2}=(\log T)/(2\pi T)+O(1/T)`。

{docstring AnalyticNumberTheory.PrimeDistribution.tsum_positiveZero_div_im_sq_two_term}

{docstring AnalyticNumberTheory.PrimeDistribution.tsum_positiveZero_div_im_sq_main_term}

共轭把每个正纵坐标配给一个负纵坐标，两个零点的解析重数相同。临界带内没有实零点，所以 $`\lvert\gamma\rvert\le T` 内的总重数恰为 $`2N(T)`。这个恒等式也覆盖 $`T` 恰为零点纵坐标的情形。

{docstring AnalyticNumberTheory.PrimeDistribution.sum_nontrivialZerosUpTo_multiplicity_eq_twice}

若同时计入两侧的端点，平方倒数尾和为

$$`\sum_{\lvert\gamma\rvert\ge T}\frac1{\gamma^2}
=\frac{\log(T/(2\pi))+1}{\pi T}
+O\!\left(\frac{\log T}{T^2}\right).`

{docstring AnalyticNumberTheory.PrimeDistribution.tsum_zeroMultiplicity_div_im_sq_two_term}

因此给定任意 $`c>1/\pi`，对充分大的 $`T`，上下两侧合计的零点数至多为 $`cT\log T`，尾和至多为 $`c\log T/T`。这两个上界都只用到了 Riemann–von Mangoldt 公式和共轭对称性。

{docstring AnalyticNumberTheory.PrimeDistribution.eventually_symmetric_zero_count_le}

{docstring AnalyticNumberTheory.PrimeDistribution.eventually_symmetric_zero_tail_le}
