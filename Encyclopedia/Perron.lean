import AnalyticNumberTheory.DirichletSeries.HalfIntegerPerron
import AnalyticNumberTheory.DirichletSeries.PerronRectangle
import AnalyticNumberTheory.DirichletSeries.SharpPerron
import AnalyticNumberTheory.DirichletSeries.Perron
import AnalyticNumberTheory.DirichletSeries.LogPerronTruncation
import AnalyticNumberTheory.DirichletSeries.LogPerronOrdinary
import AnalyticNumberTheory.DirichletSeries.LogPerronPolynomials
import AnalyticNumberTheory.DirichletSeries.TranslatedRiesz
import AnalyticNumberTheory.DirichletSeries.PositiveRieszMeans
import AnalyticNumberTheory.DirichletSeries.QuarticRieszKernel
import AnalyticNumberTheory.DirichletSeries.PerronKernelTransition
import AnalyticNumberTheory.DirichletSeries.PerronNearBand
import AnalyticNumberTheory.DirichletSeries.PerronCutoffLine
import AnalyticNumberTheory.DirichletSeries.PerronCutoffDistance
import AnalyticNumberTheory.PrimeDistribution.FinitePerronWeights
import AnalyticNumberTheory.DirichletSeries.LogarithmicCutoffDifferences
import AnalyticNumberTheory.DirichletSeries.LogPerronDifferenceBounds
import AnalyticNumberTheory.DirichletSeries.SharpPerronMeanBounds
import AnalyticNumberTheory.DirichletSeries.SharpPerronIntegralBounds
import AnalyticNumberTheory.DirichletSeries.LinearMeanDifferences
import AnalyticNumberTheory.DirichletSeries.LinearRieszContour
import AnalyticNumberTheory.DirichletSeries.UnitDifferenceBounds
import AnalyticNumberTheory.DirichletSeries.UnitDifferenceShift
import AnalyticNumberTheory.DirichletSeries.ShiftedPerron
import AnalyticNumberTheory.DirichletSeries.PerronNearest
import AnalyticNumberTheory.DirichletSeries.PerronWeightedKernel
import AnalyticNumberTheory.DirichletSeries.PerronBandErrors
import AnalyticNumberTheory.DirichletSeries.NearestPerron
import AnalyticNumberTheory.DirichletSeries.PerronEndpoints
import AnalyticNumberTheory.DirichletSeries.ShiftedSmoothing
import AnalyticNumberTheory.DirichletSeries.MellinTruncation
import AnalyticNumberTheory.DirichletSeries.PerronResidueKernel
import AnalyticNumberTheory.DirichletSeries.PerronResidueShift
import AnalyticNumberTheory.DirichletSeries.PerronSideBounds
import AnalyticNumberTheory.DirichletSeries.PerronResidueError
import VersoManual

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open AnalyticNumberTheory.DirichletSeries

#doc (Manual) "Perron 反演与截断端点" =>
%%%
tag := "perron-inversion"
file := "perron-inversion"
%%%

{index}[Perron 公式]设 $`c>0`。将 $`y^z/z` 沿直线段 $`z=c+it,\ -T\le t\le T` 积分，并乘以 $`1/(2\pi i)`，可以从 $`y` 的大小读出一个阶跃函数。随着 $`T` 趋于无穷，极限在 $`0<y<1` 时为零，在 $`y>1` 时为一，在 $`y=1` 时为二分之一。

{docstring tendsto_perronKernel}

取 $`y=x/n`，就能从 Dirichlet 级数中选出 $`n<x` 的系数。若要得到平滑的部分和，可以把分母换成 $`z(z+1)\cdots(z+k)`，同时把分子换成 $`x^{z+k}`。此时 $`a_n` 的权重为 $`(x-n)^k/k!`，而 $`n=x` 的权重在 $`k\ge1` 时为零。

{docstring riesz_perron_formula}

# 对数平滑与有限高度
%%%
tag := "logarithmic-perron"
file := "logarithmic-smoothing"
%%%

在 $`s=\sigma+it`、$`\sigma>0` 上，把 Perron 核的分母取为 $`s^2`。沿整条直线积分，得到实变量 $`v` 的正部

$$`\frac{1}{2\pi}\int_{\mathbb R}\frac{e^{(\sigma+it)v}}{(\sigma+it)^2}\,dt
  =\max(v,0).`

这是函数 $`v\mapsto v` 在正半轴上的 Laplace 反演。零延拓在原点连续，所以 $`v=0` 处的值也是零。被积函数的模为 $`e^{\sigma v}/(\sigma^2+t^2)`。

{docstring integral_logPerronKernel}

令 $`F(s)=\sum a_n e^{-\lambda_n s}`，并且 $`M_\sigma=\sum |a_n|e^{-\sigma\lambda_n}<\infty`。逐项使用核公式，每个指数的权重都是 $`(u-\lambda_n)_+`。即使纵线正好落在绝对收敛域的边界，只要 $`M_\sigma` 有限，这个推导仍然成立。

{docstring DirichletFrequency.logPerron_formula}

若只积分到高度 $`-T\le t\le T`，两端尾积分中分别使用 $`(\sigma^2+t^2)^{-1}\le t^{-2}`，归一化后的总误差至多为 $`M_\sigma e^{\sigma u}/(\pi T)`。

{docstring DirichletFrequency.norm_truncated_logPerron_sub_sum_le}

对普通 Dirichlet 级数，取 $`u=\log x`、$`\lambda_n=\log n` 后得到

$$`\sum_{n\le x}a_n\log(x/n)=\frac{1}{2\pi}\int_{\mathbb R}
   F(\sigma+it)\frac{x^{\sigma+it}}{(\sigma+it)^2}\,dt.`

{docstring logWeightedSum_eq_perron}

权重 $`\log(x/n)` 也等于 $`\int_n^x dt/t`。交换有限求和与积分就得到系数部分和的积分表示。比较两个截点 $`0<x\le y` 的平滑和时，所有 $`n\le x` 的项共同多出 $`\log(y/x)`，余项只含 $`x<n\le y` 的系数。

{docstring logWeightedSum_eq_integral}

{docstring logWeightedSum_sub_eq_short_sum}

# 半步对数差精确恢复整数截点
%%%
tag := "sharp-sums-from-logarithmic-half-steps"
file := "sharp-sums-from-logarithmic-half-steps"
%%%

记 $`S(x)=\sum_{n\le x}a_n\log(x/n)`。正整数 $`N` 到 $`N+1/2` 之间没有新项，而每个已有项的对数权都增加了 $`\ell_N=\log(1+1/(2N))`。所以 $`(S(N+1/2)-S(N))/\ell_N=\sum_{n\le N}a_n`，端点 $`a_N` 带全权。归一化因子满足 $`1/\ell_N\le 2N+1`。

{docstring AnalyticNumberTheory.DirichletSeries.logWeightedSum_sub_of_floor_eq}

{docstring AnalyticNumberTheory.DirichletSeries.logWeightedSum_half_step}

{docstring AnalyticNumberTheory.DirichletSeries.inv_log_half_step_le}

# 尖锐截点在两段高度上的积分权
%%%
tag := "vertical-weight-of-a-sharp-perron-difference"
file := "vertical-weight-of-a-sharp-perron-difference"
%%%

写 $`s=\sigma+it`，其中 $`0<\sigma\le1`。在两个截点处相减并除以 $`\ell_N` 后，被积函数的模至多为 $`3N^\sigma |F(s)|\min(1/|s|,(2N+1)/|s|^2)`。小高度的估计来自指数增量，大高度保留平方分母。积分权关于高度连续，且随着上界参数增大而单调增加。

{docstring AnalyticNumberTheory.DirichletSeries.sharpPerronWeight}

{docstring AnalyticNumberTheory.DirichletSeries.sharpPerronWeight_nonneg}

{docstring AnalyticNumberTheory.DirichletSeries.sharpPerronWeight_mono}

{docstring AnalyticNumberTheory.DirichletSeries.continuous_sharpPerronWeight}

{docstring AnalyticNumberTheory.DirichletSeries.norm_logPerronTrace_half_step_le}

# 有限高度矩延伸到整条 Perron 纵线
%%%
tag := "sharp-perron-moments-on-the-whole-line"
file := "sharp-perron-moments-on-the-whole-line"
%%%

记 $`w_{\sigma,H}(t)=\min(1/|s|,H/|s|^2)`，其中 $`s=\sigma+it`。若非负密度 $`a` 在每个 $`T\ge H\ge2` 上满足 $`\int_{-T}^{T}a(t)/|s|\,dt\le B(\log(qT))^k`，则整轴上的 $`\int w_{\sigma,H}(t)a(t)\,dt` 至多为 $`C_k B(\log(qH))^k`。因高度超过 $`H` 后多出一个衰减因子，对数次数得以保留。当 $`\sigma\ge1/2` 时，积分权本身的总质量为 $`O(\log H)`。

{docstring AnalyticNumberTheory.DirichletSeries.sharpPerron_integral_of_truncated_moment}

{docstring AnalyticNumberTheory.DirichletSeries.sharpPerronWeight_integral}

# 同时控制所有整数截点的范数积分
%%%
tag := "common-integral-bound-for-sharp-perron-sums"
file := "common-integral-bound-for-sharp-perron-sums"
%%%

设原有对数 Perron 积分绝对收敛。把半步差分的逐点估计放入积分，再把过渡高度从 $`2N+1` 提升为 $`2X+1`，得到所有 $`1\le N\le X` 共用的上界 $`3X^\sigma\int_{\mathbb R}w_{\sigma,2X+1}(t)|F(\sigma+it)|\,dt`。这一步保证随后可以把截点取到上确界。

{docstring AnalyticNumberTheory.DirichletSeries.integrable_sharpPerronWeight_mul_norm}

{docstring AnalyticNumberTheory.DirichletSeries.norm_logPerronIntegral_half_step_le}

# 任意阶的对数权与 Riesz 权
%%%
tag := "higher-perron-means"
file := "higher-perron-means"
%%%

设 $`k\ge1` 是整数，$`s=\sigma+it` 且 $`\sigma>0`。在{ref "logarithmic-perron"}[一阶对数平滑]中，$`s^2` 给出一次权。将分母换成 $`s^{k+1}`，得到正部的 $`k` 次幂

$$`\frac1{2\pi}\int_{\mathbb R}\frac{e^{sv}}{s^{k+1}}\,dt
=\frac{(\max(v,0))^k}{k!}.`

这是正半轴上 $`v^k/k!` 的 Laplace 反演。$`k\ge1` 使零延拓在原点连续，而且积分沿整条直线绝对收敛。

{docstring integrable_powerLogPerronKernel}

{docstring integral_powerLogPerronKernel}

令 $`A(s)=\sum_n a_n e^{-\lambda_n s}` 在选定的直线上绝对收敛。每一项的指数因子把核的自变量从 $`u` 平移到 $`u-\lambda_n`。若反演所得的权 $`w(v)` 在 $`v<0` 时消失，积分便只留下有限和 $`\sum_{\lambda_n\le u}a_n w(u-\lambda_n)`。

{docstring DirichletFrequency.smoothedPerron_formula}

对重复因子 $`s^{k+1}` 和连续平移的因子 $`s(s+1)\cdots(s+k)`，令 $`v=u-\lambda_n\ge0`。它们分别给出

$$`w_{\log}(v)=\frac{v^k}{k!},\qquad
w_{\mathrm R}(v)=\frac{(1-e^{-v})^k}{k!}.`

两种权在截点 $`\lambda_n=u` 都取零。这两个公式都允许积分线位于实际绝对收敛的边界。

{docstring DirichletFrequency.powerLogPerron_formula}

{docstring DirichletFrequency.rieszPerron_formula}

对于普通 Dirichlet 级数，取 $`u=\log x` 和 $`\lambda_n=\log n`，两种权分别变成 $`(\log(x/n))^k/k!` 与 $`(1-n/x)^k/k!`。例如在 $`x=4`、$`k=2` 时，$`n=1` 的两种权分别是 $`(\log 4)^2/2` 和 $`9/32`。

{docstring powerLogWeightedSum_eq_perron}

# 复平移后的 Mellin 积分与绝对收敛
%%%
tag := "shifted-mellin-integrability"
file := "shifted-mellin-integrability"
%%%

设 $`A(s)=\sum_{n\ge1}a(n)n^{-s}`，$`s_0=\sigma_0+it_0`，$`x>0`。在 $`s=b+it` 上记
$$`B=\sum_{n\ge1}|a(n)|n^{-\sigma_0-b},\qquad G_K(t)=A(s_0+s)x^sK(s).`
若 $`B<\infty`，则 $`|G_K(t)|\le Bx^b|K(b+it)|`。因此沿这条直线绝对可积的核，乘上级数和尺度因子后仍绝对可积。这里也包括绝对收敛横坐标所在的直线，只要该线上绝对收敛。
以下用 $`I(K)=(2\pi)^{-1}\int_{\mathbb R}G_K(t)\,dt` 表示反演积分，参数化时 $`ds=i\,dt` 已消去分母中的 $`i`。

{docstring AnalyticNumberTheory.DirichletSeries.shiftedMellinIntegrand}

{docstring AnalyticNumberTheory.DirichletSeries.integrable_shiftedMellinIntegrand}

# 指数平滑与复平移的 Gamma 积分
%%%
tag := "shifted-gamma-inversion"
file := "shifted-gamma-inversion"
%%%

取 $`b,x>0`，且级数在 $`s_0+b` 绝对收敛。Gamma 函数的 Mellin 反演给出
$$`\sum_{n\ge1}a(n)n^{-s_0}e^{-n/x}
=\frac1{2\pi}\int_{\mathbb R}A(s_0+b+it)x^{b+it}\Gamma(b+it)\,dt.`
每项取 Mellin 变量 $`n/x`。绝对收敛保证可交换求和与积分。结论用 $`\mathrm{HasSum}` 同时给出级数的收敛性与和值。

{docstring AnalyticNumberTheory.DirichletSeries.integrable_shiftedGamma}

{docstring AnalyticNumberTheory.DirichletSeries.hasSum_shiftedGamma}

# 复平移的对数幂均值
%%%
tag := "shifted-logarithmic-inversion"
file := "shifted-logarithmic-inversion"
%%%

设 $`k\ge1` 为整数，$`x,b>0`，且 $`A` 在 $`s_0+b` 绝对收敛。取 $`s=b+it`，则
$$`\frac1{k!}\sum_{1\le n\le x}a(n)n^{-s_0}\log^k\!\frac xn
=\frac1{2\pi}\int_{\mathbb R}\frac{A(s_0+s)x^s}{s^{k+1}}\,dt.`
分母多出的 $`k` 次幂使纵线积分绝对收敛。若 $`x` 是整数，末项权重为零。若 $`0<x<1`，左边为空和，右边也为零。

{docstring AnalyticNumberTheory.DirichletSeries.integrable_shiftedPowerLog}

{docstring AnalyticNumberTheory.DirichletSeries.shifted_powerLog_perron}

# 归一化 Riesz 均值与复平移
%%%
tag := "shifted-normalized-riesz"
file := "shifted-normalized-riesz"
%%%

令 $`D_k(s)=\prod_{j=0}^k(s+j)`。对正整数 $`k`，令 $`s=b+it`，$`x,b>0`，并假设 $`A` 在 $`s_0+b` 绝对收敛，则
$$`\frac1{k!}\sum_{1\le n\le x}a(n)n^{-s_0}\left(1-\frac nx\right)^k
=\frac1{2\pi}\int_{\mathbb R}\frac{A(s_0+s)x^s}{D_k(s)}\,dt.`
乘以 $`x^k` 就回到权为 $`(x-n)^k/k!` 的 Riesz 公式。系数侧的换算对 $`k=0` 也成立，纵线绝对可积性的证明则用到了 $`k\ge1`。

{docstring AnalyticNumberTheory.DirichletSeries.normalizedRieszSum}

{docstring AnalyticNumberTheory.DirichletSeries.mul_normalizedRieszSum}

{docstring AnalyticNumberTheory.DirichletSeries.integrable_shiftedRiesz}

{docstring AnalyticNumberTheory.DirichletSeries.shifted_riesz_perron}

# 用核的幂次衰减估计 Mellin 积分尾部
%%%
tag := "mellin-power-tail"
file := "mellin-power-tail"
%%%

记 $`I_T(K)=(2\pi)^{-1}\int_{-T}^T A(s_0+s)x^sK(s)\,dt`，其中 $`s=b+it`。设整个纵线积分绝对收敛，$`B=\sum_n|a(n)|n^{-\Re s_0-b}<\infty`。若 $`t\ne0` 时 $`|K(s)|\le M/|t|^{k+1}`，则对 $`x,T>0` 和正整数 $`k` 有
$$`|I(K)-I_T(K)|\le\frac{Bx^bM}{\pi kT^k}.`
两端各用一次 $`\int_T^\infty t^{-k-1}\,dt=1/(kT^k)`。两段相加抵消了归一化因子中的 $`2`。

{docstring AnalyticNumberTheory.DirichletSeries.norm_mellin_truncation_le}

{docstring AnalyticNumberTheory.DirichletSeries.norm_shiftedMellin_truncation_le}

# 指数平滑的任意阶截断误差
%%%
tag := "shifted-gamma-height-error"
file := "shifted-gamma-height-error"
%%%

设 $`s=b+it`，$`b>0`。反复用 Gamma 递推式可得
$$`\Gamma(s+k+1)=D_k(s)\Gamma(s),\qquad
|\Gamma(s)|\le\frac{\Gamma(b+k+1)}{|t|^{k+1}}\quad(t\ne0).`
这是因为每个 $`|s+j|\ge|t|`，而定义积分给出 $`|\Gamma(s+k+1)|\le\Gamma(b+k+1)`。令 $`B=\sum_n|a(n)|n^{-\Re s_0-b}<\infty`，对任意正整数 $`k`，将指数平滑的反演积分截在 $`\pm T`，误差至多为 $`Bx^b\Gamma(b+k+1)/(\pi kT^k)`。这里 $`k` 可以随估计需要选取。

{docstring AnalyticNumberTheory.DirichletSeries.rieszDenom_mul_Gamma}

{docstring AnalyticNumberTheory.DirichletSeries.norm_Gamma_le_riesz_power}

{docstring AnalyticNumberTheory.DirichletSeries.shiftedGamma_truncation_le}

# 两种有限平滑和的共同高度误差
%%%
tag := "shifted-log-riesz-height-error"
file := "shifted-log-riesz-height-error"
%%%

对 $`s=b+it` 有 $`|s^{k+1}|\ge |t|^{k+1}` 和 $`|D_k(s)|\ge |t|^{k+1}`。因此当 $`x,b,T>0`、$`k\ge1` 时，对数幂和归一化 Riesz 反演在高度 $`T` 处都有相同的误差上界
$$`\frac{x^b}{\pi k T^k}\sum_{n\ge1}|a(n)|n^{-\Re s_0-b}.`
只需右边的级数收敛。特别地，二阶平滑已将高度误差降到 $`T^{-2}` 量级，截点到最近整数的距离也不再出现。

{docstring AnalyticNumberTheory.DirichletSeries.shiftedPowerLog_truncation_le}

{docstring AnalyticNumberTheory.DirichletSeries.shiftedRiesz_truncation_le}

# 从一阶 Riesz 均值恢复单个系数
%%%
tag := "recovering-coefficients-by-additive-riesz-differences"
file := "recovering-coefficients-by-additive-riesz-differences"
%%%

对任意复系数列，记 $`L_a(x)=\sum_{1\le n\le x}a_n(x-n)`。当 $`x\ge0` 时，一步差分 $`L_a(x+1)-L_a(x)` 等于截至 $`\lfloor x\rfloor` 的部分和加上 $`(x-\lfloor x\rfloor)a_{\lfloor x\rfloor+1}`。因此在整数 $`m` 处，二次差分 $`L_a(m+2)-2L_a(m+1)+L_a(m)` 恰好恢复 $`a_{m+1}`。这些恒等式只涉及有限和。

{docstring AnalyticNumberTheory.DirichletSeries.linearRieszMean}

{docstring AnalyticNumberTheory.DirichletSeries.linearRieszMean_eq_sum}

{docstring AnalyticNumberTheory.DirichletSeries.linearWeightedSum_add_one_sub}

{docstring AnalyticNumberTheory.DirichletSeries.linearWeightedSum_nat_succ_sub}

{docstring AnalyticNumberTheory.DirichletSeries.linearWeightedSum_second_difference}

# 一阶 Riesz 积分中的简单极点与差分核
%%%
tag := "simple-pole-in-the-first-riesz-contour"
file := "simple-pole-in-the-first-riesz-contour"
%%%

竖线上的核 $`x^s/(s(s+1))` 从绝对收敛的 Dirichlet 级数恢复归一化均值 $`L_a(x)/x`。在 $`c>1` 的积分线上，将函数取为 $`1/(s-1)`，换元 $`w=s-1` 后即得二阶 Riesz 核。其贡献在 $`x\ge1` 时为 $`x(1-x^{-1})^2/2`，在 $`0<x<1` 时为零。相邻截点的差也可直接放进被积函数，得到分子 $`(x+1)^{s+1}-x^{s+1}`。

{docstring AnalyticNumberTheory.DirichletSeries.linearRieszIntegrand}

{docstring AnalyticNumberTheory.DirichletSeries.linearRieszIntegral}

{docstring AnalyticNumberTheory.DirichletSeries.linearRieszIntegral_lSeries}

{docstring AnalyticNumberTheory.DirichletSeries.linearRieszIntegral_one_pole}

{docstring AnalyticNumberTheory.DirichletSeries.unitDifferenceRieszIntegrand}

{docstring AnalyticNumberTheory.DirichletSeries.integral_unitDifferenceRieszIntegrand}

# Riesz 差分核的两段高度估计
%%%
tag := "low-and-high-frequencies-of-a-riesz-difference"
file := "low-and-high-frequencies-of-a-riesz-difference"
%%%

设 $`|G(\sigma+it)|\le D\log(|t|+2)`。在 $`1/2\le\sigma\le2` 上用相邻复幂差的两个估计，得到一个可积上界，它在 $`|t|+2=x+2` 附近切换。由此差分核的积分绝对收敛，积分的模至多为 $`450Dx^\sigma(1+\log(x+2))^2`。估计对所有实截点 $`x\ge1` 成立。

{docstring AnalyticNumberTheory.DirichletSeries.norm_unitDifferenceRieszIntegrand_le_logarithmicCutoffWeight}

{docstring AnalyticNumberTheory.DirichletSeries.norm_integral_unitDifferenceRieszIntegrand_le}

# 对数增长带内的 Riesz 差分移线
%%%
tag := "shifting-a-riesz-difference-in-a-logarithmic-strip"
file := "shifting-a-riesz-difference-in-a-logarithmic-strip"
%%%

若 $`G` 在 $`1/2\le a\le\Re s\le b\le2` 的闭带上全纯且只有对数增长，差分核的积分可从 $`b` 移到 $`a`。沿高度 $`\pm T` 的横边使用两个端点的独立上界，横边贡献随 $`T\to\infty` 消失。左侧积分的估计保留 $`x^a`，因而左移给出的幂次节省可以直接用于计数误差。

{docstring AnalyticNumberTheory.DirichletSeries.integral_unitDifferenceRieszIntegrand_shift}

# 平移狄利克雷级数的 Riesz 反演
%%%
tag := "translated-riesz-inversion"
file := "translated-riesz-inversion"
%%%

设 $`G(s)=\sum a_n n^{-s}` 在 $`\Re s>1` 绝对收敛，$`\Re\rho\ge0`。在直线 $`\Re w=2` 上对 $`G(\rho+w)x^w/[w(w+1)\cdots(w+k)]` 积分，乘以 $`k!/(2\pi i)`，得到 $`n\le x` 上带权 $`a_n n^{-\rho}(1-n/x)^k` 的有限和。对任意正整数 $`k` 公式都成立，整数截点的末项权为零。

{docstring AnalyticNumberTheory.DirichletSeries.rieszCutoffWeight}

{docstring AnalyticNumberTheory.DirichletSeries.translated_riesz_formula}

# 正系数 Riesz 均值的下界
%%%
tag := "lower-bound-for-positive-riesz-means"
file := "lower-bound-for-positive-riesz-means"
%%%

若 $`a_1=1`，各系数的实部非负，且平移量 $`\beta` 为实数，则在 $`x\ge1` 时，仅保留 $`n=1` 的项就给出 $`(1-1/x)^k` 的下界。配合平移反演，便得到相同的归一化积分实部下界。

{docstring AnalyticNumberTheory.DirichletSeries.first_term_le_positive_riesz_sum}

{docstring AnalyticNumberTheory.DirichletSeries.positive_translated_riesz_integral}

# 四次 Riesz 核在虚轴邻带中的分母估计
%%%
tag := "quartic-riesz-denominator-bounds"
file := "quartic-riesz-denominator-bounds"
%%%

写 $`D_4(w)=(w+1)(w+2)(w+3)(w+4)`。在 $`\Re w>-1` 上，$`D_4(w)` 无零点，且实数 $`p\ge0` 时 $`D_4(p)\ge24`。沿 $`w=-\beta+it`，$`1/2\le\beta<1`，有
$$`(1-\beta)(|t|+2)^3(1+t^2)\le108\,|wD_4(w)|.`
因此当积分线靠近 $`w=-1` 时，估计只损失一个 $`(1-\beta)^{-1}` 因子。

{docstring AnalyticNumberTheory.DirichletSeries.quarticRieszTail}

{docstring AnalyticNumberTheory.DirichletSeries.rieszDenom_four_eq}

{docstring AnalyticNumberTheory.DirichletSeries.quarticRieszTail_ge_factorial}

{docstring AnalyticNumberTheory.DirichletSeries.quarticRieszTail_ne_zero}

{docstring AnalyticNumberTheory.DirichletSeries.quartic_riesz_high_factor_bound}

{docstring AnalyticNumberTheory.DirichletSeries.quartic_riesz_left_factor_bound}

# 带线性增长的分子与积分移线
%%%
tag := "log-perron-contour-shift"
file := "contour-shift"
%%%

设 $`0<a\le b`，$`F` 在竖直带 $`a\le\Re s\le b` 上全纯。对实数 $`x>0`，记

$$`\mathcal P_\sigma(F;x)=\frac{1}{2\pi}\int_{\mathbb R}
 F(\sigma+it)\frac{x^{\sigma+it}}{(\sigma+it)^2}\,dt.`

若两侧的被积函数绝对可积，且带内 $`|F(s)|\le C(1+|s|)`，则 $`\mathcal P_a(F;x)=\mathcal P_b(F;x)`。证明先在高度 $`\pm T` 之间闭合矩形。水平边长固定，分母给出的 $`T^{-2}` 抵消分子的一次增长，两条水平边的积分便随 $`T\to\infty` 消失。

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.integral_verticalLine_eq_of_boundary_decay}

{docstring logPerronIntegral_shift}

若右边界上的 $`F` 是一条绝对收敛的 Dirichlet 级数，这个等式把它的有限对数加权和延续到左边界。{ref "critical-character-perron-inversion"}[非主特征的临界线反演]给出了一个例子。

{docstring logWeightedSum_eq_of_logPerronContinuation}

对有限多项式 $`P(s)=\sum_{n\in S}a_n n^{-s}`，每项满足 $`x^s n^{-s}=(x/n)^s`。于是只要相应的积分绝对可积，就有
$`\mathcal P_\sigma(PF;x)=\sum_{n\in S}a_n\mathcal P_\sigma(F;x/n)`。
令 $`F=1`，每项便获得权重 $`\max(\log(x/n),0)`，包括 $`x=n` 时的零值。

{docstring logPerronIntegral_finset_mul}

{docstring logPerronIntegral_finset}

# 中值 Perron 公式中的局部核误差
%%%
tag := "local-perron-error-and-midpoint-jump"
file := "local-perron-error-and-midpoint-jump"
%%%

比较有限高度积分与半权部分和，只须在 $`x/2\le n\le 2x` 保留逐项的核误差。带外由绝对收敛级数的范数控制。在 $`n=x` 处，误差单独由 $`|a_n|c/(\pi T)` 控制。这个分解允许在端点两侧使用不同的估计。

{docstring AnalyticNumberTheory.DirichletSeries.abs_log_div_ge_of_band}

{docstring AnalyticNumberTheory.DirichletSeries.norm_perronKernel_sub_limit_le}

{docstring AnalyticNumberTheory.DirichletSeries.perron_midpoint_error_le_local_kernel}

# 截断 Perron 核在跳跃点两侧的过渡
%%%
tag := "perron-kernel-near-its-jump"
file := "perron-kernel-near-its-jump"
%%%

截断核在跳跃点附近仍然有界。当 $`x/2\le y\le 2x` 且 $`0<d\le |x-y|` 时，核与阶跃函数之差的模至多为 $`3\cdot 2^c\min(1,x/(Td))`。例如 $`Td=x` 就是这两个估计交接的位置。

{docstring AnalyticNumberTheory.DirichletSeries.norm_perronKernel_sub_limit_le_min}

{docstring AnalyticNumberTheory.DirichletSeries.norm_perronKernel_div_sub_limit_le}

# 截点附近的整数间距
%%%
tag := "integer-spacing-near-a-perron-cutoff"
file := "integer-spacing-near-a-perron-cutoff"
%%%

与 $`x` 距离严格小于 1 的整数只能是 $`\lfloor x\rfloor` 及其后继。在 $`1\le n\le 2x` 内，其余整数的距离倒数之和至多为 $`12\log x`。这允许把相邻两项与可按调和级数求和的部分分开。

{docstring AnalyticNumberTheory.DirichletSeries.perron_harmonic_near_band_sum}

{docstring AnalyticNumberTheory.DirichletSeries.mem_floor_pair_of_abs_sub_lt_one}

{docstring AnalyticNumberTheory.DirichletSeries.card_filter_abs_sub_lt_one_le_two}

# 截断 Perron 积分的对数纵线
%%%
tag := "logarithmic-perron-abscissa"
file := "logarithmic-perron-abscissa"
%%%

取 $`c=1+1/\log x`。当 $`x\ge2` 时，$`1<c\le3`，并有 $`x^c=e x` 与 $`(c-1)^{-1}=\log x`。这两个恒等式分别控制被积函数的幂次与 Dirichlet 级数的绝对收敛估计。

{docstring AnalyticNumberTheory.DirichletSeries.perronCutoffAbscissa}

{docstring AnalyticNumberTheory.DirichletSeries.perronCutoffAbscissa_bounds}

{docstring AnalyticNumberTheory.DirichletSeries.rpow_perronCutoffAbscissa}

{docstring AnalyticNumberTheory.DirichletSeries.inv_perronCutoffAbscissa_sub_one}

# 有限高度误差与非零系数的间距
%%%
tag := "perron-error-by-coefficient-spacing"
file := "perron-error-by-coefficient-spacing"
%%%

设中央区间内的系数满足 $`|a_n|\le A`。若与 $`x` 不同、距离小于 1 的非零系数位置与截点至少相距 $`d`，这些位置的总贡献至多为 $`6 A\,2^c\min(1,x/(Td))`。在整数截点处，端点本身保留半权，并有独立的 $`A c/(\pi T)` 误差。

{docstring AnalyticNumberTheory.DirichletSeries.perron_midpoint_error_le_of_gap}

# 有限 Perron 矩形的边权
%%%
tag := "weights-on-finite-perron-rectangles"
file := "weights-on-finite-perron-rectangles"
%%%

沿{ref "logarithmic-perron-abscissa"}[对数截线]取右端点 $`c=1+1/\log x`，水平积分产生的权 $`x^c/\log x` 至多为 $`6x`。左边界的实部若不超过 $`-1` 和 $`-N`，长度为 $`2T` 的积分至多为 $`2TMx^{-N}`，其中 $`M` 控制分子函数。将三条辅助边相加再除以 $`2\pi i` 后，可直接使用三条边的模之和。

{docstring AnalyticNumberTheory.PrimeDistribution.perronCutoffAbscissa_weight_le}

{docstring AnalyticNumberTheory.PrimeDistribution.norm_left_perron_integral_le}

{docstring AnalyticNumberTheory.PrimeDistribution.norm_normalized_perron_edges_le}

# 对称截断恢复带半权的部分和
%%%
tag := "sharp-perron-partial-sums"
file := "sharp-perron-partial-sums"
%%%

设普通 Dirichlet 级数 $`F(s)=\sum_{n\ge1}a_n n^{-s}` 在 $`c>0` 这条线上绝对收敛。固定 $`x>0`，沿这条直线把 $`F(s)x^s/s` 积分到高度 $`\pm T`。当 $`T` 趋于无穷时，极限是 $`\sum_{1\le n<x}a_n`，若 $`x` 恰是正整数，再加上 $`a_x/2`。

{docstring midpointPartialSum}

{docstring tendsto_dirichletContourIntegral_midpointPartialSum}

对固定 $`x,c`，误差满足 $`|E(T)|\le C/T`。常数由三部分组成：远离 $`x` 的项用绝对收敛控制，靠近 $`x` 的有限项保留各自的 $`|\log(x/n)|`，当 $`n=x` 时直接使用核在 $`1` 处的估计。把 $`F` 取为 $`\log\zeta`，就得到{ref "riemann-counting-mellin"}[Riemann 半权素数幂计数的反演]。

{docstring norm_dirichletContourIntegral_sub_midpointPartialSum_le}

# 复平移与 Dirichlet 权
%%%
tag := "perron-complex-shift"
file := "perron-complex-shift"
%%%

记 $`A(s)=\sum_{n\ge1}a(n)n^{-s}`，固定 $`s_0=\sigma_0+it_0`。把新系数取作 $`a_0(n)=a(n)n^{-s_0}`，便有
$$`a_0(n)n^{-s}=a(n)n^{-(s_0+s)},\qquad D_{a_0}(s)=A(s_0+s).`
由于每一项都相等，两边的绝对收敛性也精确对应。积分线取 $`\Re s=b>0` 时，只需原级数在 $`s_0+b` 绝对收敛。

{docstring AnalyticNumberTheory.DirichletSeries.term_eq_powMul_neg}

{docstring AnalyticNumberTheory.DirichletSeries.term_shift}

{docstring AnalyticNumberTheory.DirichletSeries.LSeriesSummable_shift_iff}

{docstring AnalyticNumberTheory.DirichletSeries.LSeries_shift}

# 平移 Perron 积分的逐项展开
%%%
tag := "shifted-perron-integral"
file := "shifted-perron-integral"
%%%

设 $`x,b,T>0`，且 $`A` 在 $`s_0+b` 处绝对收敛。记
$$`I_T=\frac1{2\pi i}\int_{b-iT}^{b+iT} A(s_0+s)\frac{x^s}{s}\,ds.`
令 $`K_T(y)` 为只对 $`y^s/s` 作同样积分所得的核。由于积分线上的绝对值级数与虚部无关，可以逐项积分，
$$`I_T=\sum_{n\ge1}a(n)n^{-s_0}K_T(x/n).`

{docstring AnalyticNumberTheory.DirichletSeries.shiftedPerronIntegral}

{docstring AnalyticNumberTheory.DirichletSeries.shiftedPerronIntegral_eq}

{docstring AnalyticNumberTheory.DirichletSeries.shiftedPerronIntegral_eq_tsum}

# 跳跃点的反正切公式与半权
%%%
tag := "perron-arctangent-at-the-jump"
file := "perron-arctangent-at-the-jump"
%%%

当 $`n=x` 时，核中的指数项恒为 $`1`。将 $`1/(b+it)` 的实部和虚部分开，虚部的积分由奇性消去，实部的积分给出
$$`K_T(1)=\frac1\pi\arctan\frac Tb=\frac12-\frac1\pi\arctan\frac bT.`
因此 $`|K_T(1)-1/2|\le b/(\pi T)`。这解释了对称积分中整数截点的系数为什么只取一半。

{docstring AnalyticNumberTheory.DirichletSeries.perronKernel_one}

{docstring AnalyticNumberTheory.DirichletSeries.norm_perronKernel_one_sub_half_le}

{docstring AnalyticNumberTheory.DirichletSeries.midpointPartialSum_nat}

# 平移 Perron 反演与固定截点的余项
%%%
tag := "shifted-perron-inversion"
file := "shifted-perron-inversion"
%%%

固定正数 $`x,b`，假设 $`A` 在 $`s_0+b` 绝对收敛。当 $`T\to\infty` 时，
$$`I_T\longrightarrow S^\ast(x,s_0)=\sum_{1\le n<x}\frac{a(n)}{n^{s_0}}+\frac12\sum_{n=x}\frac{a(n)}{n^{s_0}}.`
若 $`x` 不是整数，第二个和为空。固定这些参数后存在常数 $`C`，使所有 $`T>0` 都满足 $`|I_T-S^\ast|\le C/T`。要让 $`x` 也随高度变化，就需要进一步控制 $`C`。

{docstring AnalyticNumberTheory.DirichletSeries.norm_shiftedPerronIntegral_sub_midpoint_le}

{docstring AnalyticNumberTheory.DirichletSeries.tendsto_shiftedPerronIntegral}

{docstring AnalyticNumberTheory.DirichletSeries.tendsto_shiftedPerronIntegral_nonintegral}

{docstring AnalyticNumberTheory.DirichletSeries.tendsto_shiftedPerronIntegral_nat}

# 离截点最近的整数与其余整数的间距
%%%
tag := "perron-nearest-integer"
file := "perron-nearest-integer"
%%%

当 $`x\ge1` 时，取 $`N=\lceil x-1/2\rceil`。于是 $`N-1/2<x\le N+1/2`，恰好在两个整数正中间时取较小者。任何 $`n\ne N` 都有 $`|x-n|\ge1/2`。对 $`x\ge2`，
$$`\sum_{\substack{1\le n\le2x\\n\ne N}}\frac1{|x-n|}\le20\log x.`
距离小于 $`1` 的整数至多有两个，其余整数按距离分组后用调和和估计。

{docstring AnalyticNumberTheory.DirichletSeries.perronNearest}

{docstring AnalyticNumberTheory.DirichletSeries.perronNearest_bounds}

{docstring AnalyticNumberTheory.DirichletSeries.perronNearest_nat}

{docstring AnalyticNumberTheory.DirichletSeries.perronNearest_half}

{docstring AnalyticNumberTheory.DirichletSeries.perronNearest_mem}

{docstring AnalyticNumberTheory.DirichletSeries.half_le_abs_sub_of_ne_perronNearest}

{docstring AnalyticNumberTheory.DirichletSeries.sum_inv_abs_sub_erase_perronNearest}

# 截断高度与距离权的两种估计
%%%
tag := "perron-capped-distance-weights"
file := "perron-capped-distance-weights"
%%%

对 $`n\ne x`，令 $`w(n)=\min(1,x/(T|x-n|))`。在 $`n=x` 处约定 $`w(n)=0`，跳跃点的误差另由反正切公式处理。去掉最近整数 $`N` 后，一方面每项至多为 $`1`，另一方面可用 $`x/T` 乘距离倒数和。因此当 $`x\ge2` 时，
$$`\sum_{\substack{1\le n\le2x\\n\ne N}}w(n)\le20x\min\!\left(1,\frac{\log x}{T}\right).`
若 $`1\le x<2`，其余每项直接有 $`w(n)\le4/T`。

{docstring AnalyticNumberTheory.DirichletSeries.perronDistanceWeight}

{docstring AnalyticNumberTheory.DirichletSeries.perronDistanceWeight_nonneg}

{docstring AnalyticNumberTheory.DirichletSeries.perronDistanceWeight_self}

{docstring AnalyticNumberTheory.DirichletSeries.perronDistanceWeight_le_of_lt_two}

{docstring AnalyticNumberTheory.DirichletSeries.sum_perronDistanceWeight_erase_le}

# 平移后的近区核与实部
%%%
tag := "shifted-perron-kernel-weights"
file := "shifted-perron-kernel-weights"
%%%

在 $`x/2\le n\le2x` 且 $`n\ne x` 时，核的截断误差至多为 $`3(x/n)^b w(n)`。乘上第 $`n` 项的模，用恒等式
$$`n^{-\sigma_0}(x/n)^b=x^{-\sigma_0}(x/n)^{\sigma_0+b}.`
由于 $`1/2\le x/n\le2`，最后的比值幂至多为 $`2^{|\sigma_0+b|}`，即使平移使 $`\sigma_0+b` 为负数也成立。

{docstring AnalyticNumberTheory.DirichletSeries.norm_perronKernel_sub_limit_le_weight}

{docstring AnalyticNumberTheory.DirichletSeries.norm_term_mul_perron_rpow}

{docstring AnalyticNumberTheory.DirichletSeries.perron_ratio_rpow_le}

{docstring AnalyticNumberTheory.DirichletSeries.norm_term_perron_band_le}

{docstring AnalyticNumberTheory.DirichletSeries.perron_central_error_le}

# 近区余项与整数跳跃项
%%%
tag := "shifted-perron-band-errors"
file := "shifted-perron-band-errors"
%%%

记 $`B=\sum_n |a(n)|n^{-\sigma_0-b}`。在 $`1\le x<2` 时，将 $`w(n)\le4/T` 用于最近整数之外的项，得到近区这部分误差至多为 $`12x^b B/T`。这也避免了在 $`x=1` 处使用趋于零的 $`\log x` 控制非零项。
当 $`x\ge2` 时，可对其余近区系数取统一上界，再代入距离权之和的估计。若 $`x` 是整数，跳跃项的误差可另以 $`b x^b B/T` 控制。

{docstring AnalyticNumberTheory.DirichletSeries.perronBandError}

{docstring AnalyticNumberTheory.DirichletSeries.perronBandError_le}

{docstring AnalyticNumberTheory.DirichletSeries.sum_perronBandError_small}

{docstring AnalyticNumberTheory.DirichletSeries.sum_perronBandError_large}

{docstring AnalyticNumberTheory.DirichletSeries.perron_jump_le_mass}

# 带最近系数的显式 Perron 余项
%%%
tag := "shifted-perron-nearest-bound"
file := "shifted-perron-nearest-bound"
%%%

设 $`x\ge1`，$`b,T>0`，令 $`N=\lceil x-1/2\rceil`。取 $`B\ge\sum_{n\ge1}|a(n)|n^{-\sigma_0-b}` 和 $`A\ge0`，只要求 $`1\le n\le2x,\ n\ne N` 时 $`|a(n)|\le A`。则
$$`\begin{aligned}|I_T-S^\ast|&\le (13+b)\frac{x^bB}T\\
&\quad+3\cdot2^{|\sigma_0+b|}x^{-\sigma_0}
\left(20Ax\min\!\left(1,\frac{\log x}T\right)+|a(N)|w(N)\right).\end{aligned}`
最近系数为零时最后一项消失。若有单调不减的系数上界 $`H`，可分别用 $`H(2x)` 和 $`H(N)` 控制 $`A` 与 $`|a(N)|`。

{docstring AnalyticNumberTheory.DirichletSeries.shiftedPerronErrorBound}

{docstring AnalyticNumberTheory.DirichletSeries.shiftedPerron_nearest_le}

{docstring AnalyticNumberTheory.DirichletSeries.shiftedPerronErrorBound_mono}

{docstring AnalyticNumberTheory.DirichletSeries.shiftedPerron_majorant_le}

# 平移截断公式的三种截点
%%%
tag := "shifted-perron-endpoints"
file := "shifted-perron-endpoints"
%%%

在非整数截点，主项是普通部分和，需要保留最近系数的距离权。在整数截点，主项的最后一项减半，距离项消失。在半整数 $`x=N+1/2` 处，主项恰为前 $`N` 项之和，最近项的权为 $`\min(1,2x/T)`。
若 $`N\ge1` 且 $`|a(n)|\le A` 对 $`1\le n\le2N+1` 成立，利用 $`\log x\ge1/3`，就可将最近项并入近区余项，把 $`20Ax\min(1,\log x/T)` 改成 $`26Ax\min(1,\log x/T)`。

{docstring AnalyticNumberTheory.DirichletSeries.shiftedPerron_nonintegral_le}

{docstring AnalyticNumberTheory.DirichletSeries.shiftedPerron_nat_le}

{docstring AnalyticNumberTheory.DirichletSeries.perronDistanceWeight_half_le}

{docstring AnalyticNumberTheory.DirichletSeries.shiftedPerron_half_le}

# Perron 移线中的被积函数
%%%
tag := "perron-meromorphic-integrand"
file := "perron-meromorphic-integrand"
%%%

令 $`F(s)` 是 $`A(s_0+s)` 关于积分变量 $`s` 的延拓。对 $`x>0`，移线时要考察整个被积函数
$$`G_x(s)=F(s)\frac{x^s}{s}.`
因 $`x^s=\exp(s\log x)` 是无零点整函数，$`G_x` 保持亚纯性。在原点以外，正则点仍正则，极点阶数不变。原点处的 $`1/s` 需要单独考虑。

{docstring AnalyticNumberTheory.DirichletSeries.perronIntegrand}

{docstring AnalyticNumberTheory.DirichletSeries.meromorphicAt_perronIntegrand}

{docstring AnalyticNumberTheory.DirichletSeries.analyticAt_perronIntegrand}

# 移线跨过原点时的留数
%%%
tag := "perron-residue-zero"
file := "perron-residue-zero"
%%%

若 $`F` 在原点解析，将 Perron 积分从正实部移到负实部时，原点贡献 $`F(0)`。对平移级数，这个值是延拓后的 $`A(s_0)`。
若 $`F(s)=g(s)/s^k`，$`g` 在零点附近解析，原点留数是 $`g(s)x^s` 的 $`k` 次 Taylor 系数。特别地，若 $`k=1`，则
$$`\operatorname{Res}_{0}G_x=g'(0)+g(0)\log x.`

{docstring AnalyticNumberTheory.DirichletSeries.residueAt_perron_zero}

{docstring AnalyticNumberTheory.DirichletSeries.residueAt_perron_zero_pole}

{docstring AnalyticNumberTheory.DirichletSeries.residueAt_perron_zero_simple}

# 非零极点对 Perron 主项的贡献
%%%
tag := "perron-residue-poles"
file := "perron-residue-poles"
%%%

在 $`p\ne0` 处，$`F` 的简单极点若有留数 $`r`，则被积函数的留数是 $`rx^p/p`。若 $`F(s)=g(s)/(s-p)^{k+1}`，只需计算 $`g(s)x^s/s` 在 $`p` 的 $`k` 次 Taylor 系数。
二阶极点给出
$$`\operatorname{Res}_{p}G_x
=\frac{x^p}{p}\left(g'(p)+g(p)\left(\log x-\frac1p\right)\right).`
这里 $`-1/p` 来自对 Perron 分母求导。例如取 $`p=1`、$`g(1)=1` 时主项为 $`x\log x+(g'(1)-1)x`。

{docstring AnalyticNumberTheory.DirichletSeries.residueAt_perron_simple}

{docstring AnalyticNumberTheory.DirichletSeries.residueAt_perron_pole}

{docstring AnalyticNumberTheory.DirichletSeries.residueAt_perron_double}

# 有限矩形的三个有向边积分
%%%
tag := "perron-oriented-sides"
file := "perron-oriented-sides"
%%%

取 $`\ell<b` 和 $`T>0`。把右侧向上的积分移至左侧后，其余三边按下边向左、左边向上、上边向右的方向相接。若两条水平边都按从左到右参数化，则
$$`R_2=\frac{1}{2\pi i}\left(
i\int_{-T}^T G_x(\ell+it)\,dt+
\int_\ell^b G_x(u+iT)\,du-\int_\ell^b G_x(u-iT)\,du\right).`
因此右边积分等于正向闭路积分除以 $`2\pi i`，再加上 $`R_2`。这一步只需延拓与原级数在有限右边界上相等。

{docstring AnalyticNumberTheory.DirichletSeries.perronSideIntegral}

{docstring AnalyticNumberTheory.DirichletSeries.shiftedPerronIntegral_eq_of_rectangle}

# 亚纯延拓与 Perron 留数和
%%%
tag := "perron-meromorphic-shift"
file := "perron-meromorphic-shift"
%%%

设 $`F(s)=A(s_0+s)` 在右边界上成立，$`F` 延拓为闭矩形 $`[\ell,b]\times[-T,T]` 上的亚纯函数，且四条边均正则。若 $`\ell\ne0<b`，右线 Perron 积分满足
$$`I_T=\sum_{p\in R^\circ}\operatorname{Res}_{p}G_x+R_2.`
求和只需取内部有限个奇点。可以用显式列表给出例外点，此时若跨过原点应将原点列入。也可以由{ref "compact-meromorphic-singularities"}[紧集上奇点的有限性]自动取得求和集合。

{docstring AnalyticNumberTheory.DirichletSeries.shiftedPerronIntegral_eq_residues}

{docstring AnalyticNumberTheory.DirichletSeries.perronResidueSum}

{docstring AnalyticNumberTheory.DirichletSeries.shiftedPerronIntegral_meromorphic}

# 左边界位于原点任一侧时的三边估计
%%%
tag := "perron-side-kernel-estimate"
file := "perron-side-kernel-estimate"
%%%

左边界上若 $`|G(\ell+it)|\le V_0/\sqrt{\ell^2+t^2}`，两条水平边上若 $`|G(u\pm iT)|\le H_0/T`，则相应的三边积分满足
$$`|R_2|\le\frac{\sqrt 2}{\pi}V_0\log\!\left(1+\frac T{|\ell|}\right)
+\frac{b-\ell}{\pi T}H_0.`
这里 $`\ell\ne0`。将矩形水平平移 $`|\ell|-\ell`，同时反向平移被积函数的自变量，三个积分都不变。这样可以统一使用正实部左边界的估计，也无需假设内部正则。

{docstring AnalyticNumberTheory.DirichletSeries.perronSideIntegral_translate}

{docstring AnalyticNumberTheory.DirichletSeries.norm_perronSideIntegral_le}

# 从延拓函数的边界上界估计移线误差
%%%
tag := "perron-continuation-edge-cost"
file := "perron-continuation-edge-cost"
%%%

当 $`x\ge1` 时，若左边上 $`|F|\le V`，上下两边上 $`|F|\le H`，则
$$`|R_2|\le
\frac{\sqrt2}{\pi}Vx^\ell\log\!\left(1+\frac T{|\ell|}\right)
+\frac{b-\ell}{\pi T}Hx^b.`
在左边上保留 $`x^\ell`，在水平边上用 $`x^u\le x^b` 以及 $`|u\pm iT|\ge T`。两类边的增长估计可以分别选取。

{docstring AnalyticNumberTheory.DirichletSeries.perronSideBound}

{docstring AnalyticNumberTheory.DirichletSeries.norm_perronSideIntegral_of_bounds}

# 和函数的留数主项与两个余项
%%%
tag := "perron-residue-decomposition"
file := "perron-residue-decomposition"
%%%

设 $`A` 在 $`s_0+b` 绝对收敛。令 $`S^\ast(x)` 是 $`a(n)n^{-s_0}` 在 $`n\le x` 上的部分和，末项恰逢截点时取半权。记 $`R_1=S^\ast(x)-I_T`。若 $`F` 满足矩形移线的条件，则
$$`S^\ast(x)=\sum_{p}\operatorname{Res}_{p}G_x+R_1+R_2.`
第一项余量 $`R_1` 来自右线截断，可直接使用{ref "shifted-perron-nearest-bound"}[带最近系数的显式余项]。第二项余量 $`R_2` 来自移线，只依赖延拓函数的边界值。

{docstring AnalyticNumberTheory.DirichletSeries.PerronContinuationOn}

{docstring AnalyticNumberTheory.DirichletSeries.perronTruncationError}

{docstring AnalyticNumberTheory.DirichletSeries.norm_perronTruncationError_le}

{docstring AnalyticNumberTheory.DirichletSeries.PerronContinuationOn.midpoint_eq}

# 用留数和逼近任意截点与半整数截点的和函数
%%%
tag := "perron-residue-error"
file := "perron-residue-error"
%%%

一般地，若某个和 $`S` 与右线积分相差至多 $`E`，则 $`S` 与留数和之差至多为 $`E` 加上{ref "perron-continuation-edge-cost"}[三边积分上界]。任意截点可取带半权的部分和。
若 $`x=N+1/2`、$`N\ge1`，则恰好得到前 $`N` 项。设 $`|a(n)|\le A` 对 $`1\le n\le2N+1` 成立，且 $`B\ge\sum_n |a(n)|n^{-\sigma_0-b}`，可取
$$`E=(13+b)\frac{x^bB}{T}
+78\cdot 2^{|\sigma_0+b|}A x^{1-\sigma_0}
\min\left(1,\frac{\log x}{T}\right).`
取 $`s_0=0` 即为通常的算术函数求和。

{docstring AnalyticNumberTheory.DirichletSeries.PerronContinuationOn.norm_sub_residues_le}

{docstring AnalyticNumberTheory.DirichletSeries.PerronContinuationOn.midpoint_sub_residues_le}

{docstring AnalyticNumberTheory.DirichletSeries.PerronContinuationOn.partialSum_sub_residues_le}

# 半整数截断与矩形移线
%%%
tag := "perron-half-integer-rectangles"
file := "half-integer-rectangles"
%%%

当 $`x=N+1/2` 时，最近的整数与 $`x` 相距半个单位。设 $`|a_n|\le A` 对 $`n\le 2x` 成立。在 $`1<c\le2` 的积分线上，逐项累加距离的倒数，靠近 $`x` 的项对截断误差的总贡献为 $`O(Ax\log(2x)/T)`。远处各项由 $`\sum |a_n|n^{-c}` 控制。

{docstring perron_halfInteger_error_le}

若级数在整个矩形上有全纯延拓，先把积分左移到 $`\sigma_0>0`。设左边的函数界为 $`B_v`，上下边的函数界为 $`B_h`。左边的积分贡献至多为 $`(\sqrt{2}/\pi)B_v x^{\sigma_0}\log(1+T/\sigma_0)`，两条水平边合起来至多为 $`(c-\sigma_0)B_h x^c/(\pi T)`。

{docstring norm_dirichletContourIntegral_le_of_rectangle}
