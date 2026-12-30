import AnalyticNumberTheory.AnalyticTools.MellinJordanInversion
import AnalyticNumberTheory.ExponentialSums.FiniteIntervalPoisson
import AnalyticNumberTheory.AnalyticTools.ShiftedGaussianReciprocity
import AnalyticNumberTheory.AnalyticTools.SplitMellinFunctionalEquation
import AnalyticNumberTheory.AnalyticTools.HankelMellin
import AnalyticNumberTheory.AnalyticTools.HankelDeformation
import AnalyticNumberTheory.AnalyticTools.ShiftedLipschitz
import AnalyticNumberTheory.AnalyticTools.BoundedMellinTail
import AnalyticNumberTheory.AnalyticTools.GammaLaplaceDerivatives
import AnalyticNumberTheory.AnalyticTools.OscillatoryGamma
import AnalyticNumberTheory.AnalyticTools.LipschitzRegularPart
import AnalyticNumberTheory.AnalyticTools.LipschitzWeightContinuation
import AnalyticNumberTheory.AnalyticTools.LipschitzTaylor
import AnalyticNumberTheory.AnalyticTools.MellinHankelIntegral
import AnalyticNumberTheory.AnalyticTools.GeometricKernelIntegral
import AnalyticNumberTheory.AnalyticTools.LogarithmicCutoffIntegral
import AnalyticNumberTheory.AnalyticTools.FourierPlancherel
import AnalyticNumberTheory.AnalyticTools.AbsoluteFourierInversion
import AnalyticNumberTheory.AnalyticTools.ComplexFourierInversion
import AnalyticNumberTheory.AnalyticTools.AbsoluteVerticalInversion
import AnalyticNumberTheory.AnalyticTools.MellinTruncation
import AnalyticNumberTheory.AnalyticTools.Gamma.MellinInversion
import AnalyticNumberTheory.AnalyticTools.ComplexLaplaceInversion
import AnalyticNumberTheory.AnalyticTools.VerticalJumpObstruction
import AnalyticNumberTheory.AnalyticTools.Summation.FourierCell
import AnalyticNumberTheory.AnalyticTools.Summation.FourierSamples
import AnalyticNumberTheory.AnalyticTools.Summation.VariationExtension
import AnalyticNumberTheory.AnalyticTools.Summation.CenteredFourierSeries
import AnalyticNumberTheory.AnalyticTools.Summation.PoissonCells
import AnalyticNumberTheory.AnalyticTools.Summation.PoissonMidpoints
import AnalyticNumberTheory.AnalyticTools.Summation.PoissonInterval
import AnalyticNumberTheory.AnalyticTools.Summation.VariationCells
import AnalyticNumberTheory.AnalyticTools.Summation.BoundedPeriodization
import AnalyticNumberTheory.AnalyticTools.Summation.PeriodizedIntegral
import AnalyticNumberTheory.AnalyticTools.Summation.PeriodizedLimits
import AnalyticNumberTheory.AnalyticTools.Summation.PoissonLine
import AnalyticNumberTheory.AnalyticTools.Summation.MonotoneTails
import AnalyticNumberTheory.AnalyticTools.Summation.ImproperTails
import AnalyticNumberTheory.AnalyticTools.Summation.PoissonMonotoneTails
import AnalyticNumberTheory.AnalyticTools.Summation.IntegralTaylor
import AnalyticNumberTheory.AnalyticTools.Summation.ImproperDerivativeDecay
import AnalyticNumberTheory.AnalyticTools.Summation.FourierSecondDerivative
import AnalyticNumberTheory.AnalyticTools.Summation.ImproperFourier
import AnalyticNumberTheory.AnalyticTools.Summation.ImproperEulerSummation
import AnalyticNumberTheory.AnalyticTools.Summation.DerivativeLatticeSum
import AnalyticNumberTheory.AnalyticTools.Summation.BernoulliFourierWeights
import AnalyticNumberTheory.AnalyticTools.Summation.FourierCorrectionSum
import AnalyticNumberTheory.AnalyticTools.Summation.PoissonSecondDerivative
import AnalyticNumberTheory.AnalyticTools.Summation.OrderedPeriodization
import AnalyticNumberTheory.AnalyticTools.Summation.UniformIntegralTranslation
import AnalyticNumberTheory.AnalyticTools.Summation.UniformPeriodization
import AnalyticNumberTheory.AnalyticTools.Summation.TranslatedPoisson
import AnalyticNumberTheory.AnalyticTools.Summation.AffinePoisson
import AnalyticNumberTheory.AnalyticTools.Summation.ScaledImproperPoisson
import VersoManual

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open AnalyticNumberTheory.AnalyticTools

#doc (Manual) "Fourier、Mellin 与 Laplace 变换" =>
%%%
tag := "fourier-mellin"
file := "fourier-mellin"
%%%

{index}[Fourier 变换]在核 $`e^{-2\pi i x\xi}` 的归一化下，函数 $`g(x)=e^{-\pi x^2}` 的 Fourier 变换仍是 $`g`。常数 $`\pi` 的位置很重要，它使得频率变量与原变量采用同一尺度。

{docstring fourier_gaussian_selfReciprocal}

{index}[Mellin 变换]Mellin 变换的核为 $`t^{s-1}`，它适合处理伸缩。对 $`t>0` 展开 $`1/(e^t-1)=\sum_{n\ge1}e^{-nt}`，在积分中作代换 $`u=nt`，每一项贡献 $`n^{-s}\Gamma(s)`。当 $`\operatorname{Re}(s)>1` 时，可以交换求和与积分，于是得到 $`\Gamma(s)\zeta(s)`。

{docstring mellin_inv_exp_sub_one_eq_gamma_mul_zeta}

# 可积函数的 Fourier 变换
%%%
tag := "fourier-integrals-of-integrable-functions"
file := "fourier-integrals-of-integrable-functions"
%%%

采用 $`\widehat f(\xi)=\int_{\mathbb R}f(x)e^{-2\pi i x\xi}\,dx`。对于 $`f\in L^1(\mathbb R)`，取绝对值得到 $`|\widehat f(\xi)|\le\|f\|_1`。当频率变化时，由控制收敛得连续性。{index}[Riemann–Lebesgue 引理]还说明 $`|\xi|\to\infty` 时 $`\widehat f(\xi)\to0`。

若 $`g` 也绝对可积，二重积分的绝对值积分等于 $`\|f\|_1\|g\|_1`。交换积分次序便有 $`\int\widehat f\,g=\int f\,\widehat g`。这里两边都是普通乘积。

{docstring AnalyticNumberTheory.AnalyticTools.fourier_integral_properties}

{docstring AnalyticNumberTheory.AnalyticTools.integral_fourier_mul_eq}

# Parseval 恒等式与 Plancherel 公式
%%%
tag := "parseval-and-plancherel-for-fourier-integrals"
file := "parseval-and-plancherel-for-fourier-integrals"
%%%

{index}[Plancherel 公式]对 $`f\in L^1\cap L^2`，积分给出了每一点的变换值，Hilbert 空间中的等距变换则给出一个几乎处处相等的函数类。把两种变换分别与光滑紧支撑函数配对，利用交换积分次序，便可证明积分给出的函数属于这个等价类。

若 $`f,g\in L^1\cap L^2`，保内积性给出 $`\int f\overline g=\int\widehat f\,\overline{\widehat g}`。与普通乘积的换序公式相比，这里第二个因子要取共轭。取 $`g=f` 便有 $`\int |f|^2=\int|\widehat f|^2`，两边无须再乘 $`2\pi`。

{docstring AnalyticNumberTheory.AnalyticTools.fourier_toLp_ae_eq}

{docstring AnalyticNumberTheory.AnalyticTools.memLp_fourier_two}

{docstring AnalyticNumberTheory.AnalyticTools.fourier_parseval}

{docstring AnalyticNumberTheory.AnalyticTools.fourier_plancherel}

# 绝对反演与跳跃的限制
%%%
tag := "absolute-fourier-inversion-and-jumps"
file := "absolute-fourier-inversion-and-jumps"
%%%

若 $`f` 与 $`\widehat f` 都绝对可积，逆变换给出一个连续函数，且几乎处处等于 $`f`。因此 $`f` 可以在单个点上取别的值。若某点的左极限存在，它必须等于这个连续函数在该点的值，因为任意小的左侧开区间内总能找到二者相等的点。右侧同理。

于是，只要某处有两个不同的有限单侧极限，$`\widehat f` 就不绝对可积。这个判别法只用到了单侧极限，适用范围比局部有界变差更广。

{docstring AnalyticNumberTheory.AnalyticTools.continuous_inverse_fourier}

{docstring AnalyticNumberTheory.AnalyticTools.fourier_inverse_ae_eq}

{docstring AnalyticNumberTheory.AnalyticTools.fourier_inverse_eq_of_tendsto}

{docstring AnalyticNumberTheory.AnalyticTools.not_integrable_fourier_of_jump}

# 整数格上平移高斯核的互反公式
%%%
tag := "poisson-reciprocity-for-shifted-gaussians"
file := "poisson-reciprocity-for-shifted-gaussians"
%%%

将高斯核平移 $`a\in\mathbb R` 后作 Poisson 求和，会在频率 $`n` 处引入相位 $`e^{2\pi i n a}`。若 $`\theta(t,a)=\sum_{n\in\mathbb Z}e^{-\pi(n+a)^2t}`，则 $`\theta(1/t,a)=\sqrt t\sum_{n\in\mathbb Z}e^{-\pi n^2t+2\pi i n a}`。取 $`a=0`，得到 $`\theta(1/t)=\sqrt t\,\theta(t)`。

{docstring AnalyticNumberTheory.AnalyticTools.shifted_gaussian_poisson}

{docstring AnalyticNumberTheory.AnalyticTools.gaussian_theta_reciprocity}

# 在一处分割带函数方程的 Mellin 积分
%%%
tag := "mellin-splitting-at-one"
file := "mellin-splitting-at-one"
%%%

记 $`U(f,s)=\int_1^\infty t^{s-1}f(t)\,dt`。设两个核满足 $`f(1/t)=\varepsilon t^k g(t)`，在无穷远减去常数项 $`f_0,g_0` 后均比任意负幂衰减得快，并满足局部可积条件。下半段作代换 $`t\mapsto1/t`，正则化 Mellin 变换的整函数部分便等于 $`U(f-f_0,s)+\varepsilon U(g-g_0,k-s)`。两个积分对每个复参数都绝对收敛，公式也适用于取值在复赋范空间的核。

{docstring AnalyticNumberTheory.AnalyticTools.upperMellin}

{docstring AnalyticNumberTheory.AnalyticTools.mellin_indicator_above_one}

{docstring AnalyticNumberTheory.AnalyticTools.integrable_upper_mellin_kernel}

{docstring AnalyticNumberTheory.AnalyticTools.lower_mellin_of_functional_equation}

{docstring AnalyticNumberTheory.AnalyticTools.regularized_mellin_eq_upper_pair}

# 带高度截点的对数权积分
%%%
tag := "integrating-a-logarithmic-frequency-cutoff"
file := "integrating-a-logarithmic-frequency-cutoff"
%%%

令 $`u=|t|+2`。对 $`X\ge2`，权函数 $`\log u\min(1/u,X/u^2)` 在实轴上可积，其积分等于 $`(\log X)^2-(\log2)^2+2(\log X+1)`。在 $`u=X` 处分开积分，较低部分给出对数的平方，高处的尾积分只再贡献一次对数。

{docstring AnalyticNumberTheory.AnalyticTools.logarithmicCutoffWeight}

{docstring AnalyticNumberTheory.AnalyticTools.integral_logarithmicCutoffWeight}

# 有界系数的平移 Mellin 尾积分
%%%
tag := "mellin-tail-with-a-bounded-translated-coefficient"
file := "mellin-tail-with-a-bounded-translated-coefficient"
%%%

若 $`f` 有界可测且 $`x+a>0`，则 $`\int_x^\infty f(u)(u+a)^{w-1}\,du` 在 $`\Re w<0` 绝对收敛，并且关于 $`w` 全纯。换元 $`t=u+a` 后，将 $`f(t-a)` 在 $`t\le x+a` 处截为零，就能用通常的 Mellin 变换处理这个尾积分。

{docstring AnalyticNumberTheory.AnalyticTools.shiftedMellinTail}

{docstring AnalyticNumberTheory.AnalyticTools.shiftedMellinTail_of_bounded}

# 正则核的归一化 Hankel 积分
%%%
tag := "normalized-mellin-hankel"
file := "normalized-mellin-hankel"
%%%

设 $`K` 在正实轴尾部按指数衰减。将绕原点的圆弧与割线两岸的积分合并，固定半径所得的归一化积分是权 $`s` 的整函数。若 $`K` 在穿孔圆盘上全纯有界，且 Mellin 积分收敛，则在 $`\Re s>0` 内可将圆弧收缩到零。两岸幂函数的相位差给出归一化因子 $`\sin(\pi s)/\pi`。

{docstring AnalyticNumberTheory.AnalyticTools.mellinHankelIntegral}

{docstring AnalyticNumberTheory.AnalyticTools.hankelMonodromy_eq_sine}

{docstring AnalyticNumberTheory.AnalyticTools.differentiable_mellinHankelIntegral}

{docstring AnalyticNumberTheory.AnalyticTools.mellinHankelIntegral_eq_sine_mul_mellin}

# 含几何级数核的积分求导
%%%
tag := "differentiating-geometric-kernels"
file := "differentiating-geometric-kernels"
%%%

设 $`U` 一致有界，且 $`|1-zU(t)|` 在积分域上有正下界。这个下界在 $`z` 的一个邻域中仍可取为原来的一半。若 $`W(t)U(t)` 绝对可积，就可在积分号下对 $`W(t)zU(t)/(1-zU(t))` 求导，导数的核为 $`W(t)U(t)/(1-zU(t))^2`。

{docstring AnalyticNumberTheory.AnalyticTools.geometric_denominator_nearby}

{docstring AnalyticNumberTheory.AnalyticTools.hasDerivAt_geometricQuotient}

{docstring AnalyticNumberTheory.AnalyticTools.hasDerivAt_integral_geometricQuotient}

# Hankel 圆弧收缩与核的奇性阶数
%%%
tag := "shrinking-a-hankel-circle-at-real-order"
file := "shrinking-a-hankel-circle-at-real-order"
%%%

设 $`K` 在原点的去心圆盘内全纯，并有 $`|z|^r|K(z)|\le C`，其中 $`r` 是实数。用从 $`0` 到 $`2\pi` 连续变化的辐角定义圆上的复幂。当 $`\Re s>r` 时，半径 $`\rho` 的圆弧积分为 $`O_{s,C}(\rho^{\Re s-r})`，于是可让内圆收缩到零。圆弧的值等于正实轴两侧的跳跃因子 $`e^{2\pi i s}-1` 乘上圆内的 Mellin 积分。

{docstring AnalyticNumberTheory.AnalyticTools.tendsto_hankelMellinArc_atBot_of_order}

{docstring AnalyticNumberTheory.AnalyticTools.hankelMellinArc_eq_of_order}

# 跨过有限多个极点的 Hankel 围道
%%%
tag := "deforming-a-hankel-contour-across-poles"
file := "deforming-a-hankel-contour-across-poles"
%%%

令 $`z=e^w`，把带连续辐角的 Mellin 核写成 $`F_s(w)=e^{sw}K(e^w)`。在 $`x\le\Re w\le X,\ 0\le\Im w\le2\pi` 的矩形上积分。两条水平边合成正实轴上的跳跃，两条竖边给出外圆与内圆之差。加上两条射线的尾积分，完整围道之差就等于矩形内部留数之和的 $`2\pi i` 倍。圆上的点态界还可以单独用来估计任一条竖边。

{docstring AnalyticNumberTheory.AnalyticTools.hankelLogKernel}

{docstring AnalyticNumberTheory.AnalyticTools.hankelLogKernel_upper}

{docstring AnalyticNumberTheory.AnalyticTools.hankelLogKernel_substitute}

{docstring AnalyticNumberTheory.AnalyticTools.norm_hankelMellinArc_le_of_order}

{docstring AnalyticNumberTheory.AnalyticTools.hankelLogKernel_rectangle}

{docstring AnalyticNumberTheory.AnalyticTools.hankelMellin_deform_simplePoles}

# 单位频率区间上的积分与采样
%%%
tag := "fourier-integral-on-a-unit-cell"
file := "fourier-integral-on-a-unit-cell"
%%%

令 $`W(x)=\sin(\pi x)/(\pi x)`，并补上 $`W(0)=1`。它是区间 $`[-1/2,1/2]` 的示性函数的 Fourier 变换。把频率积分平移到这个区间并交换积分次序，可得

$$`\int_{r-1/2}^{r+1/2}\widehat f(\xi)\,d\xi=\widehat{Wf}(r).`

此处只需 $`f\in L^1(\mathbb R)`。频率 $`r` 可以是任意实数。

{docstring AnalyticNumberTheory.AnalyticTools.Summation.poissonWindow}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.poissonWindow_ne_zero}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.contDiff_poissonWindow}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.integral_fourier_cell}

# 整数频率上的对称截断
%%%
tag := "symmetric-fourier-samples"
file := "symmetric-fourier-samples"
%%%

以整数 $`-N,\ldots,N` 为中心的单位区间恰好拼成 $`[-N-1/2,N+1/2]`，相邻区间只在端点重叠。相加得到精确等式

$$`\sum_{k=-N}^{N}\widehat{Wf}(k)=\int_{-N-1/2}^{N+1/2}\widehat f(\xi)\,d\xi.`

若 $`f` 在零点附近有界变差，右侧趋于 $`(f(0-)+f(0+))/2`。左侧由此得到一个按正负频率对称取极限的求和公式。

{docstring AnalyticNumberTheory.AnalyticTools.Summation.sum_integral_unitCells}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.symmetricFourierSamples}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.symmetricFourierSamples_window}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.tendsto_symmetricFourierSamples_window}

# 有界变差函数的零延拓
%%%
tag := "zero-extension-of-bounded-variation"
file := "zero-extension-of-bounded-variation"
%%%

设 $`f` 在 $`[a,b]` 上有界变差。先把实数 $`t` 映到 $`\min(b,\max(a,t))`，得到两端作常值延拓的函数，再乘以区间的示性函数。所得零延拓在整条实轴上有界变差且可积。即使端点处发生跳跃，结论也成立。

{docstring AnalyticNumberTheory.AnalyticTools.Summation.boundedVariationOn_indicator_Icc_one}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.boundedVariationOn_zeroExtension}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.integrable_zeroExtension_of_boundedVariation}

# 单位区间中心的 Dirichlet–Jordan 定理
%%%
tag := "dirichlet-jordan-on-a-unit-interval"
file := "dirichlet-jordan-on-a-unit-interval"
%%%

在 $`J=[-1/2,1/2]` 上，$`W` 处处非零，且 $`1/W` 有界变差。设 $`f:J\to\mathbb C` 有界变差，对 $`f/W` 作零延拓并应用{ref "symmetric-fourier-samples"}[对称截断公式]。由于 $`W(0)=1`，左右极限均保持不变。因此

$$`\lim_{N\to\infty}\sum_{k=-N}^N\int_J f(t)e^{-2\pi ikt}\,dt
=\frac{f(0-)+f(0+)}2.`

零点的指定函数值以及两个端点的取值均不影响这个极限。

{docstring AnalyticNumberTheory.AnalyticTools.Summation.boundedVariationOn_inv_poissonWindow}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.tendsto_centered_fourier_series}

# 从整数平移到多个单位区间
%%%
tag := "poisson-summation-over-adjacent-cells"
file := "poisson-summation-over-adjacent-cells"
%%%

取 $`e(x)=\exp(2\pi i x)`。在整数频率 $`k` 下把自变量平移整数 $`n`，有 $`e(-k(t+n))=e(-kt)`。所以每个以整数为中心的单位区间都能使用{ref "dirichlet-jordan-on-a-unit-interval"}[中心点收敛定理]。将从 $`A` 到 $`B` 的有限个区间相加，就能在 $`[A-1/2,B+1/2]` 上求和。

{docstring AnalyticNumberTheory.AnalyticTools.Summation.fourierMidpoint}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.intervalFourierSample}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.poissonPartialSum}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.centeredCell}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.fourier_centeredCell}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.tendsto_centeredCell}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.poisson_unitCells}

# Poisson 求和中的端点和跳点
%%%
tag := "poisson-endpoint-and-jump-weights"
file := "poisson-endpoint-and-jump-weights"
%%%

把 $`[a,b]` 外的函数值补为零，记补零后左右极限的平均值为 $`\bar f(x)`。当 $`a<b` 时，

$$`\bar f(x)=\begin{cases}
f(a+)/2 & x=a,\\
(f(x-)+f(x+))/2 & a<x<b,\\
f(b-)/2 & x=b,\\
0 & x\notin[a,b].
\end{cases}`

区间若退化为单点，左右极限都为零。特别地，改变孤立跳点处的函数值不影响公式。

{docstring AnalyticNumberTheory.AnalyticTools.Summation.intervalMidpoint}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.intervalMidpoint_left}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.intervalMidpoint_right}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.intervalMidpoint_interior}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.intervalMidpoint_outside}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.fourierMidpoint_zeroExtension}

# 有界变差函数的有限 Poisson 求和
%%%
tag := "finite-poisson-for-bounded-variation"
file := "finite-poisson-for-bounded-variation"
%%%

设 $`a\le b`，复值函数 $`f` 在 $`[a,b]` 上有界变差。采用{ref "poisson-endpoint-and-jump-weights"}[端点和跳点的权重]，有

$$`\sum_{n=\lceil a\rceil}^{\lfloor b\rfloor}\bar f(n)
=\lim_{N\to\infty}\sum_{k=-N}^N\int_a^b f(t)e^{-2\pi i kt}\,dt.`

对补零后的函数，先把积分区间向两侧扩充至半整数端点，再按单位区间求和。新增的整数在原区间外，贡献为零。这里的频率和按对称主值理解，公式无需绝对收敛假设。

{docstring AnalyticNumberTheory.AnalyticTools.Summation.intervalFourierSample_zeroExtension}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.poisson_summation_interval_bv}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.poisson_summation_integer_interval_bv}

# 一个周期在接缝处的 Fourier 收敛
%%%
tag := "fourier-series-at-the-period-seam"
file := "fourier-series-at-the-period-seam"
%%%

对区间 $`[n,n+1]` 取 $`n\in\mathbb Z`。区间内只有两个整数端点，所以 Fourier 级数在接缝处收敛到 $`(f(n+)+f((n+1)-))/2`。例如把 $`f(t)=t` 从 $`[0,1]` 周期延拓，接缝处的 Fourier 值为 $`1/2`。

{docstring AnalyticNumberTheory.AnalyticTools.Summation.poisson_summation_single_period}

# 把总变差分配到整数平移区间
%%%
tag := "variation-on-translated-unit-intervals"
file := "variation-on-translated-unit-intervals"
%%%

取 $`J_n=[y+n,y+n+1]`，记 $`V_n` 为 $`f` 在 $`J_n` 上的变差。按从左到右的次序拼接有限多个区间中的分割，就有 $`\sum_{n\in S}V_n\le V_{\mathbb R}(f)`。相邻区间可以共用一个端点。若总变差有限，所有 $`V_n` 组成的级数就收敛。

{docstring AnalyticNumberTheory.AnalyticTools.Summation.sum_eVariationOn_ordered}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.sum_eVariationOn_integerCells_le}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.integerCellVariation}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.sum_integerCellVariation_le}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.summable_integerCellVariation}

# 平移整数格上共同的可和上界
%%%
tag := "summable-bound-for-shifted-lattices"
file := "summable-bound-for-shifted-lattices"
%%%

设 $`f` 可积且总变差有限。对 $`x\in[y,y+1]` 和任一 $`t\in J_n`，都有 $`|f(x+n)|\le |f(t)|+V_n`。将右边对 $`t` 积分，得到

$$`|f(x+n)|\le \int_{J_n}|f(t)|\,dt+V_n.`

右边与 $`x` 无关，其总和至多为 $`\|f\|_1+V_{\mathbb R}(f)`。因此每个平移整数格上的取值都绝对可和，包括在跳点直接取样的情形。

{docstring AnalyticNumberTheory.AnalyticTools.Summation.integerCellBound}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.norm_translate_le_integerCellBound}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.summable_integerCellBound}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.summable_integer_translate}

# 周期化的一致收敛与变差控制
%%%
tag := "periodization-and-total-variation"
file := "periodization-and-total-variation"
%%%

令 $`P(x)=\sum_{n\in\mathbb Z} f(x+n)`。由{ref "summable-bound-for-shifted-lattices"}[共同的可和上界]，这个级数在任意单位区间上一致收敛，重排下标给出 $`P(x+1)=P(x)`。

每个有限部分和在一个周期内的变差至多为 $`V_{\mathbb R}(f)`。利用总变差对逐点收敛的下半连续性，把相同的上界传给 $`P`。

{docstring AnalyticNumberTheory.AnalyticTools.Summation.integerPeriodization}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.integerPeriodization_periodic}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.tendstoUniformlyOn_integerPeriodization}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.eVariationOn_finsetSum_le}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.eVariationOn_integerPeriodization_le}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.boundedVariationOn_integerPeriodization}

# 在一个周期上还原整轴积分
%%%
tag := "integrating-an-integer-periodization"
file := "integrating-an-integer-periodization"
%%%

先把实轴按 $`[y+n,y+n+1]` 分段，再把每一段平移回 $`[y,y+1]`。若 $`f` 绝对可积，对其范数作同样的分段可以验证交换求和与积分的条件，从而

$$`\int_y^{y+1}\sum_{n\in\mathbb Z} f(t+n)\,dt=\int_{\mathbb R}f(t)\,dt.`

这一步适用于任意起点 $`y`，对变差没有要求。

{docstring AnalyticNumberTheory.AnalyticTools.Summation.hasSum_integral_translates}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.integral_integerPeriodization}

# 平移下的整数相位与单侧极限
%%%
tag := "integer-phases-and-translated-limits"
file := "integer-phases-and-translated-limits"
%%%

对整数 $`k,n` 有 $`e^{-2\pi ik(t+n)}=e^{-2\pi ikt}`。同时，令 $`t` 从左或从右趋于零，$`f(t+n)` 分别趋于 $`f(n-)` 与 $`f(n+)`。前一个恒等式用来计算周期化后的 Fourier 系数，后两个极限用来确定反演值。

{docstring AnalyticNumberTheory.AnalyticTools.Summation.fourierPhase_int_translate}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.tendsto_translate_zero_limits}

# 周期化函数在零点的左右极限
%%%
tag := "one-sided-limits-of-periodizations"
file := "one-sided-limits-of-periodizations"
%%%

在零点两侧分别使用同一个可和上界，就可以把极限移入级数，得到 $`P(0-)=\sum_n f(n-)` 和 $`P(0+)=\sum_n f(n+)`。因此 $`P` 在零点的 Fourier 中点值等于所有整数处中点值之和。左右两列极限都绝对可和。

{docstring AnalyticNumberTheory.AnalyticTools.Summation.leftLim_integerPeriodization}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.rightLim_integerPeriodization}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.hasSum_fourierMidpoint}

# 整条实轴上有界变差函数的 Poisson 求和
%%%
tag := "poisson-summation-for-integrable-bv-functions"
file := "poisson-summation-for-integrable-bv-functions"
%%%

若复值函数 $`f` 在实轴上绝对可积且总变差有限，则

$$`\sum_{n\in\mathbb Z}\frac{f(n-)+f(n+)}2
=\lim_{N\to\infty}\sum_{k=-N}^N\widehat f(k).`

左侧绝对收敛，右侧按对称主值取极限。证明时先计算 $`P` 在整数频率上的 Fourier 系数，再对一个周期应用{ref "finite-poisson-for-bounded-variation"}[有限 Poisson 求和]。若 $`f` 在所有整数处连续，左侧可以直接写成 $`\sum_n f(n)`。

{docstring AnalyticNumberTheory.AnalyticTools.Summation.intervalFourierSample_integerPeriodization}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.poisson_summation_bv}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.fourierMidpoint_of_continuousAt}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.poisson_summation_bv_of_continuousAt_int}

# 单调尾部与实轴上的总变差
%%%
tag := "total-variation-with-monotone-tails"
file := "total-variation-with-monotone-tails"
%%%

实值可积函数在右半直线上若单调不减，就不能取得正值。否则从这个点往右，绝对值都有一个正下界。由此可用有限端点的函数值控制整段的变差。左侧同理，递减时可改用 $`-f`。

只要中间的紧区间上有界变差，两端各自单调，拼接三段就得到全实轴上的有界变差性。

{docstring AnalyticNumberTheory.AnalyticTools.Summation.boundedVariationOn_Ici_of_integrable_monotone}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.boundedVariationOn_Iic_of_integrable_monotone}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.boundedVariationOn_of_monotone_tails}

# 两端单调时反常积分的绝对收敛
%%%
tag := "absolute-integrability-from-monotone-tails"
file := "absolute-integrability-from-monotone-tails"
%%%

若实函数在左、右两端分别单调，则向两侧充分远处移动后，两边各自保持同一个符号。于是每一端的绝对值积分都等于原积分或其相反数。若从负无穷到零、从零到正无穷的两个反常积分分别收敛，加上局部可积性就能推出全实轴上的绝对可积性。

{docstring AnalyticNumberTheory.AnalyticTools.Summation.integrable_of_improper_monotone_tails}

# 两端单调的实函数的 Poisson 求和
%%%
tag := "poisson-summation-with-monotone-tails"
file := "poisson-summation-with-monotone-tails"
%%%

设 $`f` 在每个紧区间上有界变差，在 $`(-\infty,a]` 和 $`[b,\infty)` 上分别单调，且两端的反常积分分别收敛。两端的单调方向可以独立选择。

由{ref "absolute-integrability-from-monotone-tails"}[反常积分的绝对收敛]与{ref "total-variation-with-monotone-tails"}[总变差估计]，即可应用整轴上的 Poisson 公式。定理同时给出了整数处左右极限平均值的绝对可和性。

{docstring AnalyticNumberTheory.AnalyticTools.Summation.fourierMidpoint_ofReal}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.poisson_summation_monotone_tails}

# 从相邻积分恢复函数值和导数
%%%
tag := "recovering-values-from-adjacent-integrals"
file := "recovering-values-from-adjacent-integrals"
%%%

记 $`g=f'`、$`h=f''`。两次分部积分给出

$$`\int_x^y f(t)\,dt=(y-x)f(x)+\tfrac12(y-x)^2g(x)+\tfrac12\int_x^y(y-t)^2h(t)\,dt.`

这是有向积分的恒等式，可以分别取 $`y=x+1` 和 $`y=x-1`。扣除余项后，两个结果相减得到 $`2f(x)`，相加得到 $`g(x)`。

{docstring AnalyticNumberTheory.AnalyticTools.Summation.integralTaylorRemainder}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.integral_taylor_linear}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.norm_integralTaylorRemainder_le}

# 二阶导数可积时函数及其导数的衰减
%%%
tag := "decay-from-improper-integrals"
file := "decay-from-improper-integrals"
%%%

设 $`f` 二次连续可微，$`f''` 绝对可积，并且 $`\int_0^\infty f` 收敛。令 $`x\to+\infty`，从 $`x` 到 $`x\pm1` 的积分都趋于零。相应的 Taylor 余项由这两个单位区间上的 $`|f''|` 积分控制，同样趋于零。因此 $`f(x)` 与 $`f'(x)` 都趋于零。

负半轴有独立的结论。整个论证适用于复值函数，允许原函数的反常积分只条件收敛。

{docstring AnalyticNumberTheory.AnalyticTools.Summation.tendsto_zero_of_improper_second_derivative_atTop}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.tendsto_zero_of_improper_second_derivative_atBot}

# Fourier 积分的两次分部积分
%%%
tag := "two-integrations-by-parts-for-fourier-integrals"
file := "two-integrations-by-parts-for-fourier-integrals"
%%%

令 $`z=2\pi i\xi`，$`w_\xi(t)=e^{-zt}`。由于 $`w_\xi'=-zw_\xi`，对 $`\xi\ne0` 有

$$`z^2\int_a^b w_\xi f
=\int_a^b w_\xi f''-\left[w_\xi f'\right]_a^b-z\left[w_\xi f\right]_a^b.`

先在有限区间上保留两个边界项，待证得 $`f` 与 $`f'` 在两端的衰减后再取极限。

{docstring AnalyticNumberTheory.AnalyticTools.Summation.fourierMultiplier}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.fourierWave}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.hasDerivAt_fourierWave}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.integral_fourierWave_mul}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.integrable_fourierWave_mul}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.integral_fourierWave_derivative}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.integral_fourierWave_twice}

# 原函数仅条件可积时的 Fourier 变换
%%%
tag := "fourier-integrals-with-conditional-convergence"
file := "fourier-integrals-with-conditional-convergence"
%%%

设 $`f''` 连续且绝对可积，$`L=\int_{-\infty}^0 f` 与 $`R=\int_0^\infty f` 分别收敛。令 $`a\to-\infty`、$`b\to+\infty`，可得

$$`\lim\int_a^b f(t)e^{-2\pi i \xi t}\,dt=
\begin{cases}L+R & \xi=0,\\
\widehat{f''}(\xi)/(2\pi i\xi)^2 & \xi\ne0.
\end{cases}`

下文把右边记作 $`G(\xi)`。零频率单独计算。若 $`f` 绝对可积，$`G` 与通常的 Fourier 变换相等。

{docstring AnalyticNumberTheory.AnalyticTools.Summation.ImproperFourierHypotheses}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.secondDerivativeTransform}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.tendsto_improper_integral}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.tendsto_improper_fourier}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.secondDerivativeTransform_eq_fourier}

# 从 Euler 公式得到双向整数和
%%%
tag := "two-sided-lattice-sums-from-euler-summation"
file := "two-sided-lattice-sums-from-euler-summation"
%%%

对 $`M<n\le N` 使用二阶 Euler–Maclaurin 公式。若 $`f` 满足{ref "fourier-integrals-with-conditional-convergence"}[反常 Fourier 积分的条件]，让两端独立趋向无穷，边界项全部消失。剩下的公式是

$$`\lim_{\substack{M\to-\infty\\N\to+\infty}}\sum_{M<n\le N}f(n)
=L+R-\int_{\mathbb R} b_2(t)f''(t)\,dt.`

最后的积分绝对收敛，因为 $`|b_2|\le1/12`。

{docstring AnalyticNumberTheory.AnalyticTools.Summation.integrable_bernoulliKernel_two_mul}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.euler_integer_second_derivative}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.tendsto_integerSum_of_improper_second_derivative}

# 一阶导数在整数格上的有序求和
%%%
tag := "ordered-lattice-sum-of-the-derivative"
file := "ordered-lattice-sum-of-the-derivative"
%%%

对 $`g=f'` 使用一阶 Euler 公式。其中 $`\int_M^N g=f(N)-f(M)`，在两端趋于无穷时消失，端点处的导数项也趋于零。由此得到 $`\lim\sum_{M<n\le N}f'(n)=\int_{\mathbb R}(\{t\}-1/2)f''(t)\,dt`。右侧积分由 $`\|f''\|_1/2` 控制。

{docstring AnalyticNumberTheory.AnalyticTools.Summation.integrable_sawtooth_mul_complex}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.tendsto_derivative_integerSum}

# 二阶 Bernoulli 核的双向 Fourier 展开
%%%
tag := "bilateral-fourier-series-of-the-quadratic-kernel"
file := "bilateral-fourier-series-of-the-quadratic-kernel"
%%%

取 $`c_0=0`，并对 $`k\ne0` 取 $`c_k=1/(2\pi ik)^2`。按照 Fourier 积分采用的负号约定，

$$`-b_2(t)=\sum_{k\in\mathbb Z}c_ke^{-2\pi ikt}.`

这个级数绝对收敛。将正负频率配对，就得到实余弦展开。

{docstring AnalyticNumberTheory.AnalyticTools.Summation.inverseSquareMultiplier}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.summable_inverseSquareMultiplier}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.hasSum_inverseSquareMultiplier_wave}

# 把 Euler 余项写成 Fourier 采样和
%%%
tag := "fourier-samples-of-the-euler-remainder"
file := "fourier-samples-of-the-euler-remainder"
%%%

在二阶核的双向 Fourier 展开中逐项乘以 $`h=f''` 并积分。由于 $`\|h\|_1\sum_k |c_k|<\infty`，求和和积分可以交换，从而

$$`-\int_{\mathbb R} b_2(t)h(t)\,dt=\sum_{k\in\mathbb Z}c_k\widehat h(k).`

再加上零频率对应的 $`L+R`，就得到 $`G` 在整数格上的绝对收敛和。

{docstring AnalyticNumberTheory.AnalyticTools.Summation.hasSum_inverseSquareMultiplier_fourier}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.hasSum_secondDerivativeTransform}

# 二阶导数绝对可积的 Poisson 求和
%%%
tag := "poisson-summation-with-integrable-second-derivative"
file := "poisson-summation-with-integrable-second-derivative"
%%%

设 $`f` 二次连续可微，$`f''` 绝对可积，$`f` 在两端的反常积分分别收敛。将{ref "two-sided-lattice-sums-from-euler-summation"}[整数和的 Euler 公式]与{ref "fourier-samples-of-the-euler-remainder"}[余项的 Fourier 展开]合并，得到

$$`\lim_{\substack{M\to-\infty\\N\to+\infty}}\sum_{M<n\le N}f(n)
=\sum_{k\in\mathbb Z}G(k).`

左边允许两端以不同速度趋于无穷，右边绝对收敛。这个版本不要求函数在尾部单调。

{docstring AnalyticNumberTheory.AnalyticTools.Summation.poisson_summation_second_derivative}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.poisson_summation_two_cutoffs}

# 两侧都绝对收敛的 Poisson 公式
%%%
tag := "absolute-convergence-on-both-poisson-lattices"
file := "absolute-convergence-on-both-poisson-lattices"
%%%

若进一步有 $`f\in L^1(\mathbb R)`，则 $`\sum_n |f(n)|` 和 $`\sum_n |f'(n)|` 都收敛。证明对相邻的两个单位区间应用{ref "recovering-values-from-adjacent-integrals"}[积分型 Taylor 公式]，然后对积分和余项的绝对值求和。此时可直接写成

$$`\sum_{n\in\mathbb Z}f(n)=\sum_{k\in\mathbb Z}\widehat f(k).`

{docstring AnalyticNumberTheory.AnalyticTools.Summation.improperFourierHypotheses_of_integrable}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.summable_samples_of_integrable_second_derivative}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.poisson_summation_integrable_second_derivative}

# 用两个截点定义平移格点和
%%%
tag := "ordered-sums-of-shifted-lattice-samples"
file := "ordered-sums-of-shifted-lattice-samples"
%%%

取两个独立的整数截点，记
$$`S_{M,N}(x)=\sum_{M<n\le N} f(n+x),\qquad S(x)=\lim_{\substack{M\to-\infty\\N\to+\infty}}S_{M,N}(x).`

在{ref "poisson-summation-with-integrable-second-derivative"}[二阶导数版 Poisson 公式]的条件下，用 $`f(t+x)` 代替 $`f(t)` 时，左右两段反常积分分别增加和减少 $`\int_0^x f(t)\,dt`。这就把无平移时的收敛结论推广到每一个 $`x`。当格点上的取值绝对可和时，$`S(x)` 与无条件和相同。

{docstring AnalyticNumberTheory.AnalyticTools.Summation.latticePartialSum}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.orderedPeriodization}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.ImproperFourierHypotheses.translate}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.tendsto_orderedPeriodization}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.tendsto_orderedPeriodization_derivative}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.orderedPeriodization_eq_tsum}

# 平移反常积分的一致截断
%%%
tag := "uniform-truncation-of-translated-integrals"
file := "uniform-truncation-of-translated-integrals"
%%%

假设 $`\int_a^b F(t)\,dt` 在两端分别趋于无穷时收敛。把被积函数换成 $`F(t+x)`，等价于把截点换成 $`a+x,b+x`。对任意紧集 $`K`，只要按 $`K` 的上下界把两个截点向外多移一段，就能对所有 $`x\in K` 同时控制误差。

固定实频率 $`\xi` 后，{ref "fourier-integrals-with-conditional-convergence"}[反常 Fourier 积分]也有相同的结论。换元会多出因子 $`e^{2\pi i\xi x}`，它的模恒为一。

{docstring AnalyticNumberTheory.AnalyticTools.Summation.tendstoUniformlyOn_intervalIntegral_translate}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.tendstoUniformlyOn_integral_translate}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.tendstoUniformlyOn_improper_translate}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.tendstoUniformlyOn_improper_fourier_translate}

# 格点增量的可和上界
%%%
tag := "summable-bounds-for-lattice-increments"
file := "summable-bounds-for-lattice-increments"
%%%

设 $`g'` 连续且绝对可积。对 $`y\le x\le y+1`，微积分基本定理给出
$$`|g(n+x)-g(n+y)|\le \int_{n+y}^{n+y+1}|g'(t)|\,dt.`

右侧对 $`n\in\mathbb Z` 求和恰好是 $`\|g'\|_1`。只要已知 $`x=y` 处的格点和收敛，就能用增量级数的一致绝对收敛把它推广到整个单位区间。

{docstring AnalyticNumberTheory.AnalyticTools.Summation.summable_bound_lattice_increments}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.tendstoUniformlyOn_latticePartialSum_of_anchor}

# 导数格点和在紧集上的一致收敛
%%%
tag := "local-uniform-convergence-of-derivative-sums"
file := "local-uniform-convergence-of-derivative-sums"
%%%

取 $`g=f'`，则{ref "summable-bounds-for-lattice-increments"}[格点增量的估计]只要求 $`f''` 连续且绝对可积。在每个单位区间上再用左端点处导数格点和的收敛性，得到 $`\sum_n f'(n+x)` 局部一致收敛。有限部分和都连续，故极限也连续。

{docstring AnalyticNumberTheory.AnalyticTools.Summation.tendstoLocallyUniformly_lattice_derivative}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.tendstoUniformlyOn_lattice_derivative}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.continuous_orderedPeriodization_derivative}

# 有序周期化的逐项求导
%%%
tag := "differentiating-ordered-periodization"
file := "differentiating-ordered-periodization"
%%%

对有限部分和逐项求导，再使用导数级数的局部一致收敛和原级数的逐点收敛，就有
$$`S'(x)=\lim_{\substack{M\to-\infty\\N\to+\infty}}\sum_{M<n\le N} f'(n+x).`

右侧连续，故 $`S\in C^1(\mathbb R)`。令 $`D=S-S_{M,N}`。在单位区间 $`[y,y+1]` 上有 $`|D(x)|\le |D(y)|+\sup |D'|`，由此也得到原级数在任意紧集上的一致收敛。

{docstring AnalyticNumberTheory.AnalyticTools.Summation.hasDerivAt_latticePartialSum}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.hasDerivAt_orderedPeriodization}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.contDiff_orderedPeriodization}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.tendstoLocallyUniformly_lattice}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.tendstoUniformlyOn_lattice}

# 平移格点上的 Poisson 求和
%%%
tag := "poisson-summation-on-shifted-lattices"
file := "poisson-summation-on-shifted-lattices"
%%%

设 $`f\in C^2(\mathbb R)`，$`f''` 绝对可积，$`f` 的左右反常积分分别收敛。令 $`G` 为{ref "fourier-integrals-with-conditional-convergence"}[反常 Fourier 变换]。则
$$`\lim_{\substack{M\to-\infty\\N\to+\infty}}\sum_{M<n\le N} f(n+x)
=\sum_{k\in\mathbb Z}e^{2\pi i k x}G(k).`

左端在紧集上一致收敛。由于 $`\sum_k|G(k)|<\infty`，右端在整个实轴上一致且绝对收敛。正号来自换元 $`u=t+x`，即 $`e^{-2\pi i k t}=e^{2\pi i k x}e^{-2\pi i k u}`。若另有 $`f\in L^1`，两端都可以按无条件和理解。

{docstring AnalyticNumberTheory.AnalyticTools.Summation.secondDerivativeTransform_translate}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.hasSum_translated_poisson}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.tendstoUniformly_translated_poisson}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.translated_poisson_of_integrable}

# 周期化的 Fourier 系数与整数采样
%%%
tag := "fourier-coefficients-of-ordered-periodization"
file := "fourier-coefficients-of-ordered-periodization"
%%%

在{ref "poisson-summation-on-shifted-lattices"}[平移格点公式]的右侧，将 $`x` 换成 $`x+1` 后每一项都保持不变。因此 $`S` 及其导数都以 1 为周期。对每个整数 $`k` 有
$$`\int_0^1 S(x)e^{-2\pi ikx}\,dx=G(k).`

这一等式既可在商群 $`\mathbb R/\mathbb Z` 上使用，也可直接按单位区间上的积分使用。取 $`k=0` 就得到周期平均值与原函数反常积分的关系。

{docstring AnalyticNumberTheory.AnalyticTools.Summation.periodic_orderedPeriodization}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.periodic_orderedPeriodization_derivative}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.fourierCoeff_orderedPeriodization}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.fourierCoeffOn_orderedPeriodization}

# 等距格点上的左右极限
%%%
tag := "midpoint-samples-on-affine-lattices"
file := "midpoint-samples-on-affine-lattices"
%%%

令 $`a>0`，$`b\in\mathbb R`。仿射映射 $`t\mapsto at+b` 严格递增，所以它保持左右极限的方向，也保持有界变差性。写
$$`f_*(x)=\frac{f(x-)+f(x+)}2.`

当 $`f` 在实轴上绝对可积且有界变差时，$`\sum_{n\in\mathbb Z}|f_*(an+b)|<\infty`。这个结论允许格点落在跳点上。

{docstring AnalyticNumberTheory.AnalyticTools.Summation.boundedVariationOn_affine}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.fourierMidpoint_affine}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.summable_fourierMidpoint_affine}

# 有界变差函数的格距与对偶格距
%%%
tag := "reciprocal-spacing-poisson-for-bv-functions"
file := "reciprocal-spacing-poisson-for-bv-functions"
%%%

对 $`t\mapsto f(at+b)` 应用{ref "poisson-summation-for-integrable-bv-functions"}[整轴上的有界变差版 Poisson 公式]。当 $`a>0` 时，换元给出
$$`\sum_{n\in\mathbb Z}f_*(an+b)=\lim_{N\to\infty}\frac1a\sum_{k=-N}^N e^{2\pi i b k/a}\widehat f(k/a).`

若格点都是连续点，就能用 $`f` 代替 $`f_*`。取 $`b=0`，记 $`\beta=1/a`，把两边乘以 $`\sqrt a` 得到对称的形式
$$`\sqrt a\sum_n f_*(an)=\sqrt\beta\lim_{N\to\infty}\sum_{k=-N}^N\widehat f(\beta k).`

{docstring AnalyticNumberTheory.AnalyticTools.Summation.poisson_summation_bv_affine}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.poisson_summation_bv_reciprocal}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.poisson_summation_bv_affine_of_continuousAt}

# 反常 Fourier 变换的伸缩公式
%%%
tag := "scaling-the-improper-fourier-transform"
file := "scaling-the-improper-fourier-transform"
%%%

若 $`f` 满足{ref "fourier-integrals-with-conditional-convergence"}[反常 Fourier 积分的条件]，且 $`a>0`，则 $`F(t)=f(at)` 也满足相同的条件。两段反常积分各自除以 $`a`，二阶导数变为 $`a^2f''(at)`。因此对所有实频率都有 $`G_F(\xi)=a^{-1}G_f(\xi/a)`，包括零频率。

{docstring AnalyticNumberTheory.AnalyticTools.Summation.ImproperFourierHypotheses.scale}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.secondDerivativeTransform_scale}

# 二阶导数条件下任意格距的 Poisson 公式
%%%
tag := "affine-poisson-with-integrable-second-derivative"
file := "affine-poisson-with-integrable-second-derivative"
%%%

将{ref "poisson-summation-on-shifted-lattices"}[平移格点公式]用在 $`F(t)=f(at)` 和平移量 $`b/a` 上。由伸缩公式得到
$$`\lim_{\substack{M\to-\infty\\N\to+\infty}}\sum_{M<n\le N}f(an+b)
=\frac1a\sum_{k\in\mathbb Z} e^{2\pi i k b/a}G_f(k/a).`

固定格距 $`a>0`，左侧关于 $`b` 在紧集上一致收敛，右侧绝对收敛。与{ref "reciprocal-spacing-poisson-for-bv-functions"}[有界变差情形]对照时，须留意两种公式各自在哪一侧保留截点。

{docstring AnalyticNumberTheory.AnalyticTools.Summation.hasSum_affine_improper_poisson}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.tendstoUniformlyOn_affine_improper_poisson}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.poisson_summation_affine_second_derivative}

# 有限区间上的 Poisson 求和
%%%
tag := "finite-interval-poisson"
file := "finite-interval-poisson"
%%%

{index}[Poisson 求和]设 $`q` 为正整数，$`F` 在 $`[0,q]` 上有连续的一阶导数，且 $`F(0)=F(q)`。取 $`e(t)=\exp(2\pi i t)`，则

$$`\sum_{r=0}^{q-1} F(r)=\sum_{k\in\mathbb Z}\int_0^q F(t)e(-kt)\,dt.`

右侧绝对收敛。左侧取 $`r=0,\ldots,q-1`，共同端点值恰好计入一次。

{docstring AnalyticNumberTheory.ExponentialSums.hasSum_finiteIntervalPoisson}

将单位区间上的函数 $`G(t)=\sum_{r=0}^{q-1}F(t+r)` 首尾相接，得到圆上的连续函数。由于 $`G(0)=G(1)`，对第 $`k\ne0` 个 Fourier 系数分部积分时，端点项消失。余项含有 $`1/k` 和 $`G'` 的 Fourier 系数。两列都平方可和，故 $`G` 的 Fourier 系数绝对可和。把 Fourier 级数在零点求值即得公式。这一论证只需要原函数的两个端点值相等。

{docstring AnalyticNumberTheory.AnalyticTools.Summation.summable_fourierCoeffOn_of_equal_endpoints}

{docstring AnalyticNumberTheory.AnalyticTools.Summation.hasSum_fourierCoeffOn_of_equal_endpoints}

# 指数阻尼 Gamma 核的空间导数
%%%
tag := "spatial-derivatives-of-the-damped-gamma-kernel"
file := "spatial-derivatives-of-the-damped-gamma-kernel"
%%%

设 $`K_s(z,t)=e^{-zt}t^{s-1}`，其中 $`t>0`。对 $`t` 求导一次得到 $`(s-1)K_{s-1}-zK_s`。当 $`z=\varepsilon\ge0` 时，二阶导数的模至多为 $`(\lvert s-1\rvert\lvert s-2\rvert+2\lvert s-1\rvert+2)t^{\Re s-3}`。这一上界对全部阻尼参数通用，因而可用于令阻尼趋于零的积分极限。

{docstring AnalyticNumberTheory.AnalyticTools.gammaLaplaceDerivative}

{docstring AnalyticNumberTheory.AnalyticTools.gammaLaplaceSecondDerivative}

{docstring AnalyticNumberTheory.AnalyticTools.hasDerivAt_gammaLaplaceKernel}

{docstring AnalyticNumberTheory.AnalyticTools.hasDerivAt_gammaLaplaceDerivative}

{docstring AnalyticNumberTheory.AnalyticTools.norm_gammaLaplaceSecondDerivative_le}

# 在 Mellin 积分中去除实阻尼
%%%
tag := "removing-real-damping-from-a-mellin-integral"
file := "removing-real-damping-from-a-mellin-integral"
%%%

在正半轴的可测子集上，若 $`t^{\Re s-1}` 可积，则可在积分号内令 $`\varepsilon\downarrow0`，把 $`e^{-(\varepsilon+i\tau)t}t^{s-1}` 替换为 $`e^{-i\tau t}t^{s-1}`。这一结论同时覆盖有限区间的零端点和幂可积的无穷尾部。

{docstring AnalyticNumberTheory.AnalyticTools.tendsto_gammaLaplaceKernel_integral_boundary}

# Lipschitz 格点和的零项与正则部分
%%%
tag := "regular-part-of-the-lipschitz-lattice-sum"
file := "regular-part-of-the-lipschitz-lattice-sum"
%%%

从 $`\sum_{n\in\mathbb Z} e^{2\pi ian}(z+ni)^{-s}` 中取出零项 $`z^{-s}`，其余部分记为 $`G(s,z,a)`。在 $`|z|\le r<1` 上，非零格点与 $`-z` 的距离至少为 $`(1-r)|n|`。由此得到对 $`z` 一致的可求和上界，并证明当 $`\Re s>1` 时，$`G` 在整个开单位圆盘上全纯。逐项求导将权从 $`s` 提升至 $`s+1`。

{docstring AnalyticNumberTheory.AnalyticTools.lipschitzRegularTerm}

{docstring AnalyticNumberTheory.AnalyticTools.lipschitzRegularPart}

{docstring AnalyticNumberTheory.AnalyticTools.norm_lipschitzRegularTerm_le}

{docstring AnalyticNumberTheory.AnalyticTools.hasDerivAt_lipschitzRegularTerm}

{docstring AnalyticNumberTheory.AnalyticTools.analyticAt_lipschitzRegularPart}

{docstring AnalyticNumberTheory.AnalyticTools.lipschitz_row_eq_singular_add_regular}

# Lipschitz 格点和关于权的整函数延拓
%%%
tag := "entire-weight-continuation-of-the-lipschitz-sum"
file := "entire-weight-continuation-of-the-lipschitz-sum"
%%%

固定 $`\Re z>0`，带指数阻尼的正项指标级数在每个有界权集上一致绝对收敛。将级数乘以 $`(2\pi)^s/\Gamma(s)` 后减去 $`z^{-s}`，得到 $`G(s,z,a)` 关于权 $`s` 的整函数延拓。它在 $`\Re s>1` 上与去掉零项的格点和一致。

{docstring AnalyticNumberTheory.AnalyticTools.dampedGammaSeries}

{docstring AnalyticNumberTheory.AnalyticTools.differentiable_dampedGammaSeries}

{docstring AnalyticNumberTheory.AnalyticTools.lipschitzWeightContinuation}

{docstring AnalyticNumberTheory.AnalyticTools.differentiable_lipschitzWeightContinuation}

{docstring AnalyticNumberTheory.AnalyticTools.lipschitzWeightContinuation_eq_regularPart}

# 正则格点和的 Taylor 系数
%%%
tag := "taylor-coefficients-of-the-regular-lipschitz-sum"
file := "taylor-coefficients-of-the-regular-lipschitz-sum"
%%%

对 $`(z+ni)^{-s}` 逐项求导得到 $`\partial_zG(s,z,a)=-sG(s+1,z,a)`。反复求导表明，$`z^k` 的系数为 $`(-1)^k(s)_kG(s+k,0,a)/k!`，其中 $`(s)_k=s(s+1)\cdots(s+k-1)`。Taylor 级数在 $`|z|<1` 上收敛到原函数。

{docstring AnalyticNumberTheory.AnalyticTools.hasDerivAt_lipschitzRegularPart}

{docstring AnalyticNumberTheory.AnalyticTools.iteratedDeriv_lipschitzRegularPart}

{docstring AnalyticNumberTheory.AnalyticTools.hasSum_lipschitzRegularPart_taylor}

# 平移 Gamma 核的 Poisson 求和
%%%
tag := "poisson-summation-of-a-shifted-gamma-density"
file := "poisson-summation-of-a-shifted-gamma-density"
%%%

取 $`f(t)=e^{-vt}t^{s-1}` 于 $`t>0`，在 $`t\le0` 令它为零。若 $`\Re s>1,\ \Re v>0`，这个函数连续，其 Fourier 变换为 $`\Gamma(s)(v+2\pi i\xi)^{-s}`。在 $`a\in(0,1]` 处使用 Poisson 求和时，正实轴上只留下 $`k+a,\ k\ge0`，对偶的整数格点上则出现相位 $`e^{2\pi i n a}`。平移等于一时，零点的函数值为零，公式仍然成立。

{docstring AnalyticNumberTheory.AnalyticTools.summable_unit_lattice_cpow}

{docstring AnalyticNumberTheory.AnalyticTools.summable_shifted_gamma_density}

{docstring AnalyticNumberTheory.AnalyticTools.lipschitz_summation_laplace_shifted}

# 带加性特征的 Lipschitz 公式
%%%
tag := "shifted-lipschitz-formula-on-a-vertical-lattice"
file := "shifted-lipschitz-formula-on-a-vertical-lattice"
%%%

设 $`0<a\le1,\ \Re s>1,\ \Re z>0`。将{ref "poisson-summation-of-a-shifted-gamma-density"}[平移 Gamma 核的求和公式]写在右半平面，得到
$`\sum_{n\in\mathbb Z}\frac{e^{2\pi ina}}{(z+ni)^s}=\frac{(2\pi)^s}{\Gamma(s)}\sum_{k\ge0}(k+a)^{s-1}e^{-2\pi z(k+a)}`。
左边使用主值复幂，且绝对收敛。右边的指数衰减更强，对任意复权 $`s` 都有绝对收敛性。

{docstring AnalyticNumberTheory.AnalyticTools.summable_lipschitz_twisted_row}

{docstring AnalyticNumberTheory.AnalyticTools.summable_lipschitz_damped_series}

{docstring AnalyticNumberTheory.AnalyticTools.lipschitz_summation_shifted}

# 从 Fourier 反演到竖线积分
%%%
tag := "transform-inversion"
file := "transform-inversion"
%%%

{index}[反演公式]设 $`f` 和它的 Fourier 变换都在实轴上绝对可积。在 $`f` 的任一连续点 $`x`，用相反符号的核积分就能恢复函数值：
$$`f(x)=\int_{\mathbb R}e^{2\pi i x\xi}\widehat f(\xi)\,d\xi.`

{docstring fourier_inversion}

对 Mellin 变换取 $`t=e^{-u}`，幂函数核随即化为指数核。固定 $`\sigma\in\mathbb R`，若 $`\int_0^\infty |f(t)|t^{\sigma-1}\,dt` 和变换在直线 $`\operatorname{Re}s=\sigma` 上的积分都绝对收敛，则在 $`x>0` 的连续点有
$$`f(x)=\frac{1}{2\pi}\int_{\mathbb R} x^{-\sigma-it}
                  \mathcal M f(\sigma+it)\,dt.`

{docstring mellin_eq_fourier_bridge}

{docstring mellin_inversion_bridge}

{index}[Bromwich 反演]对单边 Laplace 变换 $`F(s)=\int_0^\infty e^{-su}f(u)\,du`，将 $`e^{-\sigma u}f(u)` 在负半轴及原点取为零，所得函数记为 $`g`。它的 Fourier 变换满足 $`\widehat g(\xi)=F(\sigma+2\pi i\xi)`。因此，如果 $`g` 和 $`t\mapsto F(\sigma+it)` 都绝对可积，则在 $`x>0` 的连续点有
$$`f(x)=\frac{1}{2\pi}\int_{\mathbb R}e^{(\sigma+it)x}F(\sigma+it)\,dt.`
当 $`x<0` 时，同一积分为零。

{docstring fourier_laplaceDamped}

{docstring laplace_inversion}

{docstring laplace_inversion_neg}

# 在跳跃点反演
%%%
tag := "laplace-stieltjes-inversion"
file := "laplace-stieltjes-inversion"
%%%

{index}[Laplace–Stieltjes 反演]设一个单位质量集中在 $`a\ge0`，其累积函数为 $`f(u)=\mathbf{1}_{u>a}`，Laplace 变换为 $`e^{-as}/s`。对称截断竖线积分，先取 $`-T\le\operatorname{Im}s\le T`，再令 $`T\to\infty`。在任意 $`\sigma>0` 上，极限在 $`x<a` 时为零，在 $`x>a` 时为一，在 $`x=a` 时为二分之一。这也给出了原点处单位阶跃的反演值。

{docstring laplaceTransform_unitStep}

{docstring laplace_unitStep_inversion}

对一般正测度 $`\mu` 写 $`L_\mu(s)=\int_{\mathbb R} e^{-su}\,d\mu(u)`。设 $`\mu` 是 σ 有限测度且 $`\int_{\mathbb R}e^{-\sigma u}\,d\mu(u)<\infty`，其中 $`\sigma>0`。在有限高度，交换积分次序把 $`L_\mu(s)/s` 的反演写为 Perron 核 $`K_T(e^{x-u},\sigma)` 关于 $`\mu` 的积分。界 $`|K_T(y,\sigma)|\le 2y^\sigma` 与高度无关，因而可以用控制收敛定理逐点取极限，得到
$$`\lim_{T\to\infty}\frac{1}{2\pi}\int_{-T}^{T}
     e^{(\sigma+it)x}\frac{L_\mu(\sigma+it)}{\sigma+it}\,dt
     =\mu((-\infty,x))+\tfrac12\mu(\{x\}).`

{docstring truncatedBromwich_laplaceStieltjes}

{docstring laplaceStieltjes_inversion}

当 $`\mu` 是支撑在 $`[0,\infty)` 的有限测度时，$`L_\mu(s)/s` 正是累积函数 $`u\mapsto\mu((-\infty,u))` 的单边 Laplace 变换。上述公式在这个函数的每个连续点恢复函数值，在每个跳跃点给出左右极限的平均值。

{docstring laplaceTransform_cumulative}

{docstring laplace_cumulative_inversion}

# 局部有界变差函数的反演
%%%
tag := "laplace-jordan-inversion"
file := "laplace-jordan-inversion"
%%%

{index}[有界变差函数的反演]设 $`F(s)=\int_0^\infty e^{-su}f(u)\,du`，其中 $`f` 为实值函数。选定实数 $`\sigma`，使 $`\int_0^\infty e^{-\sigma u}|f(u)|\,du<\infty`。在 $`x>0` 处，若存在 $`0\le a<x<b` 使 $`f` 在 $`[a,b]` 上有界变差，则
$$`\lim_{T\to\infty}\frac1{2\pi}\int_{-T}^{T}e^{(\sigma+it)x}F(\sigma+it)\,dt
=\frac{f(x-)+f(x+)}2.`

{docstring laplace_jordan_inversion}

当 $`x=0` 时，只需 $`f` 在某个 $`[0,b]` 上有界变差，反演值是 $`f(0+)/2`。这是单边变换的端点效应：从负半轴取过来的极限是零。对任何 $`x<0`，只要加权积分收敛，截断积分的极限都是零。例如 $`f=\mathbf1_{(0,1)}` 在两个端点的反演值同为 $`1/2`，在区间内部的反演值为一。

{docstring laplace_jordan_inversion_zero}

{docstring laplace_jordan_inversion_neg}

为什么只须考察 $`x` 附近的变差？在有限高度 $`T`，将 $`g(u)=e^{-\sigma u}f(u)` 从正半轴用零延拓，Bromwich 积分便等于 $`e^{\sigma x}` 乘以 $`g` 的逆 Fourier 积分，频率范围为 $`|\xi|\le T/(2\pi)`。

{docstring truncatedBromwich_eq_fourier}

{index}[Riemann 局部化原理]两个可积函数若在 $`x` 的邻域相等，其截断逆 Fourier 积分之差趋向于零。把差函数移到原点附近，再除以位移变量，所得函数仍可积。它的 Fourier 变换在正负无穷处都趋向零，这给出了局部化所需的消去。

{docstring truncatedFourierInverse_localization}

在含有 $`x` 的小区间上，用 Jordan 分解把 $`f` 写成两个单调函数的差。可把这两个函数都向左延拓为零、向右延拓为常数。单调函数对应的 Stieltjes 测度在跳跃点给出半个原子质量；取差就恢复了 $`f` 的左右极限平均值。

{docstring exists_monotone_extensions_of_boundedVariation}

{docstring laplace_monotone_inversion}

# Fourier 与 Mellin 在跳跃点的反演
%%%
tag := "fourier-mellin-jordan"
file := "fourier-mellin-jordan"
%%%

{index}[Dirichlet–Jordan 反演]设实值函数 $`f` 在实线上绝对可积，并在含 $`x` 为内点的某个闭区间上有界变差。按频率对称截断，有
$$`\lim_{R\to\infty}\int_{-R}^{R}e^{2\pi i x\xi}\widehat f(\xi)\,d\xi
 =\frac{f(x-)+f(x+)}2.`
这一形式适用于 Fourier 变换不绝对可积的情形。先将 $`x` 平移到正半轴，在该点附近保留原函数，再用局部化原理消去远处的部分，就能把单边反演公式应用到实线上的任意一点。

{docstring truncatedFourierInverse_eq_integral}

{docstring fourier_jordan_inversion}

{index}[Mellin 中点反演]对正半轴上的实值函数，设 $`\int_0^\infty t^{\sigma-1}|f(t)|\,dt<\infty`，并设 $`f` 在某个 $`[a,b]\subset(0,\infty)` 上有界变差。写 $`F(s)=\mathcal M f(s)`。当 $`a<x<b` 时，
$$`\lim_{T\to\infty}\frac1{2\pi}\int_{-T}^{T}x^{-\sigma-it}F(\sigma+it)\,dt
 =\frac{f(x-)+f(x+)}2.`

{docstring mellin_jordan_inversion}

取 $`t=e^{-u}` 后，被积函数变为 $`g(u)=e^{-\sigma u}f(e^{-u})`，反演点变为 $`-\log x`。这个代换反转了次序：$`g` 的左极限对应 $`f(x+)`，右极限对应 $`f(x-)`。相加后，权重 $`x^\sigma` 与反演式前的 $`x^{-\sigma}` 抵消。

{docstring integrable_mellinLogPullback}

{docstring truncatedMellinInverse_eq_fourier}

例如对 $`f(t)=\mathbf 1_{(1,2)}(t)`，有 $`F(s)=(2^s-1)/s`，其中 $`F(0)=\log 2`。在两端点 $`x=1,2`，截断反演的极限都是 $`1/2`，在 $`1<x<2` 时为一。

# 复值函数的 Dirichlet–Jordan 反演
%%%
tag := "complex-dirichlet-jordan-inversion"
file := "complex-dirichlet-jordan-inversion"
%%%

对称截断逆积分在每个有限截点都保持复线性。把实部、虚部分别代入实值反演定理，再将极限相加，就得到复值函数的反演。若 $`f` 绝对可积且只在 $`x` 附近有界变差，对称截断的极限仍是 $`(f(x-)+f(x+))/2`。

例如 $`f(t)=i\mathbf 1_{(0,1)}(t)`，在两个端点都会得到 $`i/2`。若另有 $`\widehat f\in L^1`，还可以直接对整条实轴积分，此时已有的单侧极限相等。

{docstring AnalyticNumberTheory.AnalyticTools.truncatedFourierInverse_smul}

{docstring AnalyticNumberTheory.AnalyticTools.truncatedFourierInverse_re_im}

{docstring AnalyticNumberTheory.AnalyticTools.complex_fourier_jordan_inversion}

{docstring AnalyticNumberTheory.AnalyticTools.tendsto_truncatedFourierInverse}

{docstring AnalyticNumberTheory.AnalyticTools.fourier_inverse_eq_midpoint}

# 竖线反演中的权重与绝对收敛
%%%
tag := "weights-in-vertical-inversion"
file := "weights-in-vertical-inversion"
%%%

写 $`s=\sigma+it`。沿固定竖线，Mellin 反演的权重满足 $`|x^{-s}|=x^{-\sigma}`，其中 $`x>0`。Bromwich 反演的权重满足 $`|e^{sx}|=e^{\sigma x}`。这两项都与高度 $`t` 无关。因此若 $`t\mapsto F(\sigma+it)` 绝对可积，积分上下限 $`-T,T` 就可以分别趋于 $`-\infty,+\infty`。

有时只知道原变换在 $`\sigma` 处绝对收敛。这保证带权的原函数可积，尚不能保证变换沿竖线可积。局部反演还会用到指数权重在紧区间上有界变差的性质。

{docstring AnalyticNumberTheory.AnalyticTools.boundedVariationOn_exp_mul}

{docstring AnalyticNumberTheory.AnalyticTools.tendsto_truncatedMellinInverse}

{docstring AnalyticNumberTheory.AnalyticTools.tendsto_truncatedBromwich}

# Mellin 变换的对数坐标与频率
%%%
tag := "mellin-logarithmic-coordinates-and-frequency"
file := "mellin-logarithmic-coordinates-and-frequency"
%%%

设 $`g_\sigma(u)=e^{-\sigma u}f(e^{-u})`。把 $`x=e^{-u}` 代入 Mellin 积分，则 $`\widehat g_\sigma(\xi)=\mathcal M f(\sigma+2\pi i\xi)`。所以高度 $`T` 对应的 Fourier 截点为 $`T/(2\pi)`。这一换算同时解释了竖线反演式里的因子 $`1/(2\pi)`。

{docstring AnalyticNumberTheory.AnalyticTools.fourier_mellinLogPullback}

# 对数坐标下的单侧极限
%%%
tag := "one-sided-limits-under-mellin-inversion"
file := "one-sided-limits-under-mellin-inversion"
%%%

映射 $`u\mapsto e^{-u}` 严格递减。记 $`u_0=-\log x`，那么 $`g_\sigma(u_0-)=x^\sigma f(x+)`，$`g_\sigma(u_0+)=x^\sigma f(x-)`。这两式对复值函数也成立。把截断 Fourier 反演用于 $`g_\sigma`，再乘 $`x^{-\sigma}`，恢复的正是 $`f` 两侧极限的平均值。若竖线上绝对可积，还能把截断极限写成完整的逆 Mellin 积分。

{docstring AnalyticNumberTheory.AnalyticTools.mellinLogPullback_tendsto_sides}

{docstring AnalyticNumberTheory.AnalyticTools.complex_mellin_jordan_inversion}

{docstring AnalyticNumberTheory.AnalyticTools.mellinInv_eq_midpoint}

# 用 Gamma 函数反演指数函数
%%%
tag := "recovering-the-exponential-from-gamma"
file := "recovering-the-exponential-from-gamma"
%%%

对 $`f(x)=e^{-x}`，Mellin 变换正是 $`\Gamma(s)`。每一条 $`\sigma>0` 的竖线上，$`\Gamma(\sigma+it)` 对 $`t` 绝对可积。由反演公式，对任意 $`x>0` 都有 $`e^{-x}=(2\pi)^{-1}\int_{\mathbb R}\Gamma(\sigma+it)x^{-\sigma-it}\,dt`。这条恒等式可将指数衰减的权重改写成便于移动积分路径的形式。

{docstring AnalyticNumberTheory.AnalyticTools.mellin_exp_neg}

{docstring AnalyticNumberTheory.AnalyticTools.verticalIntegrable_Gamma}

{docstring AnalyticNumberTheory.AnalyticTools.mellinInv_Gamma}

# 单边 Laplace 反演在原点的半权
%%%
tag := "the-half-weight-at-the-laplace-endpoint"
file := "the-half-weight-at-the-laplace-endpoint"
%%%

把复值函数 $`f` 乘以 $`e^{-\sigma t}`，再在 $`t\le0` 上补零。这个操作保持紧区间上的有界变差性质，原点允许发生跳跃。对它作对称 Fourier 反演后，乘回 $`e^{\sigma x}`，就得到 Bromwich 截断积分的极限。

在 $`x>0` 处，两侧都来自原函数，所得为 $`(f(x-)+f(x+))/2`。在原点，左侧来自补上的零，所以所得为 $`f(0+)/2`。这里仅要求 $`f` 在某个 $`[0,b]` 上有界变差，并且带权后在正半轴上绝对可积。

{docstring AnalyticNumberTheory.AnalyticTools.boundedVariationOn_laplaceDamped}

{docstring AnalyticNumberTheory.AnalyticTools.tendsto_laplaceDamped_of_pos}

{docstring AnalyticNumberTheory.AnalyticTools.truncatedBromwich_tendsto_damped_midpoint}

{docstring AnalyticNumberTheory.AnalyticTools.complex_laplace_jordan_inversion}

{docstring AnalyticNumberTheory.AnalyticTools.complex_laplace_jordan_inversion_zero}

{docstring AnalyticNumberTheory.AnalyticTools.bromwichIntegral_eq_midpoint}

{docstring AnalyticNumberTheory.AnalyticTools.bromwichIntegral_eq_half_rightLim}

# 跳跃为何妨碍竖线上的绝对收敛
%%%
tag := "jumps-and-absolute-integrability-on-vertical-lines"
file := "jumps-and-absolute-integrability-on-vertical-lines"
%%%

若正半轴上有一个真正的跳点，乘上处处非零的指数权重后，两侧极限仍然不同。Mellin 变换改用对数坐标后，左右顺序虽颠倒，跳跃仍存在。由 Fourier 变换的跳跃判别，这两种变换沿任何原积分绝对收敛的竖线，都不可能再对高度绝对可积。

单边 Laplace 变换还有端点限制。即使函数在正半轴处处连续，只要 $`f(0+)\ne0`，补零就会产生跳跃。例如常函数 $`1` 的变换为 $`1/s`，在 $`\sigma>0` 时原积分绝对收敛，而 $`\int_{\mathbb R}|\sigma+it|^{-1}\,dt` 发散。要在原点得到半权，必须保留截断取极限的含义。

{docstring AnalyticNumberTheory.AnalyticTools.not_integrable_mellin_of_jump}

{docstring AnalyticNumberTheory.AnalyticTools.not_integrable_laplace_of_jump}

{docstring AnalyticNumberTheory.AnalyticTools.not_integrable_laplace_of_right_limit_ne_zero}
