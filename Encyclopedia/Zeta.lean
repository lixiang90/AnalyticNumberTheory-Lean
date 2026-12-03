import AnalyticNumberTheory.RiemannZeta.RiemannSiegelCoefficientRegularity
import AnalyticNumberTheory.RiemannZeta.RiemannSiegelElementaryPhase
import AnalyticNumberTheory.RiemannZeta.RiemannSiegelFirstCorrection
import AnalyticNumberTheory.RiemannZeta.HurwitzFirstCorrection
import AnalyticNumberTheory.RiemannZeta.RiemannSiegelCorrection
import AnalyticNumberTheory.RiemannZeta.HurwitzBoundedHeight
import AnalyticNumberTheory.RiemannZeta.RiemannSiegelCosine
import AnalyticNumberTheory.RiemannZeta.RiemannUnbalancedApproximation
import AnalyticNumberTheory.RiemannZeta.RiemannSharpApproximation
import AnalyticNumberTheory.RiemannZeta.FunctionalEquation
import AnalyticNumberTheory.RiemannZeta.HurwitzBernoulliValues
import AnalyticNumberTheory.RiemannZeta.SmoothedDirichletSums
import AnalyticNumberTheory.RiemannZeta.XiThetaIntegral
import AnalyticNumberTheory.RiemannZeta.HurwitzMellinKernel
import AnalyticNumberTheory.RiemannZeta.HurwitzMellinEstimates
import AnalyticNumberTheory.RiemannZeta.HurwitzHankel
import AnalyticNumberTheory.RiemannZeta.HurwitzHankelContinuation
import AnalyticNumberTheory.RiemannZeta.HurwitzHankelValues
import AnalyticNumberTheory.RiemannZeta.HurwitzKernelResidues
import AnalyticNumberTheory.RiemannZeta.HurwitzKernelOuterCircles
import AnalyticNumberTheory.RiemannZeta.HurwitzLogPoles
import AnalyticNumberTheory.RiemannZeta.HurwitzOuterLimit
import AnalyticNumberTheory.RiemannZeta.HurwitzHankelResidueSum
import AnalyticNumberTheory.RiemannZeta.HurwitzResidueFourier
import AnalyticNumberTheory.RiemannZeta.HurwitzContourFunctionalEquation
import AnalyticNumberTheory.RiemannZeta.HurwitzCosineSeries
import AnalyticNumberTheory.RiemannZeta.HurwitzBernoulliRemainder
import AnalyticNumberTheory.RiemannZeta.HurwitzRealCutoff
import AnalyticNumberTheory.RiemannZeta.HurwitzEulerMaclaurin
import AnalyticNumberTheory.RiemannZeta.HurwitzEulerMaclaurinBounds
import AnalyticNumberTheory.RiemannZeta.RiemannEulerMaclaurin
import AnalyticNumberTheory.RiemannZeta.HurwitzBernoulliHead
import AnalyticNumberTheory.RiemannZeta.HurwitzBernoulliStrips
import AnalyticNumberTheory.RiemannZeta.HurwitzModeTruncation
import AnalyticNumberTheory.RiemannZeta.BernoulliFourierMellin
import AnalyticNumberTheory.RiemannZeta.HurwitzBernoulliFourierLimit
import AnalyticNumberTheory.RiemannZeta.PeriodicZetaFourier
import AnalyticNumberTheory.RiemannZeta.HurwitzDualFourierSeries
import AnalyticNumberTheory.RiemannZeta.HurwitzBernoulliFunctionalEquation
import AnalyticNumberTheory.RiemannZeta.PeriodicZetaConvergence
import AnalyticNumberTheory.RiemannZeta.PeriodicZetaReflection
import AnalyticNumberTheory.RiemannZeta.PeriodicZetaContinuation
import AnalyticNumberTheory.RiemannZeta.DampedHurwitzSummation
import AnalyticNumberTheory.RiemannZeta.HurwitzAbelCutoff
import AnalyticNumberTheory.RiemannZeta.LipschitzBoundaryValues
import AnalyticNumberTheory.RiemannZeta.HurwitzFourierUniqueness
import AnalyticNumberTheory.RiemannZeta.HurwitzLipschitzFunctionalEquation
import AnalyticNumberTheory.RiemannZeta.HurwitzRegularPart
import AnalyticNumberTheory.RiemannZeta.LipschitzBoundaryWeight
import AnalyticNumberTheory.RiemannZeta.LipschitzTaylorBounds
import AnalyticNumberTheory.RiemannZeta.LipschitzDiskContinuation
import AnalyticNumberTheory.RiemannZeta.HurwitzSubtractedKernel
import AnalyticNumberTheory.RiemannZeta.HurwitzCriticalMellin
import AnalyticNumberTheory.RiemannZeta.HurwitzExponentialMellin
import AnalyticNumberTheory.RiemannZeta.HurwitzPoleApproximants
import AnalyticNumberTheory.RiemannZeta.StieltjesCutoffs
import AnalyticNumberTheory.RiemannZeta.GeneralizedStieltjesConstants
import AnalyticNumberTheory.RiemannZeta.StieltjesSpecialValues
import AnalyticNumberTheory.RiemannZeta.StieltjesMellin
import AnalyticNumberTheory.RiemannZeta.HurwitzLerchFormula
import AnalyticNumberTheory.RiemannZeta.PeriodicZetaAtZero
import AnalyticNumberTheory.RiemannZeta.PeriodicZetaAtOne
import AnalyticNumberTheory.RiemannZeta.RationalZetaFourier
import AnalyticNumberTheory.RiemannZeta.RationalZetaCosineReflection
import AnalyticNumberTheory.RiemannZeta.HalfShiftZeta
import AnalyticNumberTheory.RiemannZeta.DyadicZetaZeros
import AnalyticNumberTheory.RiemannZeta.PeriodicZetaPolylog
import AnalyticNumberTheory.AnalyticTools.CotangentDerivativePolynomials
import AnalyticNumberTheory.AnalyticTools.CotangentDerivatives
import AnalyticNumberTheory.RiemannZeta.PeriodicZetaFrequency
import AnalyticNumberTheory.RiemannZeta.PeriodicZetaNegativeWeights
import AnalyticNumberTheory.RiemannZeta.XiRealSymmetry
import VersoManual

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open AnalyticNumberTheory.RiemannZeta

#doc (Manual) "黎曼与 Hurwitz ζ 函数的延拓和函数方程" =>
%%%
tag := "riemann-xi"
file := "riemann-xi"
%%%

{index}[Hurwitz ζ 函数]平移参数把普通的 ζ 级数推广到 $`\zeta(s,a)=\sum_{n\ge0}(n+a)^{-s}`。{ref "all-order-euler-maclaurin-for-hurwitz-zeta"}[Euler–Maclaurin 展开]给出实截点的余项，{ref "hurwitz-functional-equation-by-euler-maclaurin"}[周期 Bernoulli 函数的 Fourier 展开]把余项化为函数方程。{ref "hurwitz-functional-equation-by-residues"}[Hankel 围道]揭示正、负 Fourier 频率。对于黎曼 ζ 函数，{ref "riemann-xi-as-a-symmetric-theta-integral"}[theta 积分]直接给出完备化后的对称性。

{index}[黎曼 ξ 函数]将 $`\zeta(s)` 与 Gamma 因子配成整函数 $`\xi(s)` 后，函数方程成为关于 $`s\mapsto 1-s` 的对称关系。按本库的归一化，$`\xi(0)=\xi(1)=1/2`。

{docstring xi_one_sub}

取 $`s=1/2+it`，此时 $`1-s=\overline{s}`。再用 $`\xi(\overline{s})=\overline{\xi(s)}`，可知临界线上每一点的函数值都为实数。

{docstring xi_half_add_mul_I_im}

{index}[光滑函数方程]用高斯权 $`e^{w^2}` 作竖线积分，可以把 $`\xi(s)^k` 写成关于 $`s` 和 $`1-s` 的两项之和。具体地，令 $`I_c(s,k)` 为沿 $`w=c+it` 对 $`\xi(s+w)^k e^{w^2}/w` 关于 $`t` 的积分，其中 $`c>0`。向左移动积分线时，$`w=0` 的留数给出 $`\xi(s)^k`。因此 $`I_c(s,k)+I_c(1-s,k)=2\pi\,\xi(s)^k`。

{docstring xi_pow_gaussian_functional_equation}

在 $`0<\Re s<1` 内，把两条积分线上的 Dirichlet 级数逐项积分，得到 $`\zeta(s)` 的两个绝对收敛的加权和。对 $`\zeta(s)^2`，展开系数是正因子个数 $`d(n)`。每个权由独立的竖线积分给定，因而可继续估计截断误差。

{docstring riemannZeta_smoothed_functional_equation}

{docstring riemannZeta_sq_smoothed_functional_equation}

# 实轴上 ξ 的正性与中心偶次展开
%%%
tag := "positive-real-xi-and-even-taylor-series"
file := "positive-real-xi-and-even-taylor-series"
%%%

黎曼 ξ 函数取实参数时为实数，在整条实轴上无零点。由 $`\xi(0)=1/2` 和连续性可知 $`\xi(x)>0` 对每个实数 $`x` 成立。反射公式给出 $`\xi^{(n)}(s)=(-1)^n\xi^{(n)}(1-s)`，所以中心 $`s=1/2` 的奇阶导数全部为零。共轭对称性又保证偶阶 Taylor 系数为实数，这个偶次幂级数在整个复平面收敛。

{docstring AnalyticNumberTheory.RiemannZeta.iteratedDeriv_xi_conj}

{docstring AnalyticNumberTheory.RiemannZeta.iteratedDeriv_xi_ofReal_im}

{docstring AnalyticNumberTheory.RiemannZeta.xi_ofReal_re_pos}

{docstring AnalyticNumberTheory.RiemannZeta.iteratedDeriv_xi_reflection}

{docstring AnalyticNumberTheory.RiemannZeta.iteratedDeriv_xi_half_odd}

{docstring AnalyticNumberTheory.RiemannZeta.hasSum_xi_central_even}

# 黎曼 ξ 函数的对称 theta 积分
%%%
tag := "riemann-xi-as-a-symmetric-theta-integral"
file := "riemann-xi-as-a-symmetric-theta-integral"
%%%

写 $`\theta(t)=\sum_{n\in\mathbb Z}e^{-\pi n^2t}`。在高斯核的 Mellin 变换中，把 $`0<t<1` 上的积分用 Poisson 互反变到 $`t>1`，得到对所有复数 $`s` 成立的公式
$$`\xi(s)=\frac12+\frac{s(s-1)}4\int_1^\infty
\left(t^{s/2-1}+t^{(1-s)/2-1}\right)(\theta(t)-1)\,dt.`
积分绝对收敛。将 $`s` 换成 $`1-s` 只会交换两个幂次，因而直接得到函数方程。一般平移 $`a` 的公式把偶 Hurwitz ζ 的整函数部分写成两个上半段积分，其中一个含平移高斯核，另一个含 Fourier 相位。

{docstring AnalyticNumberTheory.RiemannZeta.thetaUpperIntegral}

{docstring AnalyticNumberTheory.RiemannZeta.integrable_thetaUpperIntegral}

{docstring AnalyticNumberTheory.RiemannZeta.completedHurwitzZetaEven₀_eq_theta_pair}

{docstring AnalyticNumberTheory.RiemannZeta.completedRiemannZeta₀_eq_theta_pair}

{docstring AnalyticNumberTheory.RiemannZeta.xi_eq_theta_integral}

{docstring AnalyticNumberTheory.RiemannZeta.xi_functional_equation_by_poisson}

# Bernoulli 余项的绝对收敛与反常收敛
%%%
tag := "absolute-and-improper-hurwitz-bernoulli-tails"
file := "absolute-and-improper-hurwitz-bernoulli-tails"
%%%

记 $`b_k(u)=B_k(\{u\})/k!`。在 $`x+a>0` 时，积分 $`\int_x^\infty b_k(u)(u+a)^{-s-k}\,du` 在 $`\Re s>1-k` 绝对收敛。对 $`k\ge1`，在有限区间上用 $`b_{k+1}` 分部积分，再让右端趋于无穷，所得极限 $`R_k(a,x,s)` 在更大的半平面 $`\Re s>-k` 全纯。这一极限保留了周期系数在各整周之间的抵消。

{docstring AnalyticNumberTheory.RiemannZeta.hurwitzBernoulliIntegrand}

{docstring AnalyticNumberTheory.RiemannZeta.hurwitzBernoulliTail_absolute}

{docstring AnalyticNumberTheory.RiemannZeta.integral_hurwitzBernoulliIntegrand_parts}

{docstring AnalyticNumberTheory.RiemannZeta.hurwitzBernoulliRemainder}

{docstring AnalyticNumberTheory.RiemannZeta.tendsto_hurwitzBernoulliRemainder}

{docstring AnalyticNumberTheory.RiemannZeta.differentiableAt_hurwitzBernoulliRemainder}

{docstring AnalyticNumberTheory.RiemannZeta.hurwitzBernoulliRemainder_eq_integral}

# Hurwitz ζ 在实截点的一阶展开
%%%
tag := "hurwitz-first-order-formula-at-a-real-cutoff"
file := "hurwitz-first-order-formula-at-a-real-cutoff"
%%%

取 $`0<a\le1,\ x\ge0`。在 $`\Re s>0,\ s\ne1`，从 $`\zeta(s,a)` 扣去 $`0\le n\le x` 的有限和，余下三项分别是 $`(x+a)^{1-s}/(s-1)`、$`b_1(x)(x+a)^{-s}` 和 $`-sR_1(a,x,s)`。当 $`x` 是整数时，端点包含在有限和内，此时 $`b_1(x)=-1/2`。

{docstring AnalyticNumberTheory.RiemannZeta.hurwitzZeta_eq_eulerMaclaurin_real_cutoff}

# Hurwitz ζ 的任意阶 Euler–Maclaurin 展开
%%%
tag := "all-order-euler-maclaurin-for-hurwitz-zeta"
file := "all-order-euler-maclaurin-for-hurwitz-zeta"
%%%

令 $`(s)_j=s(s+1)\cdots(s+j-1)`，并令 $`(s)_0=1`。保留 $`0\le n\le x` 的有限和以及积分项 $`(x+a)^{1-s}/(s-1)`，再加上 $`\sum_{j=0}^{k-1}(s)_j b_{j+1}(x)(x+a)^{-s-j}`，最后减去 $`(s)_k R_k(a,x,s)`，便得到 $`\zeta(s,a)`。公式对每个正整数 $`k` 及 $`\Re s>-k,\ s\ne1` 成立。每多保留一项，余项的全纯范围就向左扩展一个单位。

{docstring AnalyticNumberTheory.RiemannZeta.hurwitzEulerMaclaurinTerm}

{docstring AnalyticNumberTheory.RiemannZeta.hurwitzEulerMaclaurinExpansion}

{docstring AnalyticNumberTheory.RiemannZeta.hurwitzEulerMaclaurinExpansion_succ}

{docstring AnalyticNumberTheory.RiemannZeta.hurwitzZeta_eulerMaclaurin_all_orders}

# 各阶 Bernoulli 余项的显式上界
%%%
tag := "explicit-bounds-for-hurwitz-bernoulli-remainders"
file := "explicit-bounds-for-hurwitz-bernoulli-remainders"
%%%

写 $`\sigma=\Re s`，并取 $`|b_j(u)|\le M_j`。当 $`\sigma+k>1` 时，绝对积分给出 $`M_k(x+a)^{1-\sigma-k}/(\sigma+k-1)`。在整个 $`\sigma+k>0` 中，一次分部积分给出 $`|R_k|\le M_{k+1}(x+a)^{-\sigma-k}(1+|s+k|/(\sigma+k))`。用于 ζ 展开时，还须乘以 $`|(s)_k|`。

{docstring AnalyticNumberTheory.RiemannZeta.norm_hurwitzBernoulliTail_le}

{docstring AnalyticNumberTheory.RiemannZeta.norm_hurwitzBernoulliRemainder_le}

# 黎曼 ζ 在实截点的任意阶展开
%%%
tag := "all-order-euler-maclaurin-for-riemann-zeta"
file := "all-order-euler-maclaurin-for-riemann-zeta"
%%%

在 Hurwitz 公式中取 $`a=1`，将原截点换成 $`x-1`。有限和便是 $`\sum_{1\le n\le x}n^{-s}`。由 $`b_j(u-1)=b_j(u)`，各阶边界系数都取在 $`x`，余项也变为 $`\int_x^\infty b_k(u)u^{-s-k}\,du` 的反常极限。这给出每个实截点 $`x\ge1` 上的黎曼 ζ 公式。

{docstring AnalyticNumberTheory.RiemannZeta.hurwitzBernoulliRemainder_one}

{docstring AnalyticNumberTheory.RiemannZeta.riemannZeta_eulerMaclaurin_all_orders}

# 零端点的 Bernoulli 积分
%%%
tag := "bernoulli-integrals-at-the-zero-endpoint"
file := "bernoulli-integrals-at-the-zero-endpoint"
%%%

截断点移到第一个正格点 $`a` 时，左侧补上的一段为 $`J_k=\int_0^a b_k(t-a)t^{-s-k}\,dt`。周期 Bernoulli 函数有界，所以在 $`\Re s+k<1` 时这段积分绝对收敛。若进一步有 $`\Re s+k<0`，分部积分在零点的边界项消失，在右端留下 $`b_{k+1}(0)a^{-s-k}`，并把积分阶数提高一阶。

{docstring AnalyticNumberTheory.RiemannZeta.hurwitzBernoulliHead}

{docstring AnalyticNumberTheory.RiemannZeta.intervalIntegrable_hurwitzBernoulliHead}

{docstring AnalyticNumberTheory.RiemannZeta.hurwitzBernoulliHead_parts}

# 左半平面条带上的单一 Bernoulli 积分
%%%
tag := "hurwitz-zeta-as-one-bernoulli-integral-per-strip"
file := "hurwitz-zeta-as-one-bernoulli-integral-per-strip"
%%%

在每条开带 $`-k<\Re s<1-k` 内，把零端点的一段和无穷远的余项拼接起来，Euler–Maclaurin 展开的各个端点项恰好抵消。对 $`0<a\le1` 得到 $`\zeta(s,a)=-(s)_k\lim_{Y\to\infty}\int_0^Y b_k(t-a)t^{-s-k}\,dt`。零点处绝对可积，无穷端按普通的截断极限取值。取 $`k=2` 时，因子变成 $`-s(s+1)`，连续的周期函数 $`b_2` 可以再展开为 Fourier 级数。

{docstring AnalyticNumberTheory.RiemannZeta.hurwitzZeta_eq_bernoulli_strip}

{docstring AnalyticNumberTheory.RiemannZeta.tendsto_hurwitzZeta_bernoulliIntegral}

{docstring AnalyticNumberTheory.RiemannZeta.tendsto_hurwitzZeta_secondBernoulliIntegral}

# 指数阻尼 Hurwitz 和的端点与余项
%%%
tag := "endpoint-corrections-for-the-damped-hurwitz-sum"
file := "endpoint-corrections-for-the-damped-hurwitz-sum"
%%%

把半直线求和公式应用于 $`f(t)=e^{-\varepsilon(t+a)}(t+a)^{s-1}`，其中 $`a>0`。完整的 Gamma 积分为 $`\Gamma(s)\varepsilon^{-s}`。两者的差由 $`(0,a]` 上的积分、在 $`a` 处的两个端点值及二阶 Bernoulli 积分给出。若 $`0<\Re s<2`，则这些修正在 $`\varepsilon=0` 处右连续。

{docstring AnalyticNumberTheory.RiemannZeta.hurwitzAbelCorrection}

{docstring AnalyticNumberTheory.RiemannZeta.dampedHurwitz_sub_gamma}

{docstring AnalyticNumberTheory.RiemannZeta.tendsto_hurwitzAbelCorrection}

# Hurwitz ζ 作为指数截断和的有限部分
%%%
tag := "hurwitz-zeta-as-a-finite-part-of-exponential-damping"
file := "hurwitz-zeta-as-a-finite-part-of-exponential-damping"
%%%

设 $`0<a\le1` 且 $`0<\Re s<2`。去除 Gamma 主项后有
$`\displaystyle\lim_{\varepsilon\downarrow0}\left(\sum_{n=0}^\infty (n+a)^{s-1}e^{-\varepsilon(n+a)}-\Gamma(s)\varepsilon^{-s}\right)=\zeta(1-s,a)`。
证明将零阻尼的二阶 Bernoulli 余项与 Hurwitz 函数在截点零处的展开逐项对齐。取 $`s=1` 时同样得到有限值 $`\zeta(0,a)`。

{docstring AnalyticNumberTheory.RiemannZeta.hurwitzAbelCorrection_zero}

{docstring AnalyticNumberTheory.RiemannZeta.tendsto_dampedHurwitz_sub_gamma}

# Lipschitz 格点和在原点的两个 Fourier 相位
%%%
tag := "two-fourier-phases-of-the-lipschitz-boundary-value"
file := "two-fourier-phases-of-the-lipschitz-boundary-value"
%%%

在 $`\Re s>1` 上除去零项后，格点和可取 $`z=0`。正、负整数上的主值复幂分别带来 $`e^{-\pi is/2}` 与 $`e^{\pi is/2}`。因此边界值为 $`e^{-\pi is/2}F(a,s)+e^{\pi is/2}F(-a,s)`，其中 $`F(a,s)=\sum_{n\ge1}e^{2\pi ian}n^{-s}`。沿正实轴靠近零时，原格点和减去 $`z^{-s}` 也趋于这一值。

{docstring AnalyticNumberTheory.RiemannZeta.lipschitzRegularPart_zero}

{docstring AnalyticNumberTheory.RiemannZeta.tendsto_lipschitz_row_sub_singular}

# 归一化 Hurwitz 函数方程的唯一延拓
%%%
tag := "uniqueness-of-the-normalized-hurwitz-fourier-identity"
file := "uniqueness-of-the-normalized-hurwitz-fourier-identity"
%%%

去掉 Gamma 因子后，$`\zeta(1-s,a)/\Gamma(s)` 与 Fourier 表达式在共同的开连通域上全纯。参数空间只需去掉 $`s=0`，整平移时再去掉 $`s=1`。因此在任一点的邻域中建立的等式，足以确定整个域上的等式。Euler–Maclaurin 和 Lipschitz 求和两种证明可以共用这一步。

{docstring AnalyticNumberTheory.RiemannZeta.hurwitzZeta_div_gamma_of_fourier_germ}

# 由 Lipschitz 求和得到 Hurwitz 函数方程
%%%
tag := "hurwitz-functional-equation-from-lipschitz-summation"
file := "hurwitz-functional-equation-from-lipschitz-summation"
%%%

在 $`1<\Re s<2` 上，取 $`\varepsilon=2\pi x`，令平移 Lipschitz 公式中的 $`x\downarrow0`。格点侧去掉的 $`x^{-s}` 恰好是阻尼和侧的 Gamma 主项乘以 $`(2\pi)^s/\Gamma(s)`。比较两边的有限部分给出 Hurwitz 函数方程。经唯一延拓可得一般权的反射公式，取 $`a=1` 则得到含 $`\cos(\pi s/2)` 的黎曼函数方程。

{docstring AnalyticNumberTheory.RiemannZeta.hurwitzZeta_div_gamma_lipschitz_strip}

{docstring AnalyticNumberTheory.RiemannZeta.hurwitzZeta_div_gamma_of_lipschitz}

{docstring AnalyticNumberTheory.RiemannZeta.hurwitzZeta_one_sub_of_lipschitz}

{docstring AnalyticNumberTheory.RiemannZeta.riemannZeta_one_sub_of_lipschitz}

# 扣除 Hurwitz ζ 的简单极点
%%%
tag := "entire-regular-part-of-hurwitz-zeta"
file := "entire-regular-part-of-hurwitz-zeta"
%%%

所有平移的 Hurwitz ζ 函数在 $`s=1` 的留数均为一。利用 $`\zeta(s,a)-\zeta(s,1)` 的整性，可以定义 $`\zeta(s,a)-1/(s-1)` 的整函数延拓。该函数在 $`s=1` 的值由去心极限给出，在整平移时退化为黎曼 ζ 的正则部分。

{docstring AnalyticNumberTheory.RiemannZeta.hurwitzZetaRegularPart}

{docstring AnalyticNumberTheory.RiemannZeta.differentiable_hurwitzZetaRegularPart}

{docstring AnalyticNumberTheory.RiemannZeta.hurwitzZeta_eq_pole_add_regularPart}

{docstring AnalyticNumberTheory.RiemannZeta.hurwitzZetaRegularPart_zero}

{docstring AnalyticNumberTheory.RiemannZeta.tendsto_hurwitzZeta_minus_pole}

# 消去极点的有限 Dirichlet 和
%%%
tag := "finite-approximants-to-pole-cancelled-hurwitz-zeta"
file := "finite-approximants-to-pole-cancelled-hurwitz-zeta"
%%%

写 $`x=N+a`，用整函数 $`H_N(s)=(s-1)\sum_{n=0}^N(n+a)^{-s}+x^{1-s}` 逼近 $`H(s)=(s-1)\zeta(s,a)` 在极点的全纯补全。若 $`\sigma=\Re s>0`，误差至多为 $`|s-1|(1/2+|s|/(2\sigma))x^{-\sigma}`。因此只要将 $`\sigma` 与零隔开并限制 $`|s|`，有限和连同极点处的值就一致趋于 $`H`。

{docstring AnalyticNumberTheory.RiemannZeta.hurwitzPoleApproximant}

{docstring AnalyticNumberTheory.RiemannZeta.hurwitzPoleCancelled}

{docstring AnalyticNumberTheory.RiemannZeta.differentiable_hurwitzPoleApproximant}

{docstring AnalyticNumberTheory.RiemannZeta.norm_hurwitzPoleApproximant_sub_le}

{docstring AnalyticNumberTheory.RiemannZeta.tendstoUniformlyOn_hurwitzPoleApproximant}

# 对数加权的调和截断和
%%%
tag := "logarithmically-weighted-harmonic-cutoffs"
file := "logarithmically-weighted-harmonic-cutoffs"
%%%

对非负整数 $`m`，从 $`\sum_{n=0}^N\log^m(n+a)/(n+a)` 减去 $`\log^{m+1}(N+a)/(m+1)`，记所得实数为 $`C_{m,N}(a)`。它精确给出有限逼近函数在一处的导数 $`H_N^{(m+1)}(1)=(m+1)(-1)^m C_{m,N}(a)`。同一阶导数对极限函数则等于正则部分 $`R_a` 的 $`m` 阶导数乘以 $`m+1`。

{docstring AnalyticNumberTheory.RiemannZeta.stieltjesCutoff}

{docstring AnalyticNumberTheory.RiemannZeta.iteratedDeriv_hurwitzPoleApproximant_one}

{docstring AnalyticNumberTheory.RiemannZeta.iteratedDeriv_hurwitzPoleCancelled_one}

# 广义 Stieltjes 常数与全局 Laurent 展开
%%%
tag := "generalized-stieltjes-constants-and-laurent-expansion"
file := "generalized-stieltjes-constants-and-laurent-expansion"
%%%

对 $`0<a\le1`，实截断和 $`C_{m,N}(a)` 在 $`N\to\infty` 时趋于广义 Stieltjes 常数 $`\gamma_m(a)`。局部一致收敛允许逐阶取导数，由此识别 $`R_a^{(m)}(1)=(-1)^m\gamma_m(a)`。正则部分是整函数，因此 $`\zeta(s,a)=1/(s-1)+\sum_{m\ge0}(-1)^m\gamma_m(a)(s-1)^m/m!` 对每个 $`s\ne1` 成立。

{docstring AnalyticNumberTheory.RiemannZeta.generalizedStieltjesConstant}

{docstring AnalyticNumberTheory.RiemannZeta.tendsto_stieltjesCutoff}

{docstring AnalyticNumberTheory.RiemannZeta.ofReal_generalizedStieltjesConstant}

{docstring AnalyticNumberTheory.RiemannZeta.hasSum_hurwitzStieltjesExpansion}

{docstring AnalyticNumberTheory.RiemannZeta.hurwitzZeta_laurent_stieltjes}

# Stieltjes 常数的阶乘和及余切反射
%%%
tag := "factorial-sum-and-reflection-of-stieltjes-constants"
file := "factorial-sum-and-reflection-of-stieltjes-constants"
%%%

在展开式中取 $`s=0`，结合 $`\zeta(0,a)=1/2-a`，得到 $`\sum_{m\ge0}\gamma_m(a)/m!=3/2-a`。对数阶数为零时，移位调和和的余项估计给出 $`\gamma_0(a)=-\psi(a)`，其中 $`\psi=\Gamma'/\Gamma`。特别地，$`\gamma_0(1)` 是 Euler 常数。对 $`0<a<1`，digamma 的反射公式给出 $`\gamma_0(a)-\gamma_0(1-a)=\pi\cot(\pi a)`。

{docstring AnalyticNumberTheory.RiemannZeta.hasSum_generalizedStieltjes_div_factorial}

{docstring AnalyticNumberTheory.RiemannZeta.generalizedStieltjesConstant_unshifted_zero}

{docstring AnalyticNumberTheory.RiemannZeta.generalizedStieltjesConstant_zero_eq_neg_digamma}

{docstring AnalyticNumberTheory.RiemannZeta.generalizedStieltjesConstant_zero_reflection}

# Hurwitz 常数项与 digamma 的实积分
%%%
tag := "real-integrals-for-the-hurwitz-constant-and-digamma"
file := "real-integrals-for-the-hurwitz-constant-and-digamma"
%%%

在指数扣除的 Mellin 公式中取 $`s=1`，得 $`\gamma_0(a)=\int_0^\infty \big(e^{-at}/(1-e^{-t})-e^{-t}/t\big)\,dt`。两项在零附近各有奇性，差却绝对可积。结合 $`\psi(a)=-\gamma_0(a)`，交换两项的次序便得到实 digamma 函数的积分表达式。

{docstring AnalyticNumberTheory.RiemannZeta.generalizedStieltjesConstant_zero_integral}

{docstring AnalyticNumberTheory.RiemannZeta.realDigamma_eq_exponential_integral}

# Lerch 公式与 Hurwitz ζ 在原点的导数
%%%
tag := "lerch-formula-for-the-hurwitz-derivative-at-zero"
file := "lerch-formula-for-the-hurwitz-derivative-at-zero"
%%%

对 $`0<a\le1`，有 $`\partial_s\zeta(0,a)=\log\Gamma(a)-\tfrac12\log(2\pi)`。在截断点零取一阶 Euler–Maclaurin 展开，积分余项在 $`s=0` 恰好等于对数 Gamma 的 Stirling 余项的相反数。因此对权求一次导数，便能用含同一余项的 Stirling 公式识别结果。取 $`a=1` 得 $`\zeta'(0)=-\tfrac12\log(2\pi)`。

{docstring AnalyticNumberTheory.RiemannZeta.hurwitzBernoulliRemainder_zero_eq_neg_stirling}

{docstring AnalyticNumberTheory.RiemannZeta.hasDerivAt_hurwitzZeta_zero_lerch}

{docstring AnalyticNumberTheory.RiemannZeta.deriv_riemannZeta_zero_of_lerch}

# 周期 ζ 是单位圆上的多重对数
%%%
tag := "periodic-zeta-as-polylogarithm"
file := "periodic-zeta-as-polylogarithm"
%%%

对每个非整数实频率 $`a`，点 $`e(a)=e^{2\pi i a}` 位于多重对数的割平面中。绝对收敛半平面上的 Mellin 公式与权变量的解析延拓合起来给出 $`F(s,a)=\operatorname{Li}_s(e(a))`。由此得到 $`F(1,a)=-\log(1-e(a))`、$`F(0,a)=e(a)/(1-e(a))`，以及实频率导数 $`\partial_a F(s,a)=2\pi i F(s-1,a)`。

{docstring AnalyticNumberTheory.RiemannZeta.additivePhase_mem_polylogSlitPlane}

{docstring AnalyticNumberTheory.RiemannZeta.expZeta_eq_polylogContinuation}

{docstring AnalyticNumberTheory.RiemannZeta.expZeta_one_eq_neg_log}

{docstring AnalyticNumberTheory.RiemannZeta.expZeta_zero_eq_geometric}

{docstring AnalyticNumberTheory.RiemannZeta.hasDerivAt_expZeta_frequency}

# 余切导数多项式的系数
%%%
tag := "cotangent-derivative-polynomials"
file := "cotangent-derivative-polynomials"
%%%

令 $`P_0(X)=X`，并递推定义 $`P_{n+1}(X)=(1+X^2)P_n'(X)`。所有系数都是自然数。若 $`a_{n,k}=[X^k]P_n(X)`，则 $`a_{n+1,0}=a_{n,1}`，正次数的系数满足 $`a_{n+1,k}=(k+1)a_{n,k+1}+(k-1)a_{n,k-1}`。由递推可知 $`P_n` 恰有 $`n+1` 次，首项系数为 $`n!`。

{docstring AnalyticNumberTheory.AnalyticTools.cotDerivativePolynomial}

{docstring AnalyticNumberTheory.AnalyticTools.cotDerivativePolynomial_coeff_zero}

{docstring AnalyticNumberTheory.AnalyticTools.cotDerivativePolynomial_coeff_succ}

{docstring AnalyticNumberTheory.AnalyticTools.cotDerivativePolynomial_coeff_eq_zero}

{docstring AnalyticNumberTheory.AnalyticTools.cotDerivativePolynomial_top_coeff}

{docstring AnalyticNumberTheory.AnalyticTools.cotDerivativePolynomial_natDegree}

{docstring AnalyticNumberTheory.AnalyticTools.cotDerivativePolynomial_first_four}

# 余切的任意阶实导数
%%%
tag := "higher-derivatives-of-cotangent"
file := "higher-derivatives-of-cotangent"
%%%

在 $`\sin(ux)\ne0` 处，链式法则给出 $`\frac{d}{dx}\cot(ux)=-u(1+\cot^2(ux))`。反复求导便得到 $`\frac{d^n}{dx^n}\cot(ux)=(-u)^nP_n(\cot(ux))`。同一个等式可经过连续实线性映射，例如将实值函数嵌入复数后再按实变量求导。

{docstring AnalyticNumberTheory.AnalyticTools.hasDerivAt_cot_mul}

{docstring AnalyticNumberTheory.AnalyticTools.hasDerivAt_aeval_cotDerivativePolynomial}

{docstring AnalyticNumberTheory.AnalyticTools.iteratedDeriv_cot_mul_linear}

{docstring AnalyticNumberTheory.AnalyticTools.iteratedDeriv_cot_mul}

# 高阶频率导数与周期 ζ 的降权
%%%
tag := "higher-frequency-derivatives-of-periodic-zeta"
file := "higher-frequency-derivatives-of-periodic-zeta"
%%%

设实数 $`a\notin\mathbb Z`。将 $`F(0,a)=e(a)/(1-e(a))` 写成三角函数，得到 $`F(0,a)=(-1+i\cot(\pi a))/2`。在 $`a` 的邻域里反复使用一阶频率公式，得到 $`\partial_a^nF(s,a)=(2\pi i)^n F(s-n,a)`。令 $`s=0`，每个负整数权都可写成余切的相应阶导数。

{docstring AnalyticNumberTheory.RiemannZeta.expZeta_zero_eq_cotangent}

{docstring AnalyticNumberTheory.RiemannZeta.iteratedDeriv_expZeta_frequency}

{docstring AnalyticNumberTheory.RiemannZeta.expZeta_neg_nat_eq_iteratedDeriv_cotangent}

# 周期 ζ 在负整数处的余切多项式
%%%
tag := "periodic-zeta-at-negative-integers"
file := "periodic-zeta-at-negative-integers"
%%%

令 $`x=\cot(\pi a)`，其中 $`a\notin\mathbb Z`。对 $`n\ge1` 有 $`F(-n,a)=(i/2)^{n+1}P_n(x)`。前四个值依次为 $`-(1+x^2)/4`、$`-i(x+x^3)/4`、$`(1+4x^2+3x^4)/8` 和 $`i(2x+5x^3+3x^5)/4`。有限系数和的上界 $`n+1` 来自多项式的精确次数。

{docstring AnalyticNumberTheory.RiemannZeta.expZeta_neg_nat_eq_cotDerivativePolynomial}

{docstring AnalyticNumberTheory.RiemannZeta.expZeta_neg_nat_eq_cotangent_sum}

{docstring AnalyticNumberTheory.RiemannZeta.expZeta_first_four_negative_weights}

# 周期 ζ 在零处的余切公式
%%%
tag := "cotangent-value-of-periodic-zeta-at-zero"
file := "cotangent-value-of-periodic-zeta-at-zero"
%%%

记 $`F(s,a)` 为加性频率 $`a` 的周期 ζ 函数。在反射公式右侧，两项 Hurwitz 函数在 $`s=1` 的留数互相抵消。对相位之和取差商，得到 $`2\pi F(0,a)=-\pi+i(\gamma_0(a)-\gamma_0(-a))`。若 $`0<a<1`，代入常数项的互补移位反射式，就得到 $`F(0,a)=(-1+i\cot(\pi a))/2`。

{docstring AnalyticNumberTheory.RiemannZeta.expZeta_zero_of_stieltjes}

{docstring AnalyticNumberTheory.RiemannZeta.expZeta_at_zero_cotangent}

# 周期 ζ 在一处的对数正弦公式
%%%
tag := "log-sine-value-of-periodic-zeta-at-one"
file := "log-sine-value-of-periodic-zeta-at-one"
%%%

对 $`0<a<1`，有 $`F(1,a)=-\log 2-\log(\sin\pi a)+i\pi(1/2-a)`。将除以 $`\Gamma(s)` 的反射方程在 $`s=0` 求导，左边留下 $`F(1,a)`，右边的实数部分来自一对互补移位的 Hurwitz 导数。Lerch 公式和 Gamma 反射公式将它们化为对数正弦，两个相位的导数给出虚部。

{docstring AnalyticNumberTheory.RiemannZeta.expZeta_one_of_hurwitz_derivatives}

{docstring AnalyticNumberTheory.RiemannZeta.expZeta_at_one_log_sine}

# 有理移位 ζ 值的有限 Fourier 反演
%%%
tag := "finite-fourier-inversion-for-rational-zeta-values"
file := "finite-fourier-inversion-for-rational-zeta-values"
%%%

模 $`q` 的全部剩余类组成有限 Fourier 变换的一组指标。写 $`e(x)=\exp(2\pi i x)`，则 $`F(s,r/q)=q^{-s}\sum_{j\bmod q}e(rj/q)\zeta(s,j/q)`。在 $`s\ne1` 时，反演给出 $`\zeta(s,r/q)=q^{s-1}\sum_{j\bmod q} e(-rj/q)F(s,j/q)`。剩余类零表示圆群上的整数移位，对应普通 Riemann ζ。

{docstring AnalyticNumberTheory.RiemannZeta.expZeta_rational_fourier}

{docstring AnalyticNumberTheory.RiemannZeta.hurwitzZeta_rational_fourier}

# 有理移位 ζ 向量的余弦反射公式
%%%
tag := "finite-cosine-reflection-of-rational-zeta-values"
file := "finite-cosine-reflection-of-rational-zeta-values"
%%%

将有限 Fourier 反演代入函数方程，合并两个相位，所得矩阵元素为 $`\cos(\pi s/2-2\pi rj/q)`。这个矩阵把权 $`s` 的 Hurwitz 值向量变为权 $`1-s` 的向量，外部因子为 $`2\Gamma(s)(2\pi)^{-s}q^{-s}`。对周期 ζ 值向量使用同一矩阵时，最后一项变为 $`q^{s-1}`。定理适用于模 $`q` 的每个剩余类，权取在 $`s=1,0,-1,\ldots` 以外。

{docstring AnalyticNumberTheory.RiemannZeta.rationalZetaCosineSum}

{docstring AnalyticNumberTheory.RiemannZeta.hurwitzZeta_rational_cosine_reflection}

{docstring AnalyticNumberTheory.RiemannZeta.expZeta_rational_cosine_reflection}

# 半移位 ζ 函数与交错级数
%%%
tag := "half-shifted-zeta-and-the-alternating-series"
file := "half-shifted-zeta-and-the-alternating-series"
%%%

模二的变换只有两项，因此 $`\zeta(s,1/2)=(2^s-1)\zeta(s)`，而 $`F(s,1/2)=(2^{1-s}-1)\zeta(s)`，两式均取 $`s\ne1`。加性相位在首项为负一。取其相反数，便得到从正一开始的交错级数 $`\sum_{n\ge1}(-1)^{n-1}n^{-s}`。它在整个 $`\Re s>0` 按正整数顺序收敛到 $`-F(s,1/2)`，包括实点一。

{docstring AnalyticNumberTheory.RiemannZeta.hurwitzZeta_half_eq_riemann}

{docstring AnalyticNumberTheory.RiemannZeta.expZeta_half_eq_riemann}

{docstring AnalyticNumberTheory.RiemannZeta.tendsto_alternatingDirichlet}

# 两条垂直直线上的显式零点列
%%%
tag := "dyadic-zeros-on-two-vertical-lines"
file := "dyadic-zeros-on-two-vertical-lines"
%%%

置 $`w_k=2\pi i k/\log 2`。整数 $`k` 给出互异的纯虚数，均满足 $`2^{w_k}=1`。半移位 Hurwitz ζ 在每个 $`w_k` 为零。对 $`k\ne0`，交错 Dirichlet 级数在 $`1+w_k` 的自然部分和趋于零。由此分别得到 $`\Re s=0` 与 $`\Re s=1` 上无穷多个不同的零点。

{docstring AnalyticNumberTheory.RiemannZeta.dyadicImaginaryPeriod}

{docstring AnalyticNumberTheory.RiemannZeta.dyadicImaginaryPeriod_properties}

{docstring AnalyticNumberTheory.RiemannZeta.injective_dyadicImaginaryPeriod}

{docstring AnalyticNumberTheory.RiemannZeta.hurwitzZeta_half_dyadic_zero}

{docstring AnalyticNumberTheory.RiemannZeta.alternatingDirichlet_dyadic_zero}

{docstring AnalyticNumberTheory.RiemannZeta.infinite_hurwitzZeta_half_zeros}

{docstring AnalyticNumberTheory.RiemannZeta.infinite_alternatingDirichlet_line_one}

# 格点和的边界值在所有权上的延拓
%%%
tag := "interpolating-the-lipschitz-boundary-at-all-weights"
file := "interpolating-the-lipschitz-boundary-at-all-weights"
%%%

当 $`s\ne0` 时，边界值等于 $`(2\pi)^s\zeta(1-s,a)/\Gamma(s)`。将 Hurwitz 的极点与 Gamma 的递推式合并，得到关于权的整函数，包括可去点处的值 $`G(0,0,a)=-1`。另一项可直接读出的值为 $`G(1,0,a)=2\pi(1/2-a)`，这里 $`0<a\le1`。

{docstring AnalyticNumberTheory.RiemannZeta.lipschitzBoundaryWeight}

{docstring AnalyticNumberTheory.RiemannZeta.differentiable_lipschitzBoundaryWeight}

{docstring AnalyticNumberTheory.RiemannZeta.lipschitzBoundaryWeight_eq_hurwitz}

{docstring AnalyticNumberTheory.RiemannZeta.lipschitzBoundaryWeight_zero}

{docstring AnalyticNumberTheory.RiemannZeta.lipschitzBoundaryWeight_one}

{docstring AnalyticNumberTheory.RiemannZeta.lipschitzBoundaryWeight_eq_regularPart}

# 格点 Taylor 系数的一致上界
%%%
tag := "uniform-majorants-for-the-lipschitz-taylor-coefficients"
file := "uniform-majorants-for-the-lipschitz-taylor-coefficients"
%%%

当 $`|s|\le M+1` 时，$`|(s)_k/k!|\le\binom{k+M}{M}`。对有界权集，边界值 $`G(s+k,0,a)` 也有与 $`k` 无关的上界。因此在每个 $`|z|\le r<1` 上，全部 Taylor 项可由 $`C\binom{k+M}{M}r^k` 控制，便于在两种变量中分别取极限和求导。

{docstring AnalyticNumberTheory.RiemannZeta.norm_ascPochhammer_div_factorial_le_choose}

{docstring AnalyticNumberTheory.RiemannZeta.exists_bound_lipschitzBoundaryWeight_shifts}

{docstring AnalyticNumberTheory.RiemannZeta.lipschitzTaylorCoefficient}

{docstring AnalyticNumberTheory.RiemannZeta.lipschitzTaylor_uniform_majorant}

# 任意权下从右半平面趋近格点边界
%%%
tag := "boundary-limit-of-the-lipschitz-sum-at-every-weight"
file := "boundary-limit-of-the-lipschitz-sum-at-every-weight"
%%%

将已经延拓的系数代入 Taylor 级数，可在 $`|z|<1` 定义所有复权的格点和。固定 $`z` 时它是 $`s` 的整函数，固定 $`s` 时它关于 $`z` 全纯。在圆盘与右半平面的交集中，权变量的恒等定理把它与指数阻尼的表达式联系起来。因此从右半平面内沿任意方向令 $`z\to0`，都得到同一个边界值。

{docstring AnalyticNumberTheory.RiemannZeta.lipschitzDiskContinuation}

{docstring AnalyticNumberTheory.RiemannZeta.differentiable_lipschitzDiskContinuation_weight}

{docstring AnalyticNumberTheory.RiemannZeta.analyticAt_lipschitzDiskContinuation}

{docstring AnalyticNumberTheory.RiemannZeta.lipschitzDiskContinuation_eq_regularPart}

{docstring AnalyticNumberTheory.RiemannZeta.lipschitzDiskContinuation_eq_weight}

{docstring AnalyticNumberTheory.RiemannZeta.lipschitzDiskContinuation_zero}

{docstring AnalyticNumberTheory.RiemannZeta.tendsto_lipschitzWeightContinuation_zero}

# 截断 Fourier–Mellin 积分的误差
%%%
tag := "truncation-error-for-fourier-mellin-modes"
file := "truncation-error-for-fourier-mellin-modes"
%%%

对 $`0<\sigma=\Re s<1` 和 $`\omega\ne0`，积分 $`\int_0^X e^{i\omega t}t^{-s}\,dt` 随 $`X\to\infty` 趋于 $`(-i\omega)^{s-1}\Gamma(1-s)`，复幂取主支。在 $`X>0` 处分部积分一次，截断误差至多为 $`X^{-\sigma}(1+|s|/\sigma)/|\omega|`。这一估计同时适用于正、负频率。

{docstring AnalyticNumberTheory.RiemannZeta.norm_hurwitzTail_le_of_parts}

{docstring AnalyticNumberTheory.RiemannZeta.tendsto_hurwitzTail_zero}

{docstring AnalyticNumberTheory.RiemannZeta.tendsto_hurwitzMode_halfLine}

# 二阶 Bernoulli 函数的逐项积分
%%%
tag := "termwise-integration-of-the-second-bernoulli-fourier-series"
file := "termwise-integration-of-the-second-bernoulli-fourier-series"
%%%

在 $`b_2(t-a)` 的 Fourier 展开中，每对频率 $`\pm2\pi n` 的两个系数都带有实权 $`1/(4\pi^2 n^2)`，平移 $`a` 则给出模为一的相位。在有限区间 $`[0,X]` 上，乘上 $`t^{-s}` 后，只要 $`\Re s<1` 便可逐项积分。证明把可求和的频率权与零点附近可积的实幂相乘，得到共同控制函数。

{docstring AnalyticNumberTheory.RiemannZeta.bernoulliFourierWeight}

{docstring AnalyticNumberTheory.RiemannZeta.bernoulliFourierWeight_pos}

{docstring AnalyticNumberTheory.RiemannZeta.summable_bernoulliFourierWeight}

{docstring AnalyticNumberTheory.RiemannZeta.hasSum_bernoulliFourierMode}

{docstring AnalyticNumberTheory.RiemannZeta.hasSum_integral_bernoulliFourierMode}

# 从有限上限到 Bernoulli 积分的 Fourier 展开
%%%
tag := "fourier-expansion-of-the-improper-bernoulli-integral"
file := "fourier-expansion-of-the-improper-bernoulli-integral"
%%%

先在有限区间积完每一对频率，再令积分上限趋于无穷。逐频误差有可求和的上界，所有误差之和因而趋于零。代入 $`-2<\Re s<-1` 上的单一 Bernoulli 积分，便把 $`\zeta(s,a)` 写成两列 Fourier–Mellin 变换的和。

{docstring AnalyticNumberTheory.RiemannZeta.tendsto_bernoulliFourierMellin}

{docstring AnalyticNumberTheory.RiemannZeta.hurwitzZeta_eq_bernoulliFourierMellin}

# 周期 ζ 在右半平面的自然顺序级数
%%%
tag := "ordered-periodic-zeta-series-on-the-right-half-plane"
file := "ordered-periodic-zeta-series-on-the-right-half-plane"
%%%

非整数平移 $`a` 给出 $`q=e^{2\pi ia}\ne1`。函数 $`F(a,s)` 在整个右半平面都是有限和 $`\sum_{n=1}^N q^n/n^s` 的局部一致极限。在 $`0<\Re s\le1`，自然顺序尤其重要。保留前 $`N` 项的误差至多为 $`2|s|(N+1)^{-\Re s}/(|e^{2\pi ia}-1|\Re s)`，这个界也显示了平移趋近整数时的一致性损失。

{docstring AnalyticNumberTheory.RiemannZeta.periodicZeta_partialSum}

{docstring AnalyticNumberTheory.RiemannZeta.dirichletSum_eq_expZeta}

{docstring AnalyticNumberTheory.RiemannZeta.tendstoLocallyUniformlyOn_periodicZeta}

{docstring AnalyticNumberTheory.RiemannZeta.norm_expZeta_sub_partialSum_le}

# 函数方程中成对的周期 ζ 函数
%%%
tag := "periodic-zeta-combination-in-the-hurwitz-equation"
file := "periodic-zeta-combination-in-the-hurwitz-equation"
%%%

记 $`F(a,v)=\sum_{n\ge1}e^{2\pi ina}n^{-v}`，先取 $`\Re v>1`。Hurwitz 函数方程的 Fourier 因子把 $`F(a,v)` 与 $`F(-a,v)` 分别乘以 $`e^{-\pi iv/2}` 和 $`e^{\pi iv/2}`，再乘以 $`(2\pi)^{-v}`。对于非整数平移，这个组合处处全纯。整数平移时，下面的引理给出 $`v\ne1` 处的全纯性。

{docstring AnalyticNumberTheory.RiemannZeta.differentiableAt_hurwitzFourierFactor}

# 正负频率的 Gamma 因子与相位
%%%
tag := "opposite-gamma-phases-in-the-hurwitz-fourier-series"
file := "opposite-gamma-phases-in-the-hurwitz-fourier-series"
%%%

对于 $`\omega>0`，主对数在 $`-i\omega` 和 $`i\omega` 处的辐角分别为 $`-\pi/2`、$`\pi/2`。于是两个复幂各自产生一个相位，把它们和格点平移的相位一并整理，便逐项得到两个周期 Dirichlet 级数。对 $`\Re v>1`，其和正是 $`\Gamma(v)` 乘以上述 Fourier 因子。

{docstring AnalyticNumberTheory.RiemannZeta.hurwitzDualMode_opposite_phases}

{docstring AnalyticNumberTheory.RiemannZeta.hurwitzPair_dualMode_one_sub}

{docstring AnalyticNumberTheory.RiemannZeta.hasSum_hurwitzPair_dualMode}

# 由 Euler–Maclaurin 公式推出 Hurwitz 函数方程
%%%
tag := "hurwitz-functional-equation-by-euler-maclaurin"
file := "hurwitz-functional-equation-by-euler-maclaurin"
%%%

取 $`v=1-s`。二阶 Bernoulli 积分首先给出 $`2<\Re v<3` 上的等式。两次 Gamma 递推恰好抵消 $`-s(s+1)` 及 Fourier 系数中的平方分母。除去 Gamma 因子后，恒等定理把等式延伸到整个共同的全纯区域，包含负整数。恢复 Gamma 因子即得 Hurwitz 函数方程。取 $`a=1` 时，两个相位合成 $`2\cos(\pi v/2)`，给出黎曼 ζ 的非对称函数方程。

{docstring AnalyticNumberTheory.RiemannZeta.hurwitzZeta_one_sub_fourier_on_strip}

{docstring AnalyticNumberTheory.RiemannZeta.hurwitzZeta_div_gamma_of_bernoulli}

{docstring AnalyticNumberTheory.RiemannZeta.hurwitzZeta_one_sub_of_bernoulli}

{docstring AnalyticNumberTheory.RiemannZeta.riemannZeta_one_sub_of_bernoulli}

# 从两条 Hurwitz 等式解出周期 ζ
%%%
tag := "inverting-the-two-hurwitz-functional-equations"
file := "inverting-the-two-hurwitz-functional-equations"
%%%

同时写出平移 $`a` 与 $`-a` 的 Hurwitz 函数方程。分别乘以相反的半角相位后相加，含 $`F(-a,1-s)` 的两项抵消。剩余系数含 $`2\sin(\pi s)`。在 $`0<\Re s<1` 上，Euler 反射公式 $`\Gamma(s)\Gamma(1-s)=\pi/\sin(\pi s)` 把这个系数和径向复幂一并化为一。这样就从 Hurwitz 方程解出了 $`F(a,1-s)`。

{docstring AnalyticNumberTheory.RiemannZeta.periodicZetaReflectionFactor}

{docstring AnalyticNumberTheory.RiemannZeta.expZeta_one_sub_of_hurwitz_on_strip}

# 周期 ζ 的反射公式与极点抵消
%%%
tag := "periodic-zeta-reflection-and-pole-cancellation"
file := "periodic-zeta-reflection-and-pole-cancellation"
%%%

周期 ζ 方程把 $`F(a,1-s)` 写成 $`(2\pi)^{-s}\Gamma(s)` 乘以 $`e^{\pi i s/2}\zeta(s,a)+e^{-\pi i s/2}\zeta(s,-a)`。除去 Gamma 因子后所得的等式延伸到负整数，也覆盖非整数平移时的 $`s=0`。在 $`s=1`，两个 Hurwitz 项各有简单极点，合并后的去心极限等于 $`F(a,0)`。

{docstring AnalyticNumberTheory.RiemannZeta.expZeta_div_gamma_of_hurwitz}

{docstring AnalyticNumberTheory.RiemannZeta.expZeta_one_sub_of_hurwitz}

{docstring AnalyticNumberTheory.RiemannZeta.tendsto_periodicZetaReflectionFactor_one}

# Hurwitz 核在原点的一致估计
%%%
tag := "uniform-origin-bound-for-the-hurwitz-kernel"
file := "uniform-origin-bound-for-the-hurwitz-kernel"
%%%

设 $`K_a(t)=e^{-at}/(1-e^{-t})`。当 $`0\le a\le1` 时，$`K_a(t)` 与 $`1/t` 都位于 $`[1/(e^t-1),\,1/(1-e^{-t})]` 内，区间长度恰为一。因此对全部 $`t>0` 都有 $`|K_a(t)-1/t|\le1`。当 $`a>0` 时，仅在 $`0<t\le1` 扣除 $`1/t` 即可保留远处的指数衰减，使所得核的 Mellin 变换在 $`\Re s>0` 绝对收敛且全纯。

{docstring AnalyticNumberTheory.RiemannZeta.norm_hurwitzMellinKernel_sub_inv_le_one}

{docstring AnalyticNumberTheory.RiemannZeta.hurwitzMellinCutoffKernel}

{docstring AnalyticNumberTheory.RiemannZeta.hurwitzMellinCutoffKernel_properties}

# 临界带上的 Hurwitz ζ 函数 Mellin 积分
%%%
tag := "critical-strip-mellin-integral-for-hurwitz-zeta"
file := "critical-strip-mellin-integral-for-hurwitz-zeta"
%%%

在 $`0<\Re s<1` 和 $`0<a\le1` 时，$`\Gamma(s)\zeta(s,a)=\int_0^\infty(K_a(t)-1/t)t^{s-1}\,dt`。原点处的有界性给出左边界条件，远处的幂函数给出右边界条件。证明先在 $`\Re s>1` 算出带单位截断的变换，乘以 $`s-1` 后延拓至右半平面，再显式积分 $`t>1` 上补入的幂函数。

{docstring AnalyticNumberTheory.RiemannZeta.hurwitzMellinCutoffKernel_continuation}

{docstring AnalyticNumberTheory.RiemannZeta.hurwitzZeta_critical_mellin}

# Hurwitz ζ 正则部分的指数扣除积分
%%%
tag := "exponentially-subtracted-hurwitz-mellin-integral"
file := "exponentially-subtracted-hurwitz-mellin-integral"
%%%

把扣除项换为 $`e^{-t}/t`，在原点仍抵消同一奇性，远处两项均指数衰减。对 $`0<a\le1` 和 $`\Re s>0`，所得 Mellin 积分等于 $`\Gamma(s)R_a(s)`，其中 $`R_a(s)=\zeta(s,a)-1/(s-1)` 按全纯性补上 $`s=1` 的值。证明在 $`\Re s>1` 将扣除项积分为 $`\Gamma(s-1)` 后应用恒等定理。

{docstring AnalyticNumberTheory.RiemannZeta.hurwitzExponentialMellinKernel}

{docstring AnalyticNumberTheory.RiemannZeta.hurwitzZetaRegularPart_exponential_mellin}

# 平移 Hurwitz ζ 函数的 Mellin 核
%%%
tag := "geometric-mellin-kernel-for-hurwitz-zeta"
file := "geometric-mellin-kernel-for-hurwitz-zeta"
%%%

对 $`0<a\le1` 定义 $`K_a(z)=e^{-az}/(1-e^{-z})`。在正实轴上，分母可按几何级数展开，得到 $`K_a(t)=\sum_{n\ge0}e^{-(n+a)t}`。取 Mellin 变换后，每个指数项给出 $`\Gamma(s)/(n+a)^s`，所以 $`\int_0^\infty t^{s-1}K_a(t)\,dt=\Gamma(s)\zeta(s,a)` 对 $`\Re s>1` 成立。

{docstring AnalyticNumberTheory.RiemannZeta.hurwitzMellinKernel}

{docstring AnalyticNumberTheory.RiemannZeta.hasSum_hurwitzMellinKernel}

{docstring AnalyticNumberTheory.RiemannZeta.mellin_hurwitzMellinKernel}

# Hurwitz 核在零点与无穷远的估计
%%%
tag := "simple-pole-and-decay-of-the-hurwitz-kernel"
file := "simple-pole-and-decay-of-the-hurwitz-kernel"
%%%

因为 $`(1-e^{-z})/z\to1`，核在原点的留数等于一。在足够小的去心圆盘内，$`|z|\,|K_a(z)|\le2`。正实轴上处处没有极点，且 $`K_a(t)=O(e^{-at})`。原点与无穷远的这两个界保证 $`a>0,\ \Re s>1` 时 Mellin 积分绝对收敛。

{docstring AnalyticNumberTheory.RiemannZeta.hurwitzMellinKernel_residue}

{docstring AnalyticNumberTheory.RiemannZeta.exists_hurwitzMellinKernel_disk}

{docstring AnalyticNumberTheory.RiemannZeta.differentiableAt_hurwitzMellinKernel}

{docstring AnalyticNumberTheory.RiemannZeta.hurwitzMellinKernel_isBigO_atTop}

{docstring AnalyticNumberTheory.RiemannZeta.integrable_hurwitzMellinKernel}

# 从正实轴积分到 Hurwitz 的 Hankel 围道
%%%
tag := "hankel-contour-for-the-hurwitz-kernel"
file := "hankel-contour-for-the-hurwitz-kernel"
%%%

取小圆 $`|z|=e^X`，沿正实轴的上岸从无穷远进入，再逆时针绕圆并沿下岸返回。连续辐角从 $`0` 走到 $`2\pi`。这定义了权参数 $`s` 的整函数 $`H_a(X,s)`。在 $`\Re s>1` 收缩内圆，留下的两段射线之差给出 $`H_a(X,s)=(e^{2\pi i s}-1)\Gamma(s)\zeta(s,a)`。

{docstring AnalyticNumberTheory.RiemannZeta.HurwitzHankelRadius}

{docstring AnalyticNumberTheory.RiemannZeta.exists_hurwitzHankelRadius}

{docstring AnalyticNumberTheory.RiemannZeta.hurwitzHankel}

{docstring AnalyticNumberTheory.RiemannZeta.differentiable_hurwitzHankel}

{docstring AnalyticNumberTheory.RiemannZeta.hurwitzHankel_eq_on_right}

# 围道积分的延拓与极点处的值
%%%
tag := "continued-hurwitz-contour-at-the-pole"
file := "continued-hurwitz-contour-at-the-pole"
%%%

用 Gamma 反射公式把跳跃因子与 $`\Gamma(s)` 合并。对 $`s\ne1`，得到 $`H_a(X,s)=2\pi i\,e^{\pi i s}\zeta(s,a)/\Gamma(1-s)`，等式延拓到整个去心平面。在 $`s=1`，$`\zeta(s,a)` 的留数等于一，$`1/\Gamma(1-s)` 的导数为负一，因此 $`H_a(X,1)=2\pi i`。这些等式也说明可以自由选取合适的内圆半径。

{docstring AnalyticNumberTheory.RiemannZeta.hurwitzHankel_eq_reflected}

{docstring AnalyticNumberTheory.RiemannZeta.hurwitzHankel_one}

{docstring AnalyticNumberTheory.RiemannZeta.hurwitzHankel_radius_independent}

# 归一化围道的整数值
%%%
tag := "integer-values-of-the-normalized-hurwitz-contour"
file := "integer-values-of-the-normalized-hurwitz-contour"
%%%

记 $`I_a(s)=H_a(X,s)/(2\pi i e^{\pi i s})`。它是整函数，在 $`\Re s<1` 有 $`\zeta(s,a)=\Gamma(1-s)I_a(s)`。归一化后的特殊值包括 $`I_a(1)=-1` 和 $`I_a(n)=0`（$`n\ge2` 为整数）。对非负整数 $`m` 有 $`I_a(-m)=-B_{m+1}(a)/(m+1)!`，特别地 $`I_a(0)=1/2-a`。

{docstring AnalyticNumberTheory.RiemannZeta.normalizedHurwitzHankel}

{docstring AnalyticNumberTheory.RiemannZeta.differentiable_normalizedHurwitzHankel}

{docstring AnalyticNumberTheory.RiemannZeta.normalizedHurwitzHankel_eq}

{docstring AnalyticNumberTheory.RiemannZeta.hurwitzZeta_eq_hankel_of_re_lt_one}

{docstring AnalyticNumberTheory.RiemannZeta.normalizedHurwitzHankel_one}

{docstring AnalyticNumberTheory.RiemannZeta.normalizedHurwitzHankel_nat_add_two}

{docstring AnalyticNumberTheory.RiemannZeta.normalizedHurwitzHankel_neg_nat}

# Hurwitz 核的格点与留数
%%%
tag := "lattice-residues-of-the-hurwitz-kernel"
file := "lattice-residues-of-the-hurwitz-kernel"
%%%

复平面上，分母 $`1-e^{-z}` 的零点恰为 $`p=2\pi i n`，其中 $`n\in\mathbb Z`。在每个零点分母的导数等于一，因此核的留数为 $`e^{-ap}`。取对数坐标后，分母在 $`e^w=p\ne0` 处的导数为 $`p`，提升后的 Mellin 核的留数成为 $`e^{(s-1)w-ae^w}`。

{docstring AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.hasSimplePrincipalPartAt_quotient}

{docstring AnalyticNumberTheory.RiemannZeta.hurwitzKernelPole}

{docstring AnalyticNumberTheory.RiemannZeta.hurwitzKernel_denominator_eq_zero}

{docstring AnalyticNumberTheory.RiemannZeta.hurwitzMellinKernel_principal_part}

{docstring AnalyticNumberTheory.RiemannZeta.hurwitzLogKernel}

{docstring AnalyticNumberTheory.RiemannZeta.hurwitzLogKernel_principal_part}

# 避开极点的奇数倍 π 圆
%%%
tag := "bounded-kernel-on-odd-pi-circles"
file := "bounded-kernel-on-odd-pi-circles"
%%%

取 $`R_N=(2N+1)\pi`，它在相邻的两个正极点高度中间。在圆的中央部分 $`|\Re z|\le1`，有 $`\bigl||\Im z|-R_N\bigr|\le1`，因而 $`\cos(\Im z)\le0`，分母的实部至少为一。在右侧用 $`e^{-z}` 估计，在左侧改写为 $`-e^{(1-a)z}/(1-e^z)`。得到的核上界对所有 $`N` 和 $`0\le a\le1` 一致。

{docstring AnalyticNumberTheory.RiemannZeta.hurwitzOuterRadius}

{docstring AnalyticNumberTheory.RiemannZeta.cos_nonpos_on_hurwitzOuterRadius}

{docstring AnalyticNumberTheory.RiemannZeta.hurwitzMellinKernel_reflect}

{docstring AnalyticNumberTheory.RiemannZeta.hurwitzMellinKernel_outer_bound}

# 一个整周内的两列极点
%%%
tag := "two-rows-of-poles-in-a-logarithmic-turn"
file := "two-rows-of-poles-in-a-logarithmic-turn"
%%%

当辐角从 $`0` 连续增加到 $`2\pi`，正、负虚轴上的极点分别位于 $`\Im w=\pi/2` 与 $`\Im w=3\pi/2`。半径 $`R_N` 内每列恰有 $`N` 个点，实部依次为 $`\log(2\pi n)`，$`1\le n\le N`。内圆半径至多为 $`\pi` 时，这些点全在矩形内部，四条边都避开极点。

{docstring AnalyticNumberTheory.RiemannZeta.hurwitzPoleHeight}

{docstring AnalyticNumberTheory.RiemannZeta.hurwitzLogPole}

{docstring AnalyticNumberTheory.RiemannZeta.exp_hurwitzLogPole}

{docstring AnalyticNumberTheory.RiemannZeta.hurwitzLogPoleSet}

{docstring AnalyticNumberTheory.RiemannZeta.hurwitzLogPole_classification}

{docstring AnalyticNumberTheory.RiemannZeta.hurwitzLogPoleSet_exact}

{docstring AnalyticNumberTheory.RiemannZeta.hurwitzLogPoleSet_interior}

# 左半平面中外圆和尾积分的极限
%%%
tag := "vanishing-of-the-outer-hurwitz-contour"
file := "vanishing-of-the-outer-hurwitz-contour"
%%%

在 $`|z|=R_N` 上，圆弧积分的绝对值至多是 $`R_N^{\Re s}` 的常数倍。故 $`\Re s<0` 时它趋于零。对 $`a>0`，正实轴上任何固定正半径以外的 Mellin 积分都绝对收敛，射线起点移向无穷远时，尾积分也趋于零。

{docstring AnalyticNumberTheory.AnalyticTools.integrable_mellinTail}

{docstring AnalyticNumberTheory.RiemannZeta.tendsto_hurwitzOuterRadius}

{docstring AnalyticNumberTheory.RiemannZeta.tendsto_hurwitzMellinArc_outer}

{docstring AnalyticNumberTheory.RiemannZeta.tendsto_hurwitzHankel_outer}

# 由扩张围道得到的 Hurwitz 留数和
%%%
tag := "hurwitz-contour-as-a-limit-of-residue-sums"
file := "hurwitz-contour-as-a-limit-of-residue-sums"
%%%

从半径小于 $`\pi` 的内圆扩张到 $`R_N`，完整围道积分增加 $`2\pi i\sum_p e^{(s-1)p-ae^p}`，求和遍历两列极点。令 $`N\to\infty`。当 $`0<a\le1,\ \Re s<0` 时，外围道趋于零，因此这个有限和乘以 $`2\pi i` 的极限是内围道积分的负值。将两列分别求和就保留了正负 Fourier 频率各自的相位。

{docstring AnalyticNumberTheory.RiemannZeta.exists_small_hurwitzHankelRadius}

{docstring AnalyticNumberTheory.RiemannZeta.hurwitzLogResidue}

{docstring AnalyticNumberTheory.RiemannZeta.hurwitzHankel_outer_sub}

{docstring AnalyticNumberTheory.RiemannZeta.tendsto_hurwitzLogResidue_sum}

{docstring AnalyticNumberTheory.RiemannZeta.sum_hurwitzLogPoleSet}

# 两列留数的 Fourier 级数
%%%
tag := "fourier-series-of-the-two-hurwitz-residue-rows"
file := "fourier-series-of-the-two-hurwitz-residue-rows"
%%%

写 $`F(s,a)=\sum_{n\ge1}e^{2\pi i n a}/n^s`。在 $`\Re s>1`，用权 $`1-s` 计算{ref "hurwitz-contour-as-a-limit-of-residue-sums"}[扩张围道的留数]。上方一列的和为 $`(2\pi)^{-s}e^{-\pi i s/2}F(s,-a)`，下方一列的和为 $`(2\pi)^{-s}e^{-3\pi i s/2}F(s,a)`。两列各自绝对收敛。

{docstring AnalyticNumberTheory.RiemannZeta.hurwitzTwistedTerm}

{docstring AnalyticNumberTheory.RiemannZeta.hasSum_hurwitzTwistedTerm}

{docstring AnalyticNumberTheory.RiemannZeta.hurwitzRowFactor}

{docstring AnalyticNumberTheory.RiemannZeta.hurwitzLogResidue_fourier_terms}

{docstring AnalyticNumberTheory.RiemannZeta.hasSum_hurwitzLogResidue_rows}

{docstring AnalyticNumberTheory.RiemannZeta.hurwitzHankel_eq_expZeta_rows}

# 由围道积分推出 Hurwitz 函数方程
%%%
tag := "hurwitz-functional-equation-by-residues"
file := "hurwitz-functional-equation-by-residues"
%%%

把两列留数相加并除去围道的归一化因子，得到
$`\zeta(1-s,a)=(2\pi)^{-s}\Gamma(s)\bigl(e^{-\pi is/2}F(s,a)+e^{\pi is/2}F(s,-a)\bigr)`。
对 $`0<a\le1`，先在 $`\Re s>1` 求和，再用解析函数的恒等定理延拓。除去 Gamma 因子后的等式也涵盖非正整数。在 $`s=1`，非整数平移的两个周期 ζ 函数仍然正则。取 $`a=1` 时，两项合并为 $`2\cos(\pi s/2)\zeta(s)`，给出黎曼 ζ 函数的非对称函数方程。

{docstring AnalyticNumberTheory.RiemannZeta.hurwitzFourierFactor}

{docstring AnalyticNumberTheory.RiemannZeta.normalizedHurwitzHankel_fourier_of_one_lt_re}

{docstring AnalyticNumberTheory.RiemannZeta.normalizedHurwitzHankel_fourier}

{docstring AnalyticNumberTheory.RiemannZeta.hurwitzZeta_one_sub_of_hankel}

{docstring AnalyticNumberTheory.RiemannZeta.riemannZeta_one_sub_of_hankel}

# Hurwitz ζ 的余弦展开
%%%
tag := "hurwitz-zeta-cosine-series"
file := "hurwitz-zeta-cosine-series"
%%%

对 $`0<a\le1,\ \Re s>1`，把第 $`n` 个正频率与相应负频率配对，得到
$`\zeta(1-s,a)=2(2\pi)^{-s}\Gamma(s)\sum_{n=1}^{\infty}n^{-s}\cos(2\pi n a-\pi s/2)`。
这里的 $`s` 可以是复数，余弦按复解析函数理解。形式化定理同时给出级数的绝对收敛及其和。

{docstring AnalyticNumberTheory.RiemannZeta.hasSum_hurwitzZeta_cosine_of_hankel}

# Hurwitz ζ 函数在非正整数处的值
%%%
tag := "hurwitz-bernoulli-values"
file := "hurwitz-bernoulli-values"
%%%

取平移的代表元 $`0<a\le1`。在二阶 Euler–Maclaurin 公式中令截断点和自变量都等于零，积分余项的系数消失，留下 $`\zeta(0,a)=\tfrac12-a`。特别地，平移一给出黎曼 ζ 函数的值 $`\zeta(0)=-\tfrac12`。

{docstring hurwitzZeta_at_zero}

记 $`B_m(X)` 为 Bernoulli 多项式。对每个整数 $`k\ge0`，有 $`\zeta(-k,a)=-B_{k+1}(a)/(k+1)`。当 $`k=0` 时，$`B_1(X)=X-1/2` 在零和一的取值相差一，所以给同一周期类选择哪一个端点会影响这个多项式公式。

{docstring hurwitzZeta_neg_nat_of_pos}

# 两个截断和与 Hurwitz ζ 函数
%%%
tag := "sharp-hurwitz-equation"
file := "sharp-cutoffs"
%%%

{index}[近似函数方程]设 $`s=\sigma+it`，其中 $`0<\sigma<1`。取两个实截断点 $`x,y\ge 2`，使 $`2\pi xy=|t|`。对于 $`0<a\le1`，直接求和的一侧包含所有 $`m\ge0` 且 $`m+a\le x` 的项 $`(m+a)^{-s}`。另一侧按非零整数频率求和。写 $`e(u)=\exp(2\pi i u)`，便有

$$`\zeta(s,a)=\sum_{0\le m\le x-a}(m+a)^{-s}+
 \Gamma(1-s)\sum_{0<|n|\le y} e(-na)(-2\pi i n)^{s-1}+R.`

复幂取主值。余项对平移参数 $`a` 一致，对正、负高度均满足

$$`|R|\le256\left(1+\frac1{1-\sigma}\right)
  \left[x^{-\sigma}\bigl(1+\log(y+2)\bigr)+\frac{x^{1-\sigma}}{\sqrt{|t|}}\right].`

{docstring hurwitzZeta_sharp_afe}

取 $`a=1`，所有平移因子都等于一，正、负频率合成同一个 Gamma 因子，乘以 $`\sum_{n\le y}n^{s-1}`。例如，临界线上取 $`x=y=\sqrt{|t|/(2\pi)}`，两个有限和等长，误差为 $`O(|t|^{-1/4}\log |t|)`。对有理平移按同余类求和，就得到{ref "sharp-periodic-equation"}[周期系数的对应公式]。

{docstring riemannZeta_sharp_afe}

# 临界带上的无对数误差
%%%
tag := "log-free-hurwitz-approximation"
file := "log-free-approximation"
%%%

在{ref "sharp-hurwitz-equation"}[两个截断和的公式]中，若 $`2\le x\le y`，可将余项压到 $`604 x^{-\sigma}`。这个常数对 $`0<a\le1`、正负两种高度以及闭带 $`0\le\sigma\le1` 一致。改进来自保留驻点附近成对频率的符号，借助正弦和的抵消来估计原先产生对数的边界项。

{docstring hurwitzZeta_logFree_sharp_afe}

对于普通 ζ 函数，取 $`x=y=\sqrt{|t|/(2\pi)}`。当 $`|t|\ge8\pi` 时，临界线上的两个 Dirichlet 多项式都包含 $`\lfloor x\rfloor` 项，余项至多为 $`604(2\pi)^{1/4}|t|^{-1/4}`。

{docstring riemannSiegel_sharp_error}

普通 ζ 的函数方程还允许交换两侧截断点。对于 $`x,y\ge2`、$`2\pi xy=|t|` 的任意组合，统一余项为
$`O(x^{-\sigma}+|t|^{1/2-\sigma}y^{\sigma-1})`。

{docstring riemannZeta_unbalanced_sharp_afe}

# Hardy 函数的有限余弦和
%%%
tag := "hardy-riemann-siegel-cosine"
file := "hardy-cosine"
%%%

令 $`Z(t)=e^{i\vartheta(t)}\zeta(1/2+it)`，其中 $`e^{i\vartheta(t)}` 是 $`\Gamma_{\mathbb R}(1/2+it)` 的单位相位。由于函数方程将两个对称截断和化为一对共轭，得到实数公式

$$`Z(t)=2\sum_{n\le\sqrt{|t|/(2\pi)}}\frac{\cos(\vartheta(t)-t\log n)}{\sqrt n}+R(t).`

在 $`|t|\ge8\pi` 上有 $`|R(t)|\le604(2\pi)^{1/4}|t|^{-1/4}`。例如取 $`t=200\pi`，和式恰好需要 $`n=1,\ldots,10`。相位的辐角可以相差整周，给出相同的余弦值。

{docstring hardyZ_riemannSiegel_cosine}

对于带平移的 Hurwitz ζ，固定 $`B\ge1` 和 $`\varepsilon>0`，再取满足 $`2\le x\le y`、$`2\pi xy=\max(B,|t|)` 的两个截断点。当 $`0\le\sigma\le1`、$`|1-s|\ge\varepsilon` 时，余项为 $`O_{B,\varepsilon}(x^{-\sigma})`，对 $`0<a\le1` 一致。取 $`B\ge8\pi` 即可把这样的截断延伸到高度零。

{docstring hurwitzZeta_clipped_sharp_afe}

# Riemann–Siegel 首修正系数
%%%
tag := "riemann-siegel-first-coefficient"
file := "correction-coefficient"
%%%

令 $`c=2\{\sqrt{|t|/(2\pi)}\}`，花括号表示小数部分。Riemann–Siegel 展开中的第一个系数可用 Mordell 积分定义为连续实函数。除去分母为零的点，它有初等表达式

$$`C(c)=\frac{\cos\bigl(\pi(c^2/2-c-1/8)\bigr)}{\cos(\pi c)}.`

在 $`0\le c\le2` 内，余弦商有两个可去奇点。沿积分表示取极限，得到 $`C(1/2)=C(3/2)=1/2`。这为截断点的小数部分恰在这些位置时提供了同一个连续定义。

{docstring riemannSiegelCorrection_eq_cos_quotient}

{docstring riemannSiegelCorrection_one_half}

{docstring riemannSiegelCorrection_three_halves}

{docstring mordellIntegral_eq_riemannSiegelCorrection}

在余弦商分母为零的点消去公共零因子后，首修正系数在整个实轴上实解析。特别地，它的一阶导数在闭区间 $`[0,2]` 上有一致界。

{docstring analyticAt_riemannSiegelCorrection}

{docstring riemannSiegelCorrection_C1_bound}

# Hurwitz ζ 函数的首修正公式
%%%
tag := "hurwitz-first-correction"
file := "hurwitz-first-correction"
%%%

在临界线上取 $`s=1/2+it`，令 $`t=2\pi x^2`、$`x\ge1024`。对位移 $`0<a\le1`，记 $`\lambda=\{x-a\}`、$`q=\lfloor x\rfloor`、$`v=x+\lambda-q`。从 $`\zeta(s,a)` 中减去在 $`x` 处截断的正向和与对偶和后，首修正项为

$$`x^{-s}\exp\!\left(\pi i\left(2x\lambda+\lambda^2-v^2/2-7/8\right)\right)C(v).`

减去此项后的余量至多为 $`Kx^{-3/2}`，也就是 $`O(t^{-3/4})`。同一个常数 $`K` 对所有上述位移都适用。取 $`a=1` 时 $`v=2\{x\}`，恢复 Riemann ζ 函数的首修正系数。$`C` 在两个可去奇点处取前节给出的连续值。

{docstring hurwitzFirstCorrection}

{docstring hurwitzZeta_first_correction}

对于全部 $`t\ge8\pi`，取 $`x=\sqrt{t/(2\pi)}` 后同一 Hurwitz 首修正公式仍有 $`O(t^{-3/4})` 的余量。令 $`N=\lfloor x\rfloor`，并用 $`\vartheta(t)` 表示 Hardy 单位因子的辐角。转到实函数 $`Z(t)` 后，公式为

$$`Z(t)=2\sum_{n=1}^{N}\frac{\cos(\vartheta(t)-t\log n)}{\sqrt n}
       +(-1)^{N+1}x^{-1/2}C(2\{x\})+O(t^{-3/4}).`

{docstring hurwitzZeta_first_correction_height}

{docstring hardyZ_riemannSiegel_first_correction}

以初等相位 $`\theta_0(t)=(t\log(t/(2\pi))-t)/2-\pi/8` 代替精确的 Gamma 相位后，实余弦和仍保留首个修正项和 $`O(t^{-3/4})` 的余项。

{docstring hardyZ_elementary_first_correction}
