import AnalyticNumberTheory.AnalyticTools.Gamma.Stirling
import AnalyticNumberTheory.AnalyticTools.Gamma.StirlingSectorBounds
import AnalyticNumberTheory.AnalyticTools.Gamma.DigammaBounds
import AnalyticNumberTheory.AnalyticTools.Gamma.ReciprocalSpecialDerivatives
import AnalyticNumberTheory.AnalyticTools.Gamma.ReflectedStripAsymptotic
import AnalyticNumberTheory.AnalyticTools.Gamma.ReciprocalCanonicalProduct
import AnalyticNumberTheory.AnalyticTools.Gamma.ReciprocalEulerLimit
import AnalyticNumberTheory.AnalyticTools.Gamma.EulerGaussKernel
import AnalyticNumberTheory.AnalyticTools.Gamma.EulerGaussError
import AnalyticNumberTheory.AnalyticTools.Gamma.Hankel
import AnalyticNumberTheory.AnalyticTools.Gamma.HankelIntegral
import AnalyticNumberTheory.AnalyticTools.Gamma.LogarithmSeries
import AnalyticNumberTheory.AnalyticTools.Gamma.Logarithm
import AnalyticNumberTheory.AnalyticTools.Gamma.LogarithmEuler
import AnalyticNumberTheory.AnalyticTools.Gamma.LogarithmError
import AnalyticNumberTheory.AnalyticTools.Gamma.LogarithmStirling
import AnalyticNumberTheory.AnalyticTools.Gamma.StripPhase
import AnalyticNumberTheory.AnalyticTools.Gamma.StripLogarithm
import AnalyticNumberTheory.AnalyticTools.Gamma.StripAsymptotic
import AnalyticNumberTheory.AnalyticTools.Gamma.StirlingDifference
import AnalyticNumberTheory.AnalyticTools.Gamma.StirlingDifferenceSign
import AnalyticNumberTheory.AnalyticTools.Gamma.StirlingComparison
import AnalyticNumberTheory.AnalyticTools.Gamma.StirlingSharpBounds
import AnalyticNumberTheory.AnalyticTools.Gamma.StirlingRealBounds
import AnalyticNumberTheory.AnalyticTools.Gamma.FactorialBounds
import AnalyticNumberTheory.AnalyticTools.Gamma.VerticalDecay
import AnalyticNumberTheory.AnalyticTools.Gamma.VerticalOrder
import AnalyticNumberTheory.AnalyticTools.Gamma.ReciprocalOrder
import AnalyticNumberTheory.AnalyticTools.Gamma.SineProduct
import VersoManual

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open AnalyticNumberTheory.AnalyticTools.Gamma

#doc (Manual) "Gamma 函数与竖直带中的 Stirling 公式" =>
%%%
tag := "gamma-stirling"
file := "gamma-stirling"
%%%

{index}[Gamma 函数]从 $`\Re s>0` 上的积分 $`\Gamma(s)=\int_0^\infty e^{-u}u^{s-1}\,du` 出发，分部积分得出递推式 $`\Gamma(s+1)=s\Gamma(s)`。{ref "analyticity-and-zeros-of-infinite-products"}[解析函数乘积的零点判别]可用于 Gamma 倒数的 Weierstrass 乘积。倒数的零点位于 $`0,-1,-2,\ldots`，每个零点都是单零点。

{docstring inv_gamma_eq_weierstrass_tprod}

解析数论经常需要固定实部、让虚部增大的估计。若 $`s=\sigma+it` 且 $`t\to+\infty`，Stirling 公式给出

$$`|\Gamma(\sigma+it)|\sim\sqrt{2\pi}\,t^{\sigma-1/2}e^{-\pi t/2}.`

指数衰减来自复对数的辐角。在有界竖直带内，对数导数还有 $`\Gamma'(s)/\Gamma(s)=\log s+O(1/|t|)`。这些估计分别控制{ref "riemann-xi"}[完备化 ζ 函数]的 Gamma 因子和零点计数中的辐角变化。

{docstring norm_complex_gamma_vertical_isEquivalent}

{docstring norm_digamma_sub_log_strip_le}

# Euler 积分与 Beta 函数
%%%
tag := "gamma-and-beta-integrals"
file := "gamma-and-beta-integrals"
%%%

在 $`\Re s>0` 时，
$$`\Gamma(s)=\int_0^\infty e^{-x}x^{s-1}\,dx.`

靠近原点时可积性由 $`x^{\Re s-1}` 保证，趋向无穷时由指数衰减保证。若 $`\Re u,\Re v>0`，把两个 Gamma 积分相乘，按两个积分变量的和及其比例换元，得到 $`\Gamma(u)\Gamma(v)=\Gamma(u+v)B(u,v)`。

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.gamma_eq_integral}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.real_gamma_eq_integral}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.gamma_mul_gamma_eq_betaIntegral}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.gamma_ofReal}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.real_gamma_pos_of_pos}

# Gamma 的递推与阶乘
%%%
tag := "gamma-recurrence-and-factorial"
file := "gamma-recurrence-and-factorial"
%%%

分部积分给出 $`\Gamma(s+1)=s\Gamma(s)`。从 $`\Gamma(1)=1` 出发，就有 $`\Gamma(n+1)=n!`。避开非正整数后，将递推式连用 $`n` 次得到
$$`\frac{\Gamma(s+n)}{\Gamma(s)}=\prod_{k=0}^{n-1}(s+k).`

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.gamma_add_one}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.gamma_one}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.gamma_nat_eq_factorial}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.gamma_add_nat_div_gamma}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.real_gamma_add_one}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.real_gamma_nat_eq_factorial}

# 非正整数处的极点与留数
%%%
tag := "poles-and-residues-of-gamma"
file := "poles-and-residues-of-gamma"
%%%

Gamma 函数在避开非正整数的开集上解析且无零点。在 $`s=-n` 有一阶极点，并且
$$`\lim_{s\to-n}(s+n)\Gamma(s)=\frac{(-1)^n}{n!}.`

Lean 的函数在每个输入上都要有值。mathlib 约定在这些极点处将 Gamma 的函数值设为零。极点性质用去心邻域中的极限和亚纯阶数陈述，不能直接代入极点来判断。

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.nonPoleSet}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.analyticOnNhd_gamma}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.gamma_ne_zero}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.gamma_eq_zero_iff}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.meromorphic_gamma}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.tendsto_add_nat_mul_gamma_nhdsNE}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.meromorphicOrderAt_gamma_neg_nat}

# Gamma 倒数的一级典型乘积
%%%
tag := "reciprocal-gamma-as-a-canonical-product"
file := "reciprocal-gamma-as-a-canonical-product"
%%%

把每个负整数 $`-n` 作为一次零点，给它选{ref "weierstrass-primary-factors"}[一级初等因子] $`E_1(-s/n)=(1+s/n)e^{-s/n}`。因为 $`\sum_{n\ge1}n^{-2}<\infty`，这些因子的乘积在每个紧集上一致收敛。Gamma 倒数的分解式为
$$`\frac1{\Gamma(s)}=s e^{\gamma s}\prod_{n=1}^\infty E_1(-s/n).`

原点的零点来自前面的 $`s`，其余零点由{ref "prescribing-zero-multiplicities"}[乘积的重数公式]确定。

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.negativePole}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.negativePole_weierstrassData}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.weierstrassFactor_eq_primary}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.inv_gamma_eq_canonicalProduct}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.analyticOrderAt_canonicalProduct_negativePole}

# 负整数零点列的收敛指数与亏格
%%%
tag := "negative-integer-genus"
file := "negative-integer-genus"
%%%

Gamma 函数的非零极点为 $`-1,-2,-3,\ldots`。它们的模长正好是正整数，逆幂级数在 $`\sigma>1` 时收敛，在 $`\sigma=1` 时发散。因而收敛指数和最小亏格都为 $`1`。

最小亏格典型乘积的阶等于收敛指数。再乘上 $`ze^{\gamma z}`，得到 $`1/\Gamma(z)` 的一阶增长上界。

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.norm_negativePole}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.summable_negativePole_iff}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.convergenceExponent_negativePole}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.canonicalGenus_negativePole}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.exactOrder_negativePole_product}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.entireOrderLe_inv_gamma}

# 负半整数上 Gamma 倒数的增长
%%%
tag := "reciprocal-gamma-half-integer-growth"
file := "reciprocal-gamma-half-integer-growth"
%%%

令 $`u_n=|1/\Gamma(1/2-n)|`。递推公式给出 $`u_{n+1}=(n+1/2)u_n`，且 $`u_0>0`。对任意固定的实数 $`C`，归一化后相邻两项的比为 $`(n+1/2)e^{-C}`。从某项起，这个比值至少等于 $`2`，故

$$`\lim_{n\to\infty}\frac{|1/\Gamma(1/2-n)|}{e^{Cn}}=+\infty.`

沿负半整数取值避开了 Gamma 倒数的所有实零点。

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.norm_inv_gamma_half_sub_succ}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.tendsto_norm_inv_gamma_half_sub_div_exp}

# Gamma 倒数是一阶无限型整函数
%%%
tag := "reciprocal-gamma-exact-order"
file := "reciprocal-gamma-exact-order"
%%%

典型乘积给出阶的上界 $`1`。若函数在指数 $`1` 处为有限型，则单位圆外有 $`|1/\Gamma(z)|\le e^{C|z|}`，这与负半整数上的增长极限矛盾。

阶严格小于 $`1` 的整函数必在指数 $`1` 处为有限型。因此 $`1/\Gamma` 的精确阶为 $`1`，并且属于无限型。这里衡量的是整个复平面上的增长。

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.not_entireFiniteType_inv_gamma_one}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.exactOrder_inv_gamma}

# Euler 乘积与 Gamma 倒数
%%%
tag := "euler-product-for-reciprocal-gamma"
file := "euler-product-for-reciprocal-gamma"
%%%

将指数纠正因子与 Euler 常数合并，可得
$$`\frac1{\Gamma(s)}=s\prod_{k=1}^\infty\left(1+\frac{s}{k}\right)\left(1+\frac1k\right)^{-s}.`

这里的指标遍历所有正整数。截取前 $`n` 项时，后一组幂因子的乘积恰好为 $`(n+1)^{-s}`。

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.eulerFactor}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.multipliable_eulerFactor}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.inv_gamma_eq_euler_tprod}

# Euler–Gauss 极限公式的倒数形式
%%%
tag := "euler-gauss-limit-for-reciprocal-gamma"
file := "euler-gauss-limit-for-reciprocal-gamma"
%%%

整理{ref "euler-product-for-reciprocal-gamma"}[Euler 乘积]的有限部分，得到对所有复数 $`s` 成立的公式
$$`\frac1{\Gamma(s)}=\lim_{n\to\infty}\frac{s(s+1)\cdots(s+n)}{n!\,(n+1)^s}.`

当 $`s=-m` 时，一旦 $`n\ge m`，分子就含有零因子。倒数的递推关系 $`1/\Gamma(s)=s/\Gamma(s+1)` 同样覆盖原点。

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.mul_prod_range_eulerFactor}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.tendsto_eulerGauss_reciprocal}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.inv_gamma_recurrence}

# Euler–Gauss 近似的多项式核
%%%
tag := "polynomial-kernel-for-the-gamma-integral"
file := "polynomial-kernel-for-the-gamma-integral"
%%%

设 $`n\ge1`，在 $`0<x\le n` 上取 $`K_n(x)=(1-x/n)^n`，在其余各点取零。对 $`\Re s>0` 有
$$`G_n(s)=\frac{n^s n!}{s(s+1)\cdots(s+n)}
=\int_0^\infty K_n(x)x^{s-1}\,dx.`

换元 $`x=nt` 就将右端化为 $`n^s B(s,n+1)`。这样所有近似积分都在同一条半轴上，便于与 Gamma 积分比较。

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.eulerGaussKernel}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.GammaSeq_eq_integral_kernel}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.integrableOn_eulerGaussKernel_cpow}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.gammaSeq_tendsto_gamma}

# 指数核与多项式核之间的误差
%%%
tag := "error-of-the-euler-gauss-kernel"
file := "error-of-the-euler-gauss-kernel"
%%%

对 $`0<x\le n`，一方面 $`(1-x/n)^n\le e^{-x}`，另一方面 $`(1+x/n)^n\le e^x`。将后一个不等式乘以 $`(1-x/n)^n`，再用 Bernoulli 不等式 $`(1-x^2/n^2)^n\ge1-x^2/n`，得到
$$`0\le e^{-x}-K_n(x)\le \frac{x^2}n e^{-x}.`

当 $`x>n` 时，$`K_n(x)=0` 且 $`x^2/n\ge1`，所以估计覆盖整个正半轴。

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.exp_sub_one_sub_div_pow_bounds}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.eulerGaussKernel_error}

# Euler–Gauss 近似在竖带上的一致误差
%%%
tag := "uniform-euler-gauss-error-in-vertical-strips"
file := "uniform-euler-gauss-error-in-vertical-strips"
%%%

记 $`s=\sigma+it`，其中 $`\sigma>0`。把{ref "error-of-the-euler-gauss-kernel"}[核的误差界]乘以 $`|x^{s-1}|=x^{\sigma-1}` 并积分，得到
$$`|\Gamma(s)-G_n(s)|\le\frac1n\int_0^\infty e^{-x}x^{\sigma+1}\,dx
=\frac{\Gamma(\sigma+2)}n.`

上界与 $`t` 无关。连续函数 $`\Gamma(\sigma+2)` 在 $`0<a\le\sigma\le b` 上有界，因此该闭竖带上的收敛是一致的。

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.norm_eulerGauss_integrand_sub_le}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.norm_Gamma_sub_GammaSeq_le}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.tendstoUniformlyOn_GammaSeq_vertical}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.tendstoUniformlyOn_GammaSeq_strip}

# 反射公式与二倍公式
%%%
tag := "gamma-reflection-and-duplication"
file := "gamma-reflection-and-duplication"
%%%

Euler 反射公式和 Legendre 二倍公式分别是
$$`\Gamma(s)\Gamma(1-s)=\frac{\pi}{\sin\pi s},\qquad
\Gamma(s)\Gamma(s+1/2)=2^{1-2s}\sqrt\pi\,\Gamma(2s).`

按亚纯恒等式理解这些公式，在两边均有定义处可直接代入。取 $`s=1/2` 代入反射公式，利用正实轴上的正性得到 $`\Gamma(1/2)=\sqrt\pi`。

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.gamma_mul_gamma_one_sub}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.gamma_mul_gamma_add_half}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.real_gamma_mul_gamma_one_sub}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.real_gamma_mul_gamma_add_half}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.gamma_one_half}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.real_gamma_one_half}

# 由 Gamma 反射公式配对典型乘积
%%%
tag := "sine-product-by-reflection"
file := "sine-product-by-reflection"
%%%

记负整数上的一级典型乘积为 $`G(z)`。递推公式给出 $`1/\Gamma(1+z)=e^{\gamma z}G(z)`。在原点直接代入可得两边同为 $`1`。

将这个恒等式用于 $`-z`，再与 $`1/\Gamma(z)` 的分解相乘，指数因子恰好抵消。由反射公式得到

$$`\sin(\pi z)=\pi zG(z)G(-z).`

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.inv_gamma_add_one_eq_canonicalProduct}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.sin_pi_mul_eq_canonicalProduct_pair}

# 正弦的二次因子乘积及其收敛
%%%
tag := "sine-quadratic-convergence"
file := "sine-quadratic-convergence"
%%%

负整数上的两个典型乘积逐项配对，得到 $`\prod_{m\ge1}(1-z^2/m^2)`。收敛性用有限子集上的乘积极限表述，包含某个因子为零的情形。在原点，二次因子乘积本身取值 $`1`。

将变量换为 $`z/\pi` 得到 $`\sin z=z\prod_{m\ge1}(1-z^2/(m^2\pi^2))`。这条路线与整函数专题中由 Hadamard 分解得到的结果一致。

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.hasProd_sine_quadratic}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.sin_pi_mul_eq_tprod}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.multipliable_sine_quadratic}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.sin_eq_mul_tprod}

# Gamma 倒数的 Hankel 表示
%%%
tag := "hankel-representation-of-reciprocal-gamma"
file := "hankel-representation-of-reciprocal-gamma"
%%%

取绕过原点的 Hankel 围道 $`C_r`，其中 $`r>0` 是圆弧半径。沿围道连续选择辐角，令 $`\log1=0`。则
$$`\frac1{\Gamma(s)}=\frac1{2\pi i}\int_{C_r}e^z z^{-s}\,dz.`

实现中使用对数半径 $`X=\log r`，把被积函数拉回到连续的辐角坐标。在 $`\Re s<1` 时可令半径趋于零，得到 $`\sin(\pi s)\Gamma(1-s)/\pi`。由{ref "gamma-reflection-and-duplication"}[反射公式]这等于 Gamma 的倒数。固定半径时，两边都是 $`s` 的整函数，由恒等定理知等式对整个复平面成立。

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.reciprocalGammaHankel}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.differentiable_reciprocalGammaHankel}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.reciprocalGammaHankel_eq_sine_mul_gamma}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.reciprocal_gamma_reflection}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.reciprocalGammaHankel_eq_inv_of_re_lt_one}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.reciprocalGammaHankel_eq_inv}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.reciprocalGammaHankel_radius_independent}

# Hankel 围道的方向与两岸相位
%%%
tag := "hankel-circle-and-ray-phases"
file := "hankel-circle-and-ray-phases"
%%%

沿负实轴下侧从无穷远走到 $`-r`，再按 $`z=re^{i\theta}` 从 $`\theta=-\pi` 转到 $`\pi`，最后沿上侧返回无穷远。记圆弧上的积分为 $`A_r(s)`，并令 $`T_r(s)=\int_r^\infty e^{-t}t^{-s}\,dt`。三段相加便有
$$`\frac{2\pi i}{\Gamma(s)}=e^{\pi is}T_r(s)+A_r(s)-e^{-\pi is}T_r(s).`

两岸的辐角分别为 $`-\pi` 和 $`\pi`。把定向射线上的两项合并，系数即为 $`2i\sin(\pi s)`。

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.reciprocalGammaArc}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.reciprocalGammaRay}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.hankelMellinArc_exp_neg_eq}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.reciprocalGammaHankel_eq_arc_add_ray}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.inv_gamma_eq_hankel_integral}

# digamma 函数的部分分式展开
%%%
tag := "partial-fractions-of-digamma"
file := "partial-fractions-of-digamma"
%%%

在非正整数以外令 $`\psi(s)=\Gamma'(s)/\Gamma(s)`。对{ref "reciprocal-gamma-as-a-canonical-product"}[Gamma 倒数的典型乘积]取对数导数，可得
$$`\psi(s)=-\gamma-\frac1s+\sum_{n=1}^\infty\left(\frac1n-\frac1{n+s}\right).`

同一项内的两个分式相减后成为 $`s/(n(n+s))`，故这一差分级数绝对收敛。把 $`-1/s` 并入级数，还可写成 $`-\gamma+\sum_{n\ge0}(1/(n+1)-1/(n+s))`。

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.digamma}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.digamma_eq_complex_digamma}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.summable_digamma_shifted_term}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.digamma_eq_neg_eulerMascheroni_sub_inv_add_tsum}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.digamma_eq_neg_eulerMascheroni_add_tsum}

# digamma 函数的递推和特殊值
%%%
tag := "digamma-recurrence-and-special-values"
file := "digamma-recurrence-and-special-values"
%%%

由 $`\Gamma(s+1)=s\Gamma(s)` 得到 $`\psi(s+1)=\psi(s)+1/s`。由于 $`\psi(1)=-\gamma`，正整数处的函数值为 $`\psi(n+1)=H_n-\gamma`。在二倍公式中取对数导数还可求得 $`\psi(1/2)=-\gamma-2\log2`。

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.digamma_add_one}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.digamma_add_nat}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.digamma_one}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.digamma_one_half}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.digamma_nat_add_one}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.digamma_one_sub}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.digamma_two_mul}

# Gamma 倒数在零点处的导数
%%%
tag := "reciprocal-gamma-special-derivatives"
file := "reciprocal-gamma-special-derivatives"
%%%

由 $`\Gamma` 在 $`-n` 处的留数 $`(-1)^n/n!`，取倒数后可直接得到 $`(1/\Gamma)'(-n)=(-1)^nn!`。实无穷位因子 $`\Gamma_{\mathbb R}(s)=\pi^{-s/2}\Gamma(s/2)` 的倒数在 $`-2n` 处的导数为 $`(-1)^nn!/(2\pi^n)`。这里的二来自变量代换 $`s\mapsto s/2`。

{docstring hasDerivAt_invGamma_neg_nat}

{docstring hasDerivAt_invGammaReal_neg_two_mul}

# 复对数 Gamma 函数的分支
%%%
tag := "normalized-log-gamma"
file := "normalized-log-gamma"
%%%

令 $`D=\mathbb C\setminus(-\infty,0]`。我们在 $`D` 上选取正实轴取实值的分支 $`L(s)=\log\Gamma(s)`。由{ref "reciprocal-gamma-as-a-canonical-product"}[Gamma 倒数的典型乘积]得到定义
$$`L(s)=-\log s-\gamma s-\sum_{k=1}^{\infty}\left(\log(1+s/k)-s/k\right).`

右侧的每个对数都取主值。如果 $`s` 有非零虚部，那么 $`1+s/k` 也有非零虚部。如果 $`s` 为正实数，则 $`1+s/k>1`。因此每项都避开割线。这种选法保留了沿路径连续变化的虚部，直接对 $`\Gamma(s)` 取主值对数则可能出现跳跃。

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.reciprocalGammaLogTerm}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.logGamma}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.mem_slitPlane_one_add_div_nat}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.differentiableOn_reciprocalGammaLogTerm}

# 对数修正项的一致收敛
%%%
tag := "log-gamma-normal-convergence"
file := "log-gamma-normal-convergence"
%%%

对 $`|s|\le R` 和 $`k\ge 2R`，对数 Taylor 展开的余项满足
$$`\left|\log(1+s/k)-s/k\right|\le R^2/k^2.`
扣除线性项使原来相当于调和级数的部分消失。这个尾项估计在整个圆盘上成立。要从一致收敛推出和函数全纯，还需确认每个有限项在所取开集上全纯。

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.norm_reciprocalGammaLogTerm_le}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.summable_reciprocalGammaLogTerm}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.tendstoUniformlyOn_reciprocalGammaLogTerm}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.differentiableOn_tsum_reciprocalGammaLogTerm}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.differentiableOn_logGamma}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.analyticOnNhd_logGamma}

# 对数 Gamma 的归一化和导数
%%%
tag := "log-gamma-normalization-and-derivative"
file := "log-gamma-normalization-and-derivative"
%%%

把{ref "normalized-log-gamma"}[定义级数]取指数，逐项恢复典型乘积，得到 $`e^{L(s)}=\Gamma(s)`。于是
$$`\Re L(s)=\log|\Gamma(s)|,\qquad L'(s)=\psi(s).`

当 $`x>0` 时，各项都为实数，因而 $`L(x)=\log\Gamma(x)` 是实对数。特别地 $`L(1)=0`，这固定了指数恒等式所允许的加法常数。

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.exp_logGamma}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.logGamma_re}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.hasDerivAt_logGamma}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.logGamma_ofReal}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.logGamma_one}

# 对数 Gamma 的平移公式
%%%
tag := "log-gamma-translation"
file := "log-gamma-translation"
%%%

正实轴上的 Gamma 递推式给出 $`L(x+1)=L(x)+\log x`。左右两侧在割平面上都全纯，而实区间 $`(1,\infty)` 在域内有聚点 $`1`。由恒等定理得到
$$`L(s+1)=L(s)+\log s\qquad(s\in D).`
这个证明还给出了可用于其他函数的延拓判据，只需在 $`x>1` 的实轴上验证等式。

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.eqOn_slitPlane_of_eqOn_real_gt_one}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.logGamma_add_one}

# 以一点为中心的对数 Gamma 级数
%%%
tag := "shifted-log-gamma-series"
file := "shifted-log-gamma-series"
%%%

把展开中心移到 $`1`，记 $`w=s-1`。在整个割平面上有
$$`L(s)=-\gamma w-\sum_{k=1}^{\infty}\left(\log(1+w/k)-w/k\right).`

当 $`0<s<1` 时，$`w` 在割线上，不能直接在 $`w` 处使用{ref "log-gamma-translation"}[平移公式]。但此时 $`-1<w<0`，所有 $`1+w/k` 仍为正。先证明右侧在整个 $`D` 上全纯，再从 $`s>1` 延拓，即可补齐这段实区间。

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.mem_slitPlane_one_add_div_nat_of_add_one}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.differentiableOn_shifted_log_series}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.logGamma_eq_shifted_series}

# 对数 Gamma 的 Euler 极限
%%%
tag := "log-gamma-euler-limit"
file := "log-gamma-euler-limit"
%%%

设 $`w=s-1`。对每个正整数 $`N` 定义
$$`L_N(s)=w\log N-\sum_{k=1}^N\log(1+w/k).`

在有限和中逐项减去 $`w/k`，并把补回的部分与 $`w\log N` 合并，便分离出 $`-w(H_N-\log N)`。由 $`H_N-\log N\to\gamma` 和{ref "shifted-log-gamma-series"}[平移后的级数]知 $`L_N(s)\to L(s)`。

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.logGammaEuler}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.logGammaEuler_eq}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.tendsto_logGammaEuler}

# 对数 Gamma 的 Euler 近似误差
%%%
tag := "log-gamma-euler-error"
file := "log-gamma-euler-error"
%%%

若 $`s\in D`，$`|s-1|\le R`，正整数 $`N` 满足 $`N+1\ge 2R`，则
$$`|L_N(s)-L(s)|\le \frac{R^2+R/2}{N}.`

利用 $`1/k^2\le 1/(k-1)-1/k` 逐项相消，得到级数尾部的界 $`R^2/N`。其余 $`R/(2N)` 来自调和数估计 $`0<H_N-\log N-\gamma<1/(2N)`。两项都无需引入到割线的最小距离。例如 $`R=1` 时，只要 $`N\ge1500` 即可把误差控制在 $`10^{-3}` 以内。

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.norm_reciprocalGammaLogTerm_tail_le}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.norm_logGammaEuler_sub_le}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.tendstoUniformlyOn_logGammaEuler}

# 对数 Gamma 的 Stirling 恒等式
%%%
tag := "log-gamma-stirling-identity"
file := "log-gamma-stirling-identity"
%%%

在割平面上记
$$`M(s)=(s-\tfrac12)\log s-s+\tfrac12\log(2\pi).`
取{ref "normalized-log-gamma"}[在正实轴取实值的分支]，则 $`L(s)=M(s)+\Omega(s)`。证明先在正实轴上使用实 Stirling 公式，再分别验证等式两端的全纯性并延拓。因此对虚部的等式也精确成立。

对余项积分反复分部积分，保留每次产生的边界项，得到带周期 Bernoulli 核积分的任意阶等式。

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.logGammaMain}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.logGamma_eq_stirling}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.logGamma_stirling_expansion}

# 奇次逆幂截断与首个舍去项
%%%
tag := "log-gamma-odd-power-truncation"
file := "log-gamma-odd-power-truncation"
%%%

记 $`c_j=B_{2j+2}/((2j+1)(2j+2))`。由于大于一的奇数阶 Bernoulli 数为零，保留 $`m` 个非零修正项得到
$$`A_m(s)=M(s)+\sum_{j=0}^{m-1}c_j s^{-2j-1}.`

当 $`m=0` 时只有主项。依次加入的前三项是 $`1/(12s)`、$`-1/(360s^3)` 和 $`1/(1260s^5)`。写 $`\varphi=\arg s`，则
$$`|L(s)-A_m(s)|\le \frac{|c_m|}{|s|^{2m+1}}\left(1+\cos^{-2m-2}(\varphi/2)\right).`
在固定扇形 $`|\varphi|\le\pi-\delta` 内，括号里的因子只需用 $`m,\delta` 控制。

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.logGammaApprox}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.logGammaApprox_eq}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.logGamma_eq_approx_sub_integral}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.norm_logGamma_sub_approx_le}

# 各阶 Stirling 展开与扇形余项
%%%
tag := "all-orders-stirling"
file := "all-orders-stirling"
%%%

在割平面 $`s\in\mathbb C\setminus(-\infty,0]` 上取 $`-\pi<\arg s<\pi`，并取正实轴上为实数的 $`\log\Gamma(s)` 分支。写成

$$`\log\Gamma(s)=\left(s-\tfrac12\right)\log s-s+\tfrac12\log(2\pi)+\Omega(s).`

记 $`B_j(x)` 为 Bernoulli 多项式，$`B_j=B_j(0)`。对任意整数 $`m\ge0`，取 $`c=\cos(\arg s/2)>0`，前 $`m` 项给出

$$`\Omega(s)=\sum_{j=1}^{m}\frac{B_{2j}}{2j(2j-1)s^{2j-1}}+R_m(s),\qquad
 |R_m(s)|\le\frac{|B_{2m+2}|(1+c^{-2m-2})}{(2m+2)(2m+1)|s|^{2m+1}}.`

例如保留 $`1/(12s)` 时，下一项是 $`-1/(360s^3)`。在任一固定扇形 $`|\arg s|\le\pi-\delta` 中，$`c` 有正下界，所以这里的三次误差对角度一致。

{docstring stirlingCoefficient_eq_bernoulli}

{docstring complex_gamma_stirling_expansion}

{docstring norm_stirlingRemainder_sub_expansion_le}

对数导数 $`\psi(s)=\Gamma'(s)/\Gamma(s)` 的前两项是 $`\log s-1/(2s)`。接下来的 $`m` 项为 $`-\sum_{j=1}^m B_{2j}/(2j s^{2j})`，其余项满足

$$`|R_m^\prime(s)|\le \frac{|B_{2m+2}|(1+c^{-2m-3})}{(2m+2)|s|^{2m+2}}.`

{docstring digamma_stirling_expansion}

{docstring norm_digamma_sub_expansion_le}

两种展开都来自同一族绝对收敛的积分。令 $`b_j(u)=B_j(\{u\})/j!`，则逐次分部积分给出

$$`I_{j,q}(s)=\int_0^\infty\frac{b_j(u)}{(s+u)^q}\,du
=-\frac{b_{j+1}(0)}{s^q}+qI_{j+1,q+1}(s)\qquad(j\ge1,\ q\ge2).`

偶阶周期 Bernoulli 核的绝对值在整数处取到最大值。将这个最优上界与 $`|s+u|\ge c(|s|+u)` 结合，就能在每一步保留余项对角度和阶数的显式依赖。

{docstring AnalyticNumberTheory.AnalyticTools.Summation.abs_bernoulliKernel_even_le}

{docstring stirlingBernoulliIntegral_step}

{docstring norm_stirlingBernoulliIntegral_le}

# 把首个舍去项并入 Bernoulli 积分
%%%
tag := "stirling-difference-integral"
file := "stirling-difference-integral"
%%%

设 $`b_j(u)=B_j(\{u\})/j!`。为同时处理对数 Gamma 及其导数，分别指定核的阶数 $`j` 和正整数 $`p`，记
$$`D_{j,p}(s)=\int_0^\infty\frac{b_j(0)-b_j(u)}{(u+s)^{p+1}}\,du.`
在割平面上，常数项的积分等于 $`b_j(0)/(ps^p)`。把这项从积分中分离出来，便可在两种余项表示间转换。合并后，偶阶核差有固定符号，可以避免分别估计两项造成的损失。

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.integral_inv_shift_pow}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.stirlingDifference}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.integrableOn_stirlingDifference}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.stirlingDifference_eq}

# 偶阶 Bernoulli 积分的两步递推
%%%
tag := "even-bernoulli-remainder-recurrence"
file := "even-bernoulli-remainder-recurrence"
%%%

对正整数 $`m,p`，从 $`b_{2m}(u)` 出发连续分部积分两次。由于 $`b_{2m+1}(0)=0`，第一次的边界项消失，第二次给出
$$`\int_0^\infty\frac{b_{2m}(u)}{(u+s)^{p+1}}\,du
=-(p+1)(p+2)D_{2m+2,p+2}(s).`
这里 $`m\ge1` 很重要，一阶 Bernoulli 核在整数处的值是 $`-1/2`。

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.even_stirlingBernoulliIntegral_eq_difference}

# 正实轴上的 Bernoulli 余项符号
%%%
tag := "stirling-remainder-strict-sign"
file := "stirling-remainder-strict-sign"
%%%

固定 $`x>0`。当 $`m\ge1` 时，$`(-1)^{m+1}(b_{2m}(0)-b_{2m}(u))\ge0`。只保留第一段 $`0\le u\le1`，并以 $`(1+x)^{p+1}` 替换分母。由一个周期内 $`b_{2m}` 的积分为零得到
$$`(-1)^{m+1}D_{2m,p}(x)\ge\frac{|b_{2m}(0)|}{(1+x)^{p+1}}>0.`
这一步解释了为什么截断余项不会恰好为零。

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.stirlingDifferenceReal}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.stirlingDifference_ofReal}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.integrableOn_stirlingDifferenceReal}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.stirlingDifferenceReal_lower}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.stirlingDifferenceReal_sign}

# 用相邻两阶包围积分余项
%%%
tag := "stirling-remainder-between-orders"
file := "stirling-remainder-between-orders"
%%%

由{ref "even-bernoulli-remainder-recurrence"}[两步递推]得到
$$`D_{2m,p}(x)=\frac{b_{2m}(0)}{px^p}+(p+1)(p+2)D_{2m+2,p+2}(x).`
等式左侧与第一项同号，而最后一项带相反的严格符号。因此
$$`0<|D_{2m,p}(x)|<\frac{|b_{2m}(0)|}{px^p}.`

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.stirlingDifferenceReal_step}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.abs_stirlingDifferenceReal_lt}

# 用正实轴积分控制复余项
%%%
tag := "stirling-real-axis-comparison"
file := "stirling-real-axis-comparison"
%%%

写 $`s=\rho e^{i\varphi}`，其中 $`|\varphi|<\pi`。对 $`u\ge0` 有 $`|u+s|\ge(u+\rho)\cos(\varphi/2)`。由于偶阶核差在积分区间上不变号，取绝对值后可以和正实数 $`\rho` 处的积分比较，
$$`|D_{2m,p}(s)|\le \frac{|D_{2m,p}(\rho)|}{\cos^{p+1}(\varphi/2)}
<\frac{|b_{2m}(0)|}{p\rho^p\cos^{p+1}(\varphi/2)}.`
最后一步使用{ref "stirling-remainder-between-orders"}[实轴上的严格上界]。

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.norm_stirlingDifference_le_real}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.norm_stirlingDifference_lt}

# 对数 Gamma 和 digamma 的精确截断误差
%%%
tag := "exact-stirling-truncation-errors"
file := "exact-stirling-truncation-errors"
%%%

记 $`A_m(s)` 为{ref "log-gamma-odd-power-truncation"}[保留前 m 个奇次逆幂的近似]，令
$$`P_m(s)=\log s-\frac1{2s}-\sum_{j=0}^{m-1}\frac{B_{2j+2}}{(2j+2)s^{2j+2}}.`
两种余项由同一个核给出，
$$`L(s)-A_m(s)=(2m+1)!\,D_{2m+2,2m+1}(s),`
$$`\psi(s)-P_m(s)=-(2m+2)!\,D_{2m+2,2m+2}(s).`
导数使分母次数增加一，还带来负号。这些等式包括 $`m=0` 的空和情形。

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.logGamma_sub_approx_eq_difference}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.digammaApprox}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.digamma_sub_approx_eq_difference}

# Stirling 展开的严格扇形误差界
%%%
tag := "strict-stirling-sector-bounds"
file := "strict-stirling-sector-bounds"
%%%

令 $`c_m=B_{2m+2}/((2m+1)(2m+2))`，$`q=\cos(\arg s/2)`。应用{ref "stirling-real-axis-comparison"}[实轴比较]可得
$$`|L(s)-A_m(s)|<\frac{|c_m|}{|s|^{2m+1}q^{2m+2}},\qquad
|\psi(s)-P_m(s)|<\frac{(2m+1)|c_m|}{|s|^{2m+2}q^{2m+3}}.`
与分开估计常数和周期项得到的 $`1+q^{-k}` 相比，角度因子改进为 $`q^{-k}`。对正实数 $`s`，它恰好等于一。

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.norm_logGamma_sub_approx_lt}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.norm_digamma_sub_approx_lt}

# 正实轴上的首个舍去项法则
%%%
tag := "stirling-first-omitted-term-rule"
file := "stirling-first-omitted-term-rule"
%%%

对所有 $`x>0` 和非负整数 $`m`，存在 $`0<\theta<1` 使
$$`\log\Gamma(x)-A_m(x)=\theta\,\frac{c_m}{x^{2m+1}}.`
因此真值严格位于相邻两次截断之间。对 $`\psi(x)` 也成立相同的法则，首个舍去项改为 $`-(2m+1)c_m/x^{2m+2}`。两个比例系数可以不同。

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.stirlingDifferenceReal_eq_fraction}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.realLogGammaApprox}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.logGammaApprox_ofReal}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.real_logGamma_sub_approx_eq_fraction}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.digamma_sub_approx_eq_fraction}

# 阶乘对数的严格 Stirling 双边界
%%%
tag := "strict-log-factorial-bounds"
file := "strict-log-factorial-bounds"
%%%

设 $`N\ge1` 为整数，记 $`F(N)=(N+\tfrac12)\log N-N+\tfrac12\log(2\pi)`。由 $`N!=N\Gamma(N)`，阶乘对数与 $`F(N)` 的差就是实轴上 $`N` 处的 Stirling 余项。故存在 $`0<\theta<1` 使
$$`\log(N!)=F(N)+\frac{\theta}{12N}.`
再使用下一阶系数 $`-1/360`，便把区间宽度缩短到 $`1/(360N^3)`，
$$`F(N)+\frac1{12N}-\frac1{360N^3}<\log(N!)<F(N)+\frac1{12N}.`

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.stirlingCoefficient_first_two}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.logFactorialMain}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.log_factorial_sub_main}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.stirlingRemainderReal_between}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.stirlingRemainderReal_cubic_lower}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.log_factorial_eq_stirling_fraction}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.log_factorial_between}

# 复数辐角与高度的符号
%%%
tag := "argument-at-both-ends-of-a-strip"
file := "argument-at-both-ends-of-a-strip"
%%%

设 $`s=\sigma+it`，$`t\ne0`。无论 $`\sigma` 正负，都可从虚轴开始量角，得到
$$`\arg s=\frac{t}{|t|}\frac{\pi}{2}-\arctan\frac{\sigma}{t},\qquad
\log|s|-\log|t|=\frac12\log(1+\sigma^2/t^2).`
这样写无需在 $`\sigma=0` 处分情况。固定 $`a\le\sigma\le b` 后，两式右端的修正项分别是 $`O(1/|t|)` 和 $`O(1/t^2)`。

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.arg_add_mul_I_of_ne_zero}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.log_norm_add_mul_I_sub_log_abs}

# Gamma 函数的连续相位
%%%
tag := "gamma-continuous-phase"
file := "gamma-continuous-phase"
%%%

用{ref "normalized-log-gamma"}[归一化的对数]定义连续相位 $`\Im L(\sigma+it)`，取主项
$$`\Phi(\sigma,t)=t\log|t|-t+(\sigma-\tfrac12)\frac{\pi t}{2|t|}.`

令 $`M=\max(|a|,|b|)`。在 $`a\le\sigma\le b`、$`|t|\ge1` 时，
$$`|\Im L(\sigma+it)-\Phi(\sigma,t)|\le
\frac{(M+1/2)M+M^2/2+(4M^2+5)/12}{|t|}.`
分子中三项依次来自反正切、对数和 Stirling 余项。特别地，在 $`\sigma=1/2` 上，两个方向的常数相位都消失。

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.gammaStripPhase}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.logGamma_im_sub_phase}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.gammaStripPhaseConst}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.abs_logGamma_im_sub_phase_le}

# 竖直带中的 Gamma 振幅
%%%
tag := "gamma-strip-amplitude"
file := "gamma-strip-amplitude"
%%%

从 $`\Re L(s)=\log|\Gamma(s)|` 出发，取振幅主项
$$`A(\sigma,t)=\sqrt{2\pi}\,e^{-\pi|t|/2}|t|^{\sigma-1/2}.`
当 $`t\ne0` 时 $`A>0`。在固定竖直带内且 $`|t|\ge1` 时，$`\Re L(s)-\log A(\sigma,t)` 由仅依赖带宽和位置的常数乘 $`1/|t|` 控制。

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.gammaStripAmplitude}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.gammaStripAmplitude_pos}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.log_gammaStripAmplitude}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.abs_logGamma_re_sub_log_amplitude_le}

# 复对数 Gamma 的竖带渐近式
%%%
tag := "complex-log-gamma-in-vertical-strips"
file := "complex-log-gamma-in-vertical-strips"
%%%

将{ref "gamma-strip-amplitude"}[振幅]和{ref "gamma-continuous-phase"}[连续相位]合为 $`W=\log A+i\Phi`。对 $`a\le\sigma\le b`、$`|t|\ge1`，存在显式的 $`C=C(a,b)>0` 使
$$`|L(\sigma+it)-W(\sigma,t)|\le C/|t|.`
对 $`W` 取指数得到 $`G=Ae^{i\Phi}`。振荡因子的模为一，因此 $`|G|=A`。

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.logGammaStripMain}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.logGammaStripConst}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.logGammaStripConst_pos}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.norm_logGamma_sub_strip_main_le}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.gammaStripMain}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.exp_logGammaStripMain}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.norm_gammaStripMain}

# 保留振荡因子的复 Stirling 公式
%%%
tag := "complex-stirling-in-vertical-strips"
file := "complex-stirling-in-vertical-strips"
%%%

设 $`G(\sigma,t)=A(\sigma,t)e^{i\Phi(\sigma,t)}`。用{ref "complex-log-gamma-in-vertical-strips"}[对数误差] $`z=L-W` 分别表示两个商，得到
$$`\frac{\Gamma(\sigma+it)}{G(\sigma,t)}=e^z,\qquad
\frac{G(\sigma,t)}{\Gamma(\sigma+it)}=e^{-z}.`

在 $`a\le\sigma\le b`、$`|t|\ge1` 时，两个商与 $`1` 的距离都不超过 $`(e^C+1)C/|t|`。由此得到 $`|t|\to\infty` 时对 $`\sigma` 的一致收敛。这里在 Lean 中使用 `cobounded ℝ`，即只要求估计在某个有界区间外成立，从而同时处理正负两个方向。

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.gammaStripRelativeConst}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.norm_Gamma_div_strip_main_sub_one_le}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.norm_strip_main_div_Gamma_sub_one_le}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.tendstoUniformlyOn_Gamma_div_strip_main}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.tendstoUniformlyOn_strip_main_div_Gamma}

# 竖直带中 Gamma 模长的双边界
%%%
tag := "gamma-modulus-in-vertical-strips"
file := "gamma-modulus-in-vertical-strips"
%%%

取绝对值消去振荡因子后，得到
$$`|\Gamma(\sigma+it)|=\sqrt{2\pi}\,e^{-\pi|t|/2}|t|^{\sigma-1/2}(1+O_{a,b}(|t|^{-1})).`
用指数形式保留误差可在 $`|t|\ge1` 的整个范围内得到严格为正的下界。例如在固定竖线上比较两个不同高度，指数衰减决定主要尺度，幂因子则依赖实部。

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.norm_stirlingRemainder_strip_le}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.stirlingStripErrorConst}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.norm_complex_gamma_strip_log_error_le}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.norm_complex_gamma_strip_asymptotic_explicit}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.norm_complex_gamma_strip_bounds}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.norm_complex_gamma_strip_tendsto_one}

# Gamma 倒数在竖直带中的增长
%%%
tag := "reciprocal-gamma-in-vertical-strips"
file := "reciprocal-gamma-in-vertical-strips"
%%%

倒数的主项有指数增长。若 $`a\le\sigma\le b`，当 $`|t|\to\infty` 时一致地有
$$`\frac{1}{|\Gamma(\sigma+it)|}=
\frac{e^{\pi|t|/2}}{\sqrt{2\pi}}\,|t|^{1/2-\sigma}
\left(1+O_{a,b}(|t|^{-1})\right).`

由 $`\big||u|-1\big|\le |u-1|`，取 $`u=G/\Gamma` 即可直接使用{ref "complex-stirling-in-vertical-strips"}[复数相对误差界]。

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.inv_gammaStripAmplitude}

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.abs_inv_norm_Gamma_div_sub_one_le}

# 从递推公式得到竖直带上的快速衰减
%%%
tag := "gamma-recurrence-rapid-decay"
file := "gamma-recurrence-rapid-decay"
%%%

当 $`\Re s>0` 时，积分表示给出 $`|\Gamma(s)|\le\Gamma(\Re s)`。在任一固定带 $`a\le\Re s\le b` 上，选取足够大的整数 $`k\ge m` 使 $`a+k>0`。递推公式的每一个因子都满足 $`|s+j|\ge|\Im s|`，故对 $`|t|\ge1` 有
$$`|t|^m|\Gamma(s)|\le|\Gamma(s+k)|\le\max_{a+k\le u\le b+k}\Gamma(u).`

若原带已在右半平面内，还可用连续性补上低处的紧矩形。

{docstring AnalyticNumberTheory.AnalyticTools.norm_Gamma_le_real}

{docstring AnalyticNumberTheory.AnalyticTools.norm_Gamma_strip_rapid_decay}

{docstring AnalyticNumberTheory.AnalyticTools.norm_Gamma_positive_strip_weight}

# Gamma 与倒数的增长阶
%%%
tag := "gamma-signed-vertical-order"
file := "gamma-signed-vertical-order"
%%%

任意高次幂都可用于加权控制 $`\Gamma(x+it)`，所以每条竖线上都有 $`\mu_\Gamma(x)=-\infty`。又因 $`|t|\ge1` 时 $`x+it` 不会是非正整数，Gamma 函数在这些点非零。由{ref "signed-order-inversion"}[快速衰减函数的倒数]即得
$$`\mu_{1/\Gamma}(x)=+\infty.`

{docstring AnalyticNumberTheory.AnalyticTools.signedVerticalOrder_Gamma}

{docstring AnalyticNumberTheory.AnalyticTools.signedVerticalOrder_inv_Gamma}

# 反射 Gamma 因子的统一渐近式
%%%
tag := "reflected-gamma-strip-asymptotic"
file := "reflected-gamma-strip-asymptotic"
%%%

在固定竖直带内令 $`s=\sigma+it`，$`|t|\ge2`，$`\delta=0,1`。Stirling 展开中的指数衰减在商中抵消，留下
$$`\frac{|\Gamma_{\mathbb R}(1-s+\delta)|}{|\Gamma_{\mathbb R}(s+\delta)|}
=\left(\frac{|t|}{2\pi}\right)^{1/2-\sigma}e^r,\qquad |r|\le C/|t|.`
同一个常数适用于两种奇偶性和正负两个高度方向。

{docstring reflectedGammaReal_log_error}

# digamma 函数与最近的极点
%%%
tag := "digamma-pole-distance"
file := "digamma-pole-distance"
%%%

记 $`\psi(s)=\Gamma'(s)/\Gamma(s)`，并令 $`d(s)=\min_{n\ge0}|s+n|`。在每个极点以外，$`d(s)>0`，而且最小值总由某个非正整数实现。对所有这些 $`s`，有统一估计

$$`|\psi(s)|\le\frac1{d(s)}+5\log(|s|+2)+\pi+6+\log 2.`

例如在 $`s=-7+it`、$`t\ne0` 时，最近的极点是 $`-7`，距离项恰为 $`1/|t|`。在右半平面 $`\Re s\ge1`，由{ref "all-orders-stirling"}[Stirling 公式]直接得到 $`|\psi(s)|\le\log|s|+\pi+2`。

{docstring exists_poleDistance_eq_norm}

{docstring norm_digamma_le_log_of_one_le_re}

{docstring norm_digamma_le_poleDistance_inv_add_log}

为把右半平面的结果传回 $`s`，取 $`N=\lceil |s|+1\rceil`，使用递推式 $`\psi(s+N)-\psi(s)=\sum_{j=0}^{N-1}(s+j)^{-1}`。在这段有限和里挑出距离最近的一项 $`k`。由三角不等式，其他每项都有 $`|j-k|\le 2|s+j|`。分别对 $`k` 的左右两侧求和，得到

$$`\sum_{j=0}^{N-1}\frac1{|s+j|}\le\frac1{d(s)}+4H_N,\qquad H_N=\sum_{j=1}^N\frac1j.`

这也解释了全平面估计中距离项的系数为何可以取一。

{docstring AnalyticNumberTheory.AnalyticTools.sum_inv_norm_add_nat_le}
