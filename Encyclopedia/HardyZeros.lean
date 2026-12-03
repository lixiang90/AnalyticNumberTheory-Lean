import AnalyticNumberTheory.RiemannZeta.HardyTheorem
import AnalyticNumberTheory.RiemannZeta.HardyCompletedZeta
import AnalyticNumberTheory.RiemannZeta.HardyGammaAmplitude
import AnalyticNumberTheory.RiemannZeta.HardyCompletedStrip
import AnalyticNumberTheory.RiemannZeta.HardyGammaVerticalPhase
import AnalyticNumberTheory.RiemannZeta.HardyPowerIntegrals
import AnalyticNumberTheory.RiemannZeta.HardyCompletionMoment
import AnalyticNumberTheory.AnalyticTools.RealIntegralSign
import AnalyticNumberTheory.RiemannZeta.HardyContourZeros
import VersoManual

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open AnalyticNumberTheory.RiemannZeta

#doc (Manual) "Hardy 定理与临界线上的零点" =>
%%%
tag := "hardy-critical-zeros"
file := "hardy-critical-zeros"
%%%

{index}[Hardy 定理]存在任意高的正实数 $`t` 使 $`\zeta(1/2+it)=0`。库中证明了一个带区间的结论。对每个充分大的 $`T`，区间 $`[T,2T]` 中至少有一个这样的纵坐标。

{docstring eventually_exists_critical_zero_dyadic}

{docstring hardy_critical_zeros_infinite}

Hardy 函数 $`Z(t)` 是把 ζ 函数乘以一个模为一的相位后得到的实值函数。因此 $`|Z(t)|=|\zeta(1/2+it)|`。在区间 $`[T,2T]` 上，不取绝对值的一阶积分是 $`O(T^{3/4})`，而绝对值积分对于充分大的 $`T` 至少是 $`T/2`。

{docstring integral_hardyZ_dyadic_isBigO}

{docstring eventually_half_le_integral_abs_hardyZ}

若区间中没有零点，连续实函数 $`Z` 在整个区间保持同号。此时积分的绝对值必须等于绝对值的积分，这与上面两个估计矛盾。{ref "critical-second-moment"}[二阶矩公式]则给出了同一条直线上幅值的平方均值。

# Hardy 围道中的补全 ζ 函数
%%%
tag := "exponential-normalization-of-completed-zeta"
file := "exponential-normalization-of-completed-zeta"
%%%

设 $`\Lambda(s)=\pi^{-s/2}\Gamma(s/2)\zeta(s)`，并令 $`f(s)=e^{-\pi i(s-1/2)/4}\Lambda(s)`。指数因子的模为 $`e^{\pi t/4}`，恰好抵消 Gamma 因子在上半平面的指数衰减。反射公式成为 $`f(1-\bar s)=\overline{f(s)}`。在临界线上，$`f(1/2+it)` 等于实函数 $`Z(t)` 乘以一个正数。对 $`t\ge0` 有 $`|f(1/2+it)|\asymp(1+t)^{-1/4}|\zeta(1/2+it)|`。

{docstring AnalyticNumberTheory.RiemannZeta.hardyExponentialFactor}

{docstring AnalyticNumberTheory.RiemannZeta.hardyCompletedZeta}

{docstring AnalyticNumberTheory.RiemannZeta.norm_hardyExponentialFactor}

{docstring AnalyticNumberTheory.RiemannZeta.differentiableAt_hardyCompletedZeta}

{docstring AnalyticNumberTheory.RiemannZeta.hardyCompletedZeta_reflection}

{docstring AnalyticNumberTheory.RiemannZeta.hardyCompletedZeta_critical}

{docstring AnalyticNumberTheory.RiemannZeta.hardyCompletedZeta_critical_profile}

# 归一化 Gamma 因子的竖向振幅
%%%
tag := "vertical-amplitude-of-the-hardy-gamma-factor"
file := "vertical-amplitude-of-the-hardy-gamma-factor"
%%%

在固定竖带上，Stirling 公式给出归一化 Gamma 因子的主项振幅 $`A(\sigma)t^{(\sigma-1)/2}`，其中 $`A(\sigma)=\sqrt{2\pi}\,\pi^{-\sigma/2}2^{(1-\sigma)/2}`。相对误差为 $`O(1/t)`，常数可在整条竖带上统一选取。

{docstring AnalyticNumberTheory.RiemannZeta.hardyGammaFactor}

{docstring AnalyticNumberTheory.RiemannZeta.hardyGammaAmplitude}

{docstring AnalyticNumberTheory.RiemannZeta.hardyGammaAmplitude_pos}

{docstring AnalyticNumberTheory.RiemannZeta.hardyCompletedZeta_eq_gamma_mul_zeta}

{docstring AnalyticNumberTheory.RiemannZeta.norm_hardyGammaFactor_relative}

{docstring AnalyticNumberTheory.RiemannZeta.norm_hardyGammaFactor_strip}

# 补全 ζ 函数在对称竖带上的八分之一次幂界
%%%
tag := "eighth-power-bound-for-the-hardy-completion"
file := "eighth-power-bound-for-the-hardy-completion"
%%%

对 $`-1/4\le\sigma\le5/4`、$`t\ge1`，有 $`|f(\sigma+it)|\ll t^{1/8}`。在临界线至 $`9/8` 之间，将 Weyl 插值与 Gamma 振幅相乘。再向右可用 ζ 级数的绝对收敛界，向左则由关于临界线的反射得到同一估计。

{docstring AnalyticNumberTheory.RiemannZeta.norm_hardyCompletedZeta_strip}

# 截断区间上一致的 Hardy 相位估计
%%%
tag := "hardy-phase-on-truncated-intervals"
file := "hardy-phase-on-truncated-intervals"
%%%

固定 $`T>0`，让上端点 $`b` 在 $`[T,2T]` 中移动。相位 $`\theta(t)-t\log n` 的二阶导数为 $`1/(2t)`，故相应指数积分的模一致地不超过 $`48\sqrt T`。对上端点的一致性使后续分部积分可以引入随高度变化的振幅。

{docstring AnalyticNumberTheory.RiemannZeta.norm_integral_hardyPhase_sub_log_on_subinterval}

# 不同竖直线上的 Gamma 公共相位
%%%
tag := "common-phase-of-the-hardy-gamma-factor"
file := "common-phase-of-the-hardy-gamma-factor"
%%%

在每条固定竖线 $`\sigma>0` 上，归一化 Gamma 因子的辐角可写为 $`\theta(t)+\delta_\sigma(t)`，其中 $`\theta(t)=\tfrac{t}{2}\log(t/(2\pi))-\tfrac{t}{2}-\tfrac{\pi}{8}`，而 $`|\delta_\sigma(t)|\ll_\sigma t^{-1}`。与振幅估计相乘，得到复值主项 $`A(\sigma)t^{(\sigma-1)/2}e^{i\theta(t)}`，误差至多为主项模的 $`O_\sigma(t^{-1})` 倍。

{docstring AnalyticNumberTheory.RiemannZeta.hardyGammaFactor_vertical_phase}

{docstring AnalyticNumberTheory.RiemannZeta.norm_hardyGammaFactor_sub_main}

# 幂权 Hardy 相位与对数频率
%%%
tag := "power-weighted-hardy-oscillation"
file := "power-weighted-hardy-oscillation"
%%%

给相位因子乘以 $`t^p`，其中 $`p\ge0`。在每个对数频率处，分部积分给出上界 $`48(2T)^p\sqrt T`。当 $`\sigma>1` 时，可以对 $`\zeta(\sigma+it)` 的绝对收敛级数逐项使用此界，得到 $`\int_T^{2T}t^p e^{i\theta(t)}\zeta(\sigma+it)\,dt\ll_{p,\sigma}T^{p+1/2}`。

{docstring AnalyticNumberTheory.RiemannZeta.hardyPowerWave}

{docstring AnalyticNumberTheory.RiemannZeta.continuousAt_hardyPowerWave}

{docstring AnalyticNumberTheory.RiemannZeta.norm_integral_hardyPowerWave_mode}

{docstring AnalyticNumberTheory.RiemannZeta.norm_integral_hardyPowerWave_zeta}

# 补全函数的带符号一阶矩
%%%
tag := "signed-first-moment-of-the-hardy-completion"
file := "signed-first-moment-of-the-hardy-completion"
%%%

将归一化补全函数记为 $`f`。在 $`\sigma=5/4` 上，Gamma 振幅的幂为 $`p=1/8`，相位积分给出 $`|\int_T^{2T}f(5/4+it)\,dt|\ll T^{5/8}`。把积分路径移到临界线时，两条水平边长为 $`3/4`，每条边的贡献为 $`O(T^{1/8})`，因此临界线上的带符号矩仍为 $`O(T^{5/8})`。

{docstring AnalyticNumberTheory.RiemannZeta.norm_integral_hardyCompletedZeta_right}

{docstring AnalyticNumberTheory.RiemannZeta.norm_integral_hardyCompletedZeta_critical}

# 无零实值曲线的积分符号
%%%
tag := "integrals-of-real-nonvanishing-curves"
file := "integrals-of-real-nonvanishing-curves"
%%%

连续实函数在闭区间上处处非零时，由介值定理可知它在整个区间上同号。因此 $`\int_a^b|f(t)|\,dt=|\int_a^b f(t)\,dt|`。同一结论适用于取值于实轴的复曲线，且只要求函数在所讨论的闭区间上连续。

{docstring AnalyticNumberTheory.AnalyticTools.integral_abs_eq_abs_integral_of_nonvanishing}

{docstring AnalyticNumberTheory.AnalyticTools.integral_norm_eq_norm_integral_of_real_nonvanishing}

# Hardy 定理的双围道证明
%%%
tag := "hardy-zeros-by-two-contour-shifts"
file := "hardy-zeros-by-two-contour-shifts"
%%%

设临界线在 $`[T,2T]` 上没有零点。补全函数在此区间实值且同号，它的带符号矩界结合 Gamma 因子的下界，给出 $`\int_T^{2T}|\zeta(1/2+it)|\,dt\ll T^{7/8}`。另一方面，直接移动 ζ 的积分路径给出 $`\int_T^{2T}\zeta(1/2+it)\,dt=T+O(T^{1/4})`。当 $`T` 足够大时两式矛盾，故每个这样的二倍区间都有临界线零点，正虚部的临界线零点因而无穷多。

{docstring AnalyticNumberTheory.RiemannZeta.integral_norm_zeta_le_of_zero_free_critical_interval}

{docstring AnalyticNumberTheory.RiemannZeta.eventually_critical_zero_by_completed_contour}

{docstring AnalyticNumberTheory.RiemannZeta.infinite_critical_zeros_by_completed_contour}
