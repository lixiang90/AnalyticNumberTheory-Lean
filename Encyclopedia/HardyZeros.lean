import AnalyticNumberTheory.RiemannZeta.HardyTheorem
import AnalyticNumberTheory.RiemannZeta.HardyCompletedZeta
import AnalyticNumberTheory.RiemannZeta.HardyGammaAmplitude
import AnalyticNumberTheory.RiemannZeta.HardyCompletedStrip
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
