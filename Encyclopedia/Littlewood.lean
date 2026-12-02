import AnalyticNumberTheory.PrimeDistribution.VinogradovKorobovPNT
import AnalyticNumberTheory.PrimeDistribution.ImprovedPrimeNumberTheorem
import AnalyticNumberTheory.RiemannZeta.Littlewood
import AnalyticNumberTheory.RiemannZeta.LogDerivativeDiskScale
import AnalyticNumberTheory.RiemannZeta.HighLogDerivative
import VersoManual

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.ExponentialSums

#doc (Manual) "ζ 函数的 Littlewood 与 Vinogradov–Korobov 无零区" =>
%%%
tag := "littlewood-zero-free"
file := "littlewood-zero-free"
%%%

{index}[Littlewood 无零区]给定任意常数 $`B>0`，存在依赖于 $`B` 的高度，从这个高度起有

$$`\zeta(\sigma+it)\ne0\qquad\left(\sigma\ge1-\frac{B}{\log|t|}\right).`

经典对数无零区给出一个固定的宽度系数。在这里，这个系数可以预先取得任意大，代价是起始高度随之改变。将此结论与{ref "zero-density"}[无对数损失的零密度估计]结合，可以推出{ref "hoheisel-prime-intervals"}[固定幂长区间内的素数渐近式]。

{docstring littlewood_zero_free}

# 任意阶的对数相位差分
%%%
tag := "higher-logarithmic-sums"
file := "logarithmic-sums"
%%%

记 $`e(u)=\exp(2\pi i u)`。给定正整数 $`J`，只要 $`M\le|\tau|^2` 且 $`|\tau|\le M^J`，就在整个二倍区间以及每个初段上有

$$`\left|\sum_{M<n\le b} e(\tau\log n)\right|\le C_J M^{1-\kappa_J},\qquad M\le b\le2M,`

其中 $`\kappa_J>0`。高度与长度的比例决定需要做多少次差分。给定正步长，反复使用中值定理，可把混合差分写成步长的乘积乘以中间一点的高阶导数。对二阶导数施行这个公式，就能在差分树最末端应用 van der Corput 二阶导数估计。

{docstring iterForwardDiff_mean_value}

{docstring logarithmic_block_power_saving}

# 从指数和到无零区
%%%
tag := "littlewood-strip-growth"
file := "strip-growth"
%%%

把 ζ 的有限 Dirichlet 和按二的幂分段。短段用绝对值估计，其余段用上述相消界，再由分部求和乘回实部权重。对任意 $`\varepsilon>0`，可以选取 $`0<\eta\le1/4`，使充分大的 $`T`、$`1-\eta\le\sigma\le2`、$`T\le|t|\le3T` 满足

$$`|\zeta(\sigma+it)|\le T^{\varepsilon\eta}.`

在宽度为 $`\eta` 的圆盘上估计对数导数，再用 $`3+4\cos u+\cos(2u)\ge0`，便可排除紧靠直线 $`\sigma=1` 的零点。

{docstring littlewood_strip_growth}

# 素数定理中的误差
%%%
tag := "pnt-arbitrary-exponential"
file := "prime-number-theorem"
%%%

Littlewood 无零区改变了{ref "prime-counting"}[素数定理]误差界中的常数。对每一个预先给定的 $`d>0`，都有

$$`\psi(x)=x+O_d\!\left(xe^{-d\sqrt{\log x}}\right).`

对 $`\vartheta(x)-x` 和 $`\pi(x)-\operatorname{li}(x)` 也成立同阶估计。证明先为指定的 $`d` 选择显式公式的截断高度，并用无对数损失的密度界估计零点贡献。随后扣除高次素数幂，用分部求和转回素数个数。

{docstring AnalyticNumberTheory.PrimeDistribution.prime_number_theorem_arbitrary_exp}

# Vinogradov–Korobov 无零区
%%%
tag := "vinogradov-korobov-zero-free"
file := "vinogradov-korobov"
%%%

{index}[Vinogradov–Korobov 无零区]在高度 $`t\ge16`、$`1\le N\le t`、$`N\le M\le 2N` 时，{ref "vinogradov-mean-values"}[Vinogradov 平均值定理]给出一致的对数相位和估计

$$`\left|\sum_{N<n\le M}n^{it}\right|
\le CN\exp\!\left(-c\frac{(\log N)^3}{(\log t)^2}\right).`

{docstring vinogradov_logarithmic_block}

对 $`0\le\eta\le1/4`、$`\sigma\ge1-\eta` 和 $`|t|\ge16`，按长度分段估计 Dirichlet 和，并将实部权重与分段相消相平衡，可得 $`|\zeta(\sigma+it)|\le D(1+\log |t|)\exp(K\eta^{3/2}\log|t|)`。把此界代入圆盘上的对数导数估计，可证存在常数 $`b>0`，使所有充分大的 $`|t|` 满足

$$`\zeta(\sigma+it)\ne0\qquad\left(\sigma\ge 1-\frac{b}{(\log |t|)^{2/3}(\log\log |t|)^{1/3}}\right).`

{docstring vinogradovKorobov_strip_growth}

{docstring vinogradovKorobov_zero_free}

在{ref "prime-counting"}[素数定理]中，记 $`E(x)=(\log x)^{3/5}(\log\log x)^{-1/5}`。取适当的截断高度，零点和与截断误差同时降到 $`O(xe^{-dE(x)})`。对某个常数 $`d>0`，三个计数函数都有这个误差阶，主项分别是 $`x`、$`x` 和对数积分 $`\operatorname{li}(x)`。

{docstring AnalyticNumberTheory.PrimeDistribution.psi_error_vinogradovKorobov}

{docstring AnalyticNumberTheory.PrimeDistribution.theta_error_vinogradovKorobov}

{docstring AnalyticNumberTheory.PrimeDistribution.primePi_error_vinogradovKorobov}

# 对数导数估计所需的圆盘尺度
%%%
tag := "logarithmic-derivative-disk-scale"
file := "logarithmic-derivative-disk-scale"
%%%

令 $`L=\log T`、$`\ell=\log L`、$`h=\ell^2/L`。给定任意 $`b>0`，当 $`T` 充分大时，在整个 $`T/2\le v\le2T` 中都有
$$`h(\log v)^{2/3}(\log\log v)^{1/3}\le b,\qquad h^{3/2}\log T\le1.`
第一式使圆盘伸入临界带的部分仍处于无零区内。第二式控制 Vinogradov–Korobov 增长估计中的指数，因此圆盘上的最大模可以用 $`\log T` 的固定次幂控制。

{docstring AnalyticNumberTheory.RiemannZeta.logDerivativeDiskScale}

{docstring AnalyticNumberTheory.RiemannZeta.eventually_logDerivativeDiskScale}

# 一线右侧的 ζ 对数导数
%%%
tag := "sublogarithmic-zeta-logarithmic-derivative"
file := "sublogarithmic-zeta-logarithmic-derivative"
%%%

在 $`\sigma\ge1` 的整个闭半平面，有一致的大高度估计
$$`\left|\frac{\zeta'}{\zeta}(\sigma+it)\right|\ll\frac{\log |t|}{\log\log |t|}.`
取 $`T=|t|` 及上一节的 $`h`，以 $`1+h+it` 为中心作半径为 $`2h` 的无零圆盘。圆盘内 $`|\zeta(w)/\zeta(1+h+it)|\le(\log T)^4`。由 Landau 的圆盘估计，内圆盘上的导数界为 $`24(\log\log T)/h`。再往右用绝对收敛的欧拉级数，两个范围合起来包括直线 $`\sigma=1`。

{docstring AnalyticNumberTheory.RiemannZeta.eventually_zeta_logDerivative_disk}

{docstring AnalyticNumberTheory.RiemannZeta.norm_logDeriv_riemannZeta_high_le_log_div_loglog}
