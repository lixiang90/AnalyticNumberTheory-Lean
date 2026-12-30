import AnalyticNumberTheory.DivisorProblems.DivisorExponent
import AnalyticNumberTheory.DivisorProblems.TruncatedVoronoi
import AnalyticNumberTheory.DivisorProblems.GaussCircleCubeRoot
import AnalyticNumberTheory.DivisorProblems.DirichletHyperbola
import AnalyticNumberTheory.AnalyticTools.CoprimeDivisorPart
import AnalyticNumberTheory.DivisorProblems.ConvolutionMeanRemainder
import AnalyticNumberTheory.DivisorProblems.DivisorPowerMeans
import AnalyticNumberTheory.DivisorProblems.DivisorCubeRoot
import AnalyticNumberTheory.DivisorProblems.ComplementaryDivisorCutoffs
import AnalyticNumberTheory.DivisorProblems.ReciprocalTotientConvolution
import AnalyticNumberTheory.DivisorProblems.ReciprocalTotientMoments
import AnalyticNumberTheory.DivisorProblems.ReciprocalTotientMeans
import AnalyticNumberTheory.DivisorProblems.ReciprocalTotientEulerProduct
import AnalyticNumberTheory.DivisorProblems.ReciprocalTotientTailBounds
import AnalyticNumberTheory.DivisorProblems.ReciprocalTotientAsymptotic
import AnalyticNumberTheory.DivisorProblems.WeightedDivisorHyperbola
import AnalyticNumberTheory.DivisorProblems.LinearReciprocalTotients
import AnalyticNumberTheory.DivisorProblems.QuadraticReciprocalTotients
import AnalyticNumberTheory.DivisorProblems.QuadraticTotientProfile
import AnalyticNumberTheory.DivisorProblems.QuadraticTotientAsymptotic
import AnalyticNumberTheory.DivisorProblems.LargeModulusTotients
import AnalyticNumberTheory.DivisorProblems.ReciprocalTotientPrimeConstant
import AnalyticNumberTheory.DivisorProblems.ReciprocalTotientConstantSign
import AnalyticNumberTheory.DivisorProblems.SmoothedReciprocalTotientConvolution
import AnalyticNumberTheory.DivisorProblems.LinearTotientProfile
import AnalyticNumberTheory.DivisorProblems.LinearTotientProfileCutoff
import AnalyticNumberTheory.DivisorProblems.LinearTotientScaleEstimate
import AnalyticNumberTheory.DivisorProblems.LinearTotientAsymptotic
import AnalyticNumberTheory.DivisorProblems.SmoothedTotientConstants
import AnalyticNumberTheory.DivisorProblems.OrderedFactorizations
import AnalyticNumberTheory.DivisorProblems.PowerFree
import AnalyticNumberTheory.DivisorProblems.OrderedDivisorFactors
import VersoManual

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open AnalyticNumberTheory.DivisorProblems

#doc (Manual) "双曲线下的格点与除数和" =>
%%%
tag := "divisor-sums"
file := "divisor-sums"
%%%

{index}[Dirichlet 双曲线法]把 $`ab\le N` 的正整数格点按乘积分类，每个 $`n\le N` 对应 $`d(n)` 个格点。令 $`u=\lfloor\sqrt N\rfloor`。每个格点至少有一个坐标不超过 $`u`，按两个坐标分别计数时，中央的 $`u\times u` 方块会被算两次。因此

$$`\sum_{n\le N}d(n)+u^2=2\sum_{a=1}^u\lfloor N/a\rfloor.`

{docstring sum_card_divisors_add_sqrt_sq}

以 $`N=10` 为例，$`u=3`，右端为 $`2(10+5+3)=36`，故除数个数的总和为 $`27`。将取整误差与调和和式结合，可得主项 $`x\log x+(2\gamma-1)x` 及以下余项界。

{docstring abs_divisorError_le_of_one_le}

若要研究余项中的抵消，可以保留每个取整误差的符号。令 $`\psi(t)=\{t\}-1/2`，则除数余项与 $`-2\sum_{d\le\sqrt x}\psi(x/d)` 的差至多为八。这个约化把改进余项的任务化为估计一个振荡和。

{docstring abs_divisorError_add_two_sum_sawtooth_le}

在二进区间 $`D<n\le 2D` 上，相位 $`A/n` 的二阶导数 $`2A/n^3` 在端点之间只相差常数倍。van der Corput 二阶导数估计因此可以一致地用于该区间的任一子区间。

{docstring norm_sum_reciprocal_phase_le}

将锯齿函数夹在两个有限 Fourier 和之间，再逐频率使用二阶导数估计，可以把每个二进区间的贡献控制在 $`O(x^{1/3})` 内。从一到 $`\sqrt x` 共有 $`O(\log x)` 个区间，包括末尾可能不完整的一段。合起来便将双曲线法的平方根误差改进到

$$`\Delta(x)=O\bigl(x^{1/3}\log x\bigr).`

{docstring abs_divisorError_le_cubeRoot_mul_log}

# 实数截点两侧的互补因子
%%%
tag := "complementary-divisors-at-real-cutoffs"
file := "complementary-divisors-at-real-cutoffs"
%%%

固定正整数 $`n\le x` 和实数 $`Q>0`。把 $`q\mid n` 对应到 $`l=n/q`，就把 $`Q<q\le x` 精确地改写为 $`1\le l\le x/Q` 且 $`lQ<n`。因子互换为双射，截点取整数时也保留了严格不等号。

{docstring AnalyticNumberTheory.DivisorProblems.card_large_divisors_eq_complementary}

# 有界部分和因子的卷积平均
%%%
tag := "convolution-linear-mean-remainder"
file := "convolution-linear-mean-remainder"
%%%

设 $`|f(n)|,|g(n)|\le1`。假定对 $`t\ge0` 有 $`|\sum_{n\le t}f(n)|\le B` 和 $`|\sum_{n\le t}g(n)-Dt|\le E`，并且对 $`t\ge1` 有 $`|\sum_{n\le t}f(n)/n-L|\le K/t`。则对每个 $`x\ge1`，

$$`\left|\sum_{n\le x}(f*g)(n)-DLx\right|\le (E+2B+|D|K)\sqrt x.`

在双曲线 $`dm=x` 的一侧，把 $`g` 的部分和换成 $`Dx/d`，共付出至多 $`E\sqrt x` 的误差。另一侧只出现两个 $`f` 部分和的差，贡献至多 $`2B\sqrt x`。最后把 $`\sum_{d\le\sqrt x}f(d)/d` 补到 $`L`，得到第三项。

{docstring norm_partialSum_convolution_sub_linear_le}

# 欧拉函数倒数的因子展开
%%%
tag := "inverse-totients-as-a-divisor-convolution"
file := "inverse-totients-as-a-divisor-convolution"
%%%

令 $`w(d)=\mu(d)^2/\varphi(d)`。比较素数幂处的取值可得 $`n/\varphi(n)=\sum_{d\mid n}w(d)`。对 $`n` 求和并交换因子与互补因子，便将欧拉函数倒数的部分和写为 $`\sum_{d\le N}(w(d)/d)H_{\lfloor N/d\rfloor}`。

{docstring AnalyticNumberTheory.DivisorProblems.reciprocalTotientWeight}

{docstring AnalyticNumberTheory.DivisorProblems.reciprocalTotientWeight_multiplicative}

{docstring AnalyticNumberTheory.DivisorProblems.reciprocalTotientWeight_apply}

{docstring AnalyticNumberTheory.DivisorProblems.sum_reciprocalTotientWeight_divisors}

{docstring AnalyticNumberTheory.DivisorProblems.sum_inv_totient_eq_harmonic_convolution}

# 平方自由因子权的对数矩
%%%
tag := "inverse-totient-logarithmic-moment"
file := "inverse-totient-logarithmic-moment"
%%%

归一化系数 $`g(d)=w(d)/d` 非负且积性。每个素数仅在一次幂处贡献非常数项，这给出 $`\sum_d g(d)(1+\log d)<\infty`，足以在调和和中逐项取极限。

{docstring AnalyticNumberTheory.DivisorProblems.reciprocalTotientCoefficient}

{docstring AnalyticNumberTheory.DivisorProblems.reciprocalTotientWeight_nonneg}

{docstring AnalyticNumberTheory.DivisorProblems.reciprocalTotientCoefficient_nonneg}

{docstring AnalyticNumberTheory.DivisorProblems.reciprocalTotientCoefficient_mul}

{docstring AnalyticNumberTheory.DivisorProblems.summable_reciprocalTotientCoefficient_log}

{docstring AnalyticNumberTheory.DivisorProblems.summable_reciprocalTotientCoefficient}

# 欧拉函数倒数平均的常数项
%%%
tag := "constant-term-in-the-inverse-totient-mean"
file := "constant-term-in-the-inverse-totient-mean"
%%%

设 $`A=\sum_d g(d)`，$`B=\sum_d g(d)(\gamma-\log d)`。对实数截点 $`x\to\infty`，有 $`\sum_{n\le x}1/\varphi(n)-A\log x\to B`。同一系数 $`A` 还是 $`n/\varphi(n)` 的算术平均值。

{docstring AnalyticNumberTheory.DivisorProblems.reciprocalTotientMass}

{docstring AnalyticNumberTheory.DivisorProblems.reciprocalTotientConstant}

{docstring AnalyticNumberTheory.DivisorProblems.one_le_reciprocalTotientMass}

{docstring AnalyticNumberTheory.DivisorProblems.tendsto_sum_inv_totient_centered_nat}

{docstring AnalyticNumberTheory.DivisorProblems.tendsto_sum_inv_totient_centered}

{docstring AnalyticNumberTheory.DivisorProblems.tendsto_sum_div_totient_div}

# 欧拉函数倒数平均中的 ζ 值之商
%%%
tag := "zeta-quotient-for-the-inverse-totient-mean"
file := "zeta-quotient-for-the-inverse-totient-mean"
%%%

素数 $`p` 的局部因子是 $`1+1/(p(p-1))`。将其写成 $`(1-p^{-6})/((1-p^{-2})(1-p^{-3}))` 后，绝对收敛的乘积给出主项系数 $`A=\zeta(2)\zeta(3)/\zeta(6)`。

{docstring AnalyticNumberTheory.DivisorProblems.reciprocalTotientCoefficient_local_factor}

{docstring AnalyticNumberTheory.DivisorProblems.hasProd_reciprocalTotientMass}

{docstring AnalyticNumberTheory.DivisorProblems.reciprocalTotientMass_eq_zeta}

# 欧拉函数倒数的有限尾和
%%%
tag := "uniform-inverse-totient-tail-bounds"
file := "uniform-inverse-totient-tail-bounds"
%%%

令 $`A=\zeta(2)\zeta(3)/\zeta(6)`。正系数的因子展开给出 $`\sum_{n\le N}n/\varphi(n)\le AN` 以及 $`\sum_{n\le x}1/\varphi(n)\le A(1+\log x)`。按倍增区间估计还能控制 $`g(d)(1+\log d)` 的任意有限尾和，上界只依赖起点。

{docstring AnalyticNumberTheory.DivisorProblems.reciprocalTotientWeight_le_inv}

{docstring AnalyticNumberTheory.DivisorProblems.sum_div_totient_le_mass}

{docstring AnalyticNumberTheory.DivisorProblems.sum_inv_totient_le_mass_log}

{docstring AnalyticNumberTheory.DivisorProblems.reciprocalTotientCoefficient_log_tail}

# 欧拉函数倒数和的误差项
%%%
tag := "error-term-in-the-inverse-totient-mean"
file := "error-term-in-the-inverse-totient-mean"
%%%

设 $`B=A\gamma-\sum_dg(d)\log d`。对每个实数 $`x\ge1`，$`\sum_{n\le x}1/\varphi(n)=A\log x+B+O((1+\log x)/x)`。因子 $`d\le x` 的误差由调和和公式控制，更大的因子用绝对收敛的对数尾矩估计。

{docstring AnalyticNumberTheory.DivisorProblems.summable_reciprocalTotientCoefficient_mul_log}

{docstring AnalyticNumberTheory.DivisorProblems.reciprocalTotientConstant_eq_mass_sub_moment}

{docstring AnalyticNumberTheory.DivisorProblems.abs_sum_inv_totient_sub_log_constant}

# 欧拉函数倒数均值常数的素数级数
%%%
tag := "prime-series-for-the-inverse-totient-constant"
file := "prime-series-for-the-inverse-totient-constant"
%%%

记 $`A=\zeta(2)\zeta(3)/\zeta(6)`，令 $`B` 为 $`\sum_{n\le x}1/\varphi(n)-A\log x` 的极限。系数 $`\mu^2(n)/(n\varphi(n))` 在素数幂中只有 $`p^0,p^1` 可能非零。将它的局部对数矩除以局部质量，得到

$$`B=A\left(\gamma-\sum_p\frac{\log p}{p(p-1)+1}\right).`

{docstring AnalyticNumberTheory.DivisorProblems.reciprocalTotientCoefficient_local_log}

{docstring AnalyticNumberTheory.DivisorProblems.hasSum_reciprocalTotient_prime_log}

{docstring AnalyticNumberTheory.DivisorProblems.reciprocalTotientConstant_eq_prime_sum}

# 欧拉函数倒数均值常数的符号
%%%
tag := "sign-of-the-inverse-totient-constant"
file := "sign-of-the-inverse-totient-constant"
%%%

上式中只取不超过 $`31` 的素数，部分和就已严格大于 $`579/1000`。由第八个调和数和 Euler–Maclaurin 余项可得 $`\gamma<579/1000`，所以 $`B<0`。《解析数论基础》第 317 页习题 1(b) 把这个常数 $`c_3` 列为正数。上述两个有理界确定了它的符号。

{docstring AnalyticNumberTheory.DivisorProblems.reciprocalTotient_prime_sum_gt}

{docstring AnalyticNumberTheory.DivisorProblems.reciprocalTotientConstant_neg}

# 双曲线下的双变量加权求和
%%%
tag := "two-variable-weights-under-a-divisor-hyperbola"
file := "two-variable-weights-under-a-divisor-hyperbola"
%%%

任给二元权 $`f(d,m)`，可将所有 $`dm\le N` 的正整数点按乘积 $`n=dm` 或按第一因子 $`d` 求和。两边通过显式双射对应，权函数可以同时依赖两个因子。

{docstring AnalyticNumberTheory.DivisorProblems.sum_divisor_pairs_eq_sum_hyperbola}

# 欧拉函数倒数的一次平滑常数
%%%
tag := "linear-smoothing-of-inverse-totients"
file := "linear-smoothing-of-inverse-totients"
%%%

设普通和为 $`A\log x+B+o(1)`。一次权 $`1-n/x` 从普通和中恰好扣除 $`x^{-1}\sum_{n\le x} n/\varphi(n)`，所以加权和为 $`A\log x+(B-A)+o(1)`。由于 $`B\le A\gamma` 且 $`\gamma<1`，常数 $`B-A` 严格为负。

{docstring AnalyticNumberTheory.DivisorProblems.linearReciprocalTotientSum}

{docstring AnalyticNumberTheory.DivisorProblems.linearReciprocalTotientSum_eq}

{docstring AnalyticNumberTheory.DivisorProblems.tendsto_linearReciprocalTotientSum_centered}

{docstring AnalyticNumberTheory.DivisorProblems.linearReciprocalTotient_constant_neg}

# 任意权函数下的调和卷积
%%%
tag := "arbitrary-weights-in-inverse-totient-convolutions"
file := "arbitrary-weights-in-inverse-totient-convolutions"
%%%

给 $`1/\varphi(n)` 乘上 $`w(n/x)` 后，可按 $`n=dm` 换序。内层对 $`m` 求带权调和和，外层系数为 $`\mu^2(d)/(d\varphi(d))`。这一个恒等式同时适用于一次权和二次权。

{docstring AnalyticNumberTheory.DivisorProblems.sum_weighted_inv_totient_eq_dilates}

{docstring AnalyticNumberTheory.DivisorProblems.hasSum_centered_reciprocalTotient_dilates}

# 一次欧拉函数倒数均值的尺度分解
%%%
tag := "linear-inverse-totient-dilates"
file := "linear-inverse-totient-dilates"
%%%

把一次平滑和记作 $`S_1(x)`。则 $`x[S_1(x)-A\log x-(B-A)]` 恰好等于 $`\sum_d\mu^2(d)k_1(x/d)/\varphi(d)`。每个正实数截点都满足这个等式。

{docstring AnalyticNumberTheory.DivisorProblems.linearReciprocalTotientSum_eq_convolution}

{docstring AnalyticNumberTheory.DivisorProblems.hasSum_dilated_linearTotientProfile}

# 欧拉函数倒数的二次平滑常数
%%%
tag := "quadratic-smoothing-of-inverse-totients"
file := "quadratic-smoothing-of-inverse-totients"
%%%

Hooley 素数对公式中出现 $`(1-n/x)^2/\varphi(n)`。因子换序将其和写为各尺度 $`x/d` 的二次调和和。扣除主项 $`A\log x` 后，极限是严格为负的 $`B-3A/2`。这里 $`A=\zeta(2)\zeta(3)/\zeta(6)`，$`B` 是无权倒数和的常数项。

{docstring AnalyticNumberTheory.DivisorProblems.quadraticReciprocalTotientSum}

{docstring AnalyticNumberTheory.DivisorProblems.quadraticReciprocalTotientSum_eq_convolution}

{docstring AnalyticNumberTheory.DivisorProblems.tendsto_quadraticReciprocalTotientSum_centered}

{docstring AnalyticNumberTheory.DivisorProblems.quadraticReciprocalTotient_constant_neg}

# 欧拉函数倒数次项中的无平方因子权
%%%
tag := "squarefree-weights-in-the-secondary-totient-term"
file := "squarefree-weights-in-the-secondary-totient-term"
%%%

设 $`w(d)=\mu^2(d)/\varphi(d)`。它的部分和是未剔除任何素数的 Selberg 筛分母。二次加权和 $`S_2(x)` 扣除 $`A\log x+B-3A/2` 再乘以 $`x`，恰为收敛级数 $`\sum_d w(d)k(x/d)`。

{docstring AnalyticNumberTheory.DivisorProblems.sum_reciprocalTotientWeight_eq_selbergDenominator}

{docstring AnalyticNumberTheory.DivisorProblems.hasSum_dilated_quadraticTotientProfile}

# 欧拉函数倒数二次加权和的次项
%%%
tag := "secondary-expansion-of-the-quadratic-inverse-totient-sum"
file := "secondary-expansion-of-the-quadratic-inverse-totient-sum"
%%%

对每个实数 $`x>0`，有 $`S_2(x)=A\log x+B-3A/2+(\log x+C_2)/x+O(x^{-5/4})`，其中 $`S_2(x)=\sum_{n\le x}(1-n/x)^2/\varphi(n)`。次项中 $`(\log x)/x` 的系数恰为一。常数 $`C_2` 由 Selberg 筛分母的常数项和二次调和核的对数矩确定。

{docstring AnalyticNumberTheory.DivisorProblems.quadraticTotientSecondaryConstant}

{docstring AnalyticNumberTheory.DivisorProblems.abs_quadraticReciprocalTotientSum_expansion}

# 一次与二次均值之差的截断
%%%
tag := "clipping-the-linear-inverse-totient-profile"
file := "clipping-the-linear-inverse-totient-profile"
%%%

差核 $`F=2k_1-k_2` 将两个加权均值精确联系起来。将 $`F(x/d)` 改为 $`F(\min(x/d,Y))` 只影响有限项。在 $`x,Y\ge1` 时，这一替换的总误差不超过 $`4A(1+\log x)/Y`。

{docstring AnalyticNumberTheory.DivisorProblems.hasSum_totient_harmonicProfileDifference}

{docstring AnalyticNumberTheory.DivisorProblems.totient_profile_clipping_error}

# 筛分母误差与两个截点
%%%
tag := "two-cutoffs-for-the-linear-inverse-totient-mean"
file := "two-cutoffs-for-the-linear-inverse-totient-mean"
%%%

设筛分母余项为 $`O(v^{-\delta})`。将积分截在 $`1\le Y\le x` 后，差核的加权总和等于 $`1+O((1+\log x)/Y+x^{-\delta}Y^\delta)`。其中常数 $`1` 来自二次调和核在无穷远处的极限。

{docstring AnalyticNumberTheory.DivisorProblems.totient_profile_two_cutoff}

# 欧拉函数倒数一次加权和的完整渐近展开
%%%
tag := "complete-linear-inverse-totient-asymptotic"
file := "complete-linear-inverse-totient-asymptotic"
%%%

取 $`\delta=2/5` 与 $`Y=x^{1/3}`，得到对每个实数 $`x\ge1` 都成立的展开

$$`\sum_{n\le x}\frac{1-n/x}{\varphi(n)}
=A\log x+(B-A)+\frac{\tfrac12\log x+C_1}{x}+O(x^{-5/4}).`

这里 $`C_1=(1+C_2)/2`，$`C_2` 是二次加权和的次项常数。《解析数论基础》第 317 页习题 1(a) 漏列了常数项 $`B-A`。前文的素数级数给出了 $`B<0`，而 $`A>0`。

{docstring AnalyticNumberTheory.DivisorProblems.abs_totient_profile_correction_sub_one}

{docstring AnalyticNumberTheory.DivisorProblems.linearTotientSecondaryConstant}

{docstring AnalyticNumberTheory.DivisorProblems.abs_linearReciprocalTotientSum_expansion}

# 两种平滑次项常数的闭式与符号
%%%
tag := "explicit-secondary-inverse-totient-constants"
file := "explicit-secondary-inverse-totient-constants"
%%%

设 $`C_S=\gamma+\sum_p\log p/[p(p-1)]` 是筛分母的常数。二次加权和的 $`1/x` 系数为 $`C_2=C_S+\log(2\pi)`，一次加权和的系数为 $`C_1=(1+C_S+\log(2\pi))/2`，两者均为正数。原书第 317 页习题 1 的三个记号分别满足 $`c_1=1/2`、$`c_2=C_1>0`、$`c_3=B<0`。

{docstring AnalyticNumberTheory.DivisorProblems.quadraticTotientSecondaryConstant_eq}

{docstring AnalyticNumberTheory.DivisorProblems.linearTotientSecondaryConstant_eq}

{docstring AnalyticNumberTheory.DivisorProblems.quadraticTotientSecondaryConstant_pos}

{docstring AnalyticNumberTheory.DivisorProblems.linearTotientSecondaryConstant_pos}

# 大模数区间上的欧拉函数倒数和
%%%
tag := "inverse-totients-on-large-modulus-intervals"
file := "inverse-totients-on-large-modulus-intervals"
%%%

当 $`x/(\log x)^b\le Q\le x` 且 $`Q\ge1` 时，$`\sum_{Q<q\le x}1/\varphi(q)` 的主项是 $`A\log(x/Q)`，其中 $`A=\zeta(2)\zeta(3)/\zeta(6)`。两个端点共有的常数项抵消，剩下的误差可节省任意固定次对数。

{docstring AnalyticNumberTheory.DivisorProblems.log_rpow_le_const_mul_self}

{docstring AnalyticNumberTheory.DivisorProblems.large_modulus_log_error}

{docstring AnalyticNumberTheory.DivisorProblems.abs_sum_inv_totient_large_interval}

# 与给定整数互素的最大因子
%%%
tag := "largest-coprime-divisor"
file := "largest-coprime-divisor"
%%%

若 $`q>0`，把 $`q` 的所有与 $`m` 互素的因子取最小公倍数，便得到与 $`m` 互素的最大因子 $`Q`。例如 $`q=72`、$`m=10` 时 $`Q=9`，因子 $`3^2` 被完整保留。

{docstring AnalyticNumberTheory.AnalyticTools.coprimeDivisorPart}

{docstring AnalyticNumberTheory.AnalyticTools.coprimeDivisorPart_dvd}

{docstring AnalyticNumberTheory.AnalyticTools.coprimeDivisorPart_coprime}

对每个自然数 $`d`，整除关系 $`d\mid Q` 等价于同时满足 $`d\mid q` 和 $`(d,m)=1`。因此从 $`q` 的因子中筛出与 $`m` 互素的项，恰好得到 $`Q` 的全体因子。

{docstring AnalyticNumberTheory.AnalyticTools.dvd_coprimeDivisorPart_iff}

{docstring AnalyticNumberTheory.AnalyticTools.divisors_coprimeDivisorPart}

# 有序乘积分解与广义除数函数
%%%
tag := "ordered-factorizations"
file := "ordered-factorizations"
%%%

对正整数 $`n`，记把它写成 $`k` 个正整数之积的有序分解数为 $`d_k(n)`。例如把 $`6` 分成两个因子有 $`(1,6),(2,3),(3,2),(6,1)` 四种方式。若把后 $`k` 个因子的积固定为 $`d`，首个因子就只能是 $`n/d`，因而
$$`d_{k+1}(n)=\sum_{d\mid n}d_k(d).`
空积为 $`1`，所以 $`d_0(n)=[n=1]`。在此初值下，上式依次给出 $`d_1(n)=1` 和 $`d_2(n)=\#\{d:d\mid n\}`。对 $`k\ge1`，分解 $`(n,1,\ldots,1)` 表明 $`d_k(n)\ge1`。

{docstring AnalyticNumberTheory.DivisorProblems.orderedFactorizations}

{docstring AnalyticNumberTheory.DivisorProblems.mem_orderedFactorizations}

{docstring AnalyticNumberTheory.DivisorProblems.card_orderedFactorizations_succ}

{docstring AnalyticNumberTheory.DivisorProblems.card_orderedFactorizations}

{docstring AnalyticNumberTheory.DivisorProblems.orderedDivisorCount_one}

{docstring AnalyticNumberTheory.DivisorProblems.orderedDivisorCount_two}

{docstring AnalyticNumberTheory.DivisorProblems.orderedDivisorCount_pos}

# 无高次幂因子的整数
%%%
tag := "power-free-integers"
file := "power-free-integers"
%%%

设 $`k\ge1`。若对每个满足 $`d^k\mid n` 的正整数 $`d` 都有 $`d=1`，就称正整数 $`n` 无非平凡的 $`k` 次幂因子，记其示性函数为 $`q_k(n)`。同一个整数在指数增大后仍有这一性质。
当 $`k=1` 时仅有 $`q_1(1)=1`，其余值为零。当 $`k=2` 时恰为无平方因子的条件，故 $`q_2(n)=\mu(n)^2`。

{docstring AnalyticNumberTheory.DivisorProblems.IsPowerFree}

{docstring AnalyticNumberTheory.DivisorProblems.isPowerFree_two_iff}

{docstring AnalyticNumberTheory.DivisorProblems.IsPowerFree.mono}

{docstring AnalyticNumberTheory.DivisorProblems.powerFreeIndicator}

{docstring AnalyticNumberTheory.DivisorProblems.powerFreeIndicator_eq_one}

{docstring AnalyticNumberTheory.DivisorProblems.powerFreeIndicator_one}

{docstring AnalyticNumberTheory.DivisorProblems.powerFreeIndicator_two}

# 从幂次整除到 Möbius 求和
%%%
tag := "power-divisor-moebius-sum"
file := "power-divisor-moebius-sum"
%%%

将 $`n` 的每个素因子指数除以 $`k` 并向下取整，记
$$`b_k(n)=\prod_{p\mid n}p^{\lfloor v_p(n)/k\rfloor}.`
逐素数比较指数得到 $`d^k\mid n\iff d\mid b_k(n)`。例如 $`72=2^3\cdot3^2`，因而 $`b_2(72)=6`，平方因子的底数是 $`1,2,3,6`。由 Möbius 求和公式，
$$`\sum_{d^k\mid n}\mu(d)=\sum_{d\mid b_k(n)}\mu(d)=[b_k(n)=1]=q_k(n).`

{docstring AnalyticNumberTheory.DivisorProblems.isPowerFree_iff_floorRoot_eq_one}

{docstring AnalyticNumberTheory.DivisorProblems.divisors_filter_pow_dvd}

{docstring AnalyticNumberTheory.DivisorProblems.sum_moebius_divisors_floorRoot}

{docstring AnalyticNumberTheory.DivisorProblems.sum_moebius_pow_dvd}

# 广义除数函数的素因子公式
%%%
tag := "ordered-divisor-prime-factors"
file := "ordered-divisor-prime-factors"
%%%

若 $`n=\prod_p p^{e_p}`，把 $`n` 分解成 $`k` 个有序因子，就要对每个素数 $`p` 独立地把 $`e_p` 分成 $`k` 个非负整数之和。因此，对 $`k\ge1`，
$$`d_k(p^m)=\binom{k+m-1}{m},\qquad d_k(n)=\prod_{p\mid n}\binom{k+e_p-1}{e_p}.`
在素数幂上，除数和递推化为 $`d_{k+1}(p^m)=\sum_{j=0}^m d_k(p^j)`，恰与二项式系数的逐行求和相符。取 $`k=2` 得 $`d(n)=\prod_{p\mid n}(e_p+1)`。

{docstring AnalyticNumberTheory.DivisorProblems.isMultiplicative_orderedDivisorCount}

{docstring AnalyticNumberTheory.DivisorProblems.orderedDivisorCount_prime_pow}

{docstring AnalyticNumberTheory.DivisorProblems.orderedDivisorCount_succ_prime_pow}

{docstring AnalyticNumberTheory.DivisorProblems.orderedDivisorCount_eq_prod_choose}

{docstring AnalyticNumberTheory.DivisorProblems.card_divisors_eq_prod_factorization}

# 除数函数的任意整数阶矩
%%%
tag := "divisor-power-means"
file := "divisor-power-means"
%%%

{index}[广义除数函数]令 $`d_r(n)` 为把 $`n` 写成 $`r` 个正整数的有序乘积的方式数，允许因子等于一。逐次对除数求和便得到递推 $`d_{r+1}(n)=\sum_{u\mid n}d_r(u)`。普通除数函数是 $`d(n)=d_2(n)`。

{docstring orderedDivisorCount}

对每个 $`n=uv` 都有 $`d(n)\le d(u)d(v)`，因为 $`n` 的每个除数都可以拆成 $`u` 和 $`v` 的两个除数的乘积。若已知 $`d(m)^k\le d_{2^k}(m)`，就在所有 $`uv=n` 上对两个因子的界作卷积。这样的有序对恰有 $`d(n)` 个，归纳给出 $`d(n)^{k+1}\le d_{2^{k+1}}(n)`。

{docstring card_divisors_pow_le_ordered}

在 $`n\le N` 的双曲线区域上，每增加一个有序因子，带 $`1/n` 权的和至多多出一个调和和。对普通和，最后一个因子直接贡献 $`\lfloor N/u\rfloor\le N/u`。于是对每个整数 $`k\ge0` 和 $`N\ge1` 有

$$`\sum_{n\le N}\frac{d(n)^k}{n}\le(1+\log N)^{2^k},
\qquad \sum_{n\le N}d(n)^k\le N(1+\log N)^{2^k-1}.`

{docstring sum_card_divisors_pow_div_le}

{docstring sum_card_divisors_pow_le}

例如取 $`k=2`，带权和至多为四次对数。这正是{ref "short-prime-polynomial-moments"}[短 Möbius 多项式四阶矩]中平方系数所需的界。

# Gauss 圆问题
%%%
tag := "gauss-circle-error"
file := "gauss-circle"
%%%

{index}[Gauss 圆问题]把平方半径记为 $`x`。闭圆盘内整点数 $`R(x)` 包含原点和边界点。面积给出的主项是 $`\pi x`，余项满足

$$`|R(x)-\pi x|\ll x^{1/3}\qquad(x\ge2).`

{docstring AnalyticNumberTheory.DivisorProblems.abs_gaussCircleError_le_cubeRoot}

按坐标轴和对角线分成八个扇区后，只需沿 $`0\le u\le\sqrt{x/2}` 计算圆弧 $`v=\sqrt{x-u^2}` 下的整点。对称公式分别计入坐标轴和对角线上的格点。比较圆弧下的面积后，余项化为锯齿函数沿圆弧的和，另有一个绝对值至多为八的边界误差。

{docstring AnalyticNumberTheory.DivisorProblems.gaussCircleCount_eq_octant_slices}

{docstring AnalyticNumberTheory.DivisorProblems.abs_gaussCircleError_add_octant_sawtooth_le}

将锯齿函数作 Fourier 逼近，再用二阶导数估计各个频率的和，得到三分之一次方界。把格点按 $`m^2+n^2` 分组，同一余项也适用于两平方表示数的求和函数。

{docstring AnalyticNumberTheory.DivisorProblems.sum_repTwoSquares_sub_pi_isBigO_cubeRoot}

# 除数误差的 Voronoï 截断公式
%%%
tag := "divisor-voronoi-formula"
file := "voronoi-formula"
%%%

{index}[Voronoï 截断公式]设 $`\Delta(x)=\sum_{n\le x}d(n)-x\log x-(2\gamma-1)x`。双曲线求和把误差写成锯齿函数之和。对锯齿函数作随位置变化的 Fourier 截断，再用{ref "poisson-reciprocal-phase"}[倒数相位变换]，相同乘积的因子对合成系数 $`d(n)`，驻相因子则产生相移 $`-\pi/4`。对任意实数 $`1\le y\le x` 有

$$`\Delta(x)=\frac{x^{1/4}}{\pi\sqrt{2}}\sum_{n\le y}\frac{d(n)}{n^{3/4}}
 \cos\!\left(4\pi\sqrt{nx}-\frac{\pi}{4}\right)+R(x,y).`

对每个 $`\varepsilon>0`，一致余项为 $`R(x,y)=O_\varepsilon(x^\varepsilon(x^{1/4}+\sqrt{x/y}))`。例如取 $`y=\sqrt{x}`，两项同为 $`x^{1/4}`。另一种常用形式将余项写为 $`O_\varepsilon(x^{1/6+\varepsilon}y^{1/6}+x^{1/2+\varepsilon}y^{-1/2})`。

{docstring truncated_voronoi_divisor_formula_real}

{docstring truncated_voronoi_classical_error}

# 突破三分之一次幂的除数误差
%%%
tag := "divisor-exponent"
file := "divisor-exponent"
%%%

对于 $`x\ge2`，令 $`\Delta(x)=\sum_{n\le x}d(n)-x\log x-(2\gamma-1)x`。在狄利克雷双曲线法的分块求和中，对原变量使用三阶导数估计，对{ref "poisson-reciprocal-phase"}[倒数相位变换]后的平方根相位使用五阶导数估计。平衡两种估计，得到一个绝对常数 $`C`，使得

$$`|\Delta(x)|\le Cx^{27/82}(\log x)^2.`

因为 $`1/3-27/82=1/246>0`，两个对数因子也能由这一幂次差吸收，从而 $`\Delta(x)/x^{1/3}\to0`。{ref "higher-derivative-tests"}[高阶导数检验]给出上述两种分块估计共同使用的工具。

{docstring abs_divisorError_le_vanDerCorput_exponent}

{docstring divisorError_isLittleO_cubeRoot}
