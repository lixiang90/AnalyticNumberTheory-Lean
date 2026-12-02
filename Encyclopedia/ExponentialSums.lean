import AnalyticNumberTheory.ExponentialSums.CompletePowerFourier
import AnalyticNumberTheory.ExponentialSums.QuadraticModulusReduction
import AnalyticNumberTheory.ExponentialSums.LegendreGaussSums
import AnalyticNumberTheory.ExponentialSums.QuadraticGaussValues
import AnalyticNumberTheory.ExponentialSums.PrimitiveRootPowerSums
import AnalyticNumberTheory.ExponentialSums.SawtoothSineLimits
import AnalyticNumberTheory.ExponentialSums.SawtoothJumpLimits
import AnalyticNumberTheory.ExponentialSums.QuadraticPeriods
import AnalyticNumberTheory.ExponentialSums.QuadraticClassPolynomials
import AnalyticNumberTheory.ExponentialSums.QuadraticCyclotomicDescent
import AnalyticNumberTheory.AnalyticTools.CyclotomicChordProducts
import AnalyticNumberTheory.AnalyticTools.FiniteFourierSpecialization
import AnalyticNumberTheory.AnalyticTools.CyclicPrefixFourier
import AnalyticNumberTheory.AnalyticTools.CyclicPrefixSawtooth
import AnalyticNumberTheory.AnalyticTools.CyclicPrefixSineSeries
import AnalyticNumberTheory.ExponentialSums.RationalMeshDistances
import AnalyticNumberTheory.ExponentialSums.FiniteDifferenceSpectrum
import AnalyticNumberTheory.AnalyticTools.CyclicConvolution
import AnalyticNumberTheory.AnalyticTools.PeriodicThetaReflection
import AnalyticNumberTheory.AnalyticTools.FourierThetaKernels
import AnalyticNumberTheory.AnalyticTools.ResidueThetaSeries
import AnalyticNumberTheory.AnalyticTools.ResidueSawtooth
import AnalyticNumberTheory.AnalyticTools.ResidueSawtoothVariance
import AnalyticNumberTheory.AnalyticTools.CyclicPrefixMeshError
import AnalyticNumberTheory.ExponentialSums.HigherDerivativeTests
import AnalyticNumberTheory.ExponentialSums.ReciprocalRealBlocks
import AnalyticNumberTheory.ExponentialSums.SharpPoissonSummation
import AnalyticNumberTheory.ExponentialSums.ReciprocalTransform
import AnalyticNumberTheory.ExponentialSums.LinearAndWeyl
import AnalyticNumberTheory.ExponentialSums.VinogradovMeanValue
import AnalyticNumberTheory.ExponentialSums.PrimeLinearSums
import AnalyticNumberTheory.ExponentialSums.PrimeDensityWeights
import AnalyticNumberTheory.ExponentialSums.SmoothedPrimeSums
import AnalyticNumberTheory.ExponentialSums.PrimeContourWeights
import AnalyticNumberTheory.ExponentialSums.SmoothedPrimeTotientBound
import AnalyticNumberTheory.AdditiveNumberTheory.GaussCoefficientBounds
import AnalyticNumberTheory.ExponentialSums.SmallDenominatorWeights
import AnalyticNumberTheory.PrimeDistribution.FixedModulusPolynomialMoments
import AnalyticNumberTheory.AnalyticTools.CyclotomicResultants
import AnalyticNumberTheory.AnalyticTools.ConstantCyclotomicValues
import VersoManual

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open AnalyticNumberTheory.ExponentialSums

#doc (Manual) "从几何级数到 Weyl 和" =>
%%%
tag := "exponential-sums"
file := "exponential-sums"
%%%

{index}[Weyl 和]写 $`e(t)=\exp(2\pi i t)`。在线性相位下，相邻项之比恒为 $`e(\alpha)`。当 $`\alpha` 不是整数时，等比求和与平凡估计一起给出下式，其中 $`\|\alpha\|` 表示到最近整数的距离。

{docstring norm_sum_Ioc_e_le_min}

对于 $`S_k(\alpha)=\sum_{1\le n\le N}e(\alpha n^k)`，Hua 引理估计整个周期上的高次矩。以 $`k=2` 为例，对任意 $`\varepsilon>0`，四次矩为 $`O_{\varepsilon}(N^{2+\varepsilon})`。均值界允许某些 $`\alpha` 处的和很大，例如整数频率处所有项都等于一。

{docstring hua_lemma}

# 完全二次指数和
%%%
tag := "complete-quadratic-sums"
file := "complete-quadratic-sums"
%%%

{index}[完全二次指数和]取正整数 $`q` 和模 $`q` 的剩余类 $`a`、$`b`。记 $`e_q(t)=\exp(2\pi i t/q)`，并定义

$$`Q_q(a,b)=\sum_{x\bmod q}e_q(ax^2+bx).`

{docstring completeQuadraticSum}

展开 $`|Q_q(a,b)|^2` 后令 $`x=y+h`。对 $`y` 求和时，加法特征正交性使得只有 $`2ah\equiv0\pmod q` 的平移留下。于是

$$`|Q_q(a,b)|^2=q\sum_{\substack{h\bmod q\\2ah\equiv0\pmod q}}e_q(ah^2+bh).`

{docstring completeQuadraticSum_norm_sq_fourier}

设 $`(a,q)=1`。若 $`q` 为奇数，只有 $`h=0` 有贡献，所以每个 $`b` 都给出 $`|Q_q(a,b)|=\sqrt q`。若 $`q=2m`，还要加上 $`h=m` 的贡献 $`(-1)^{am+b}`。因此 $`am+b` 为偶数时模长等于 $`\sqrt{2q}`，为奇数时整个和等于零。例如 $`Q_6(1,0)=0`，而 $`|Q_6(1,1)|=\sqrt{12}`。

{docstring norm_completeQuadraticSum_of_odd}

{docstring norm_completeQuadraticSum_of_even}

专取 $`b=0` 就得到完全幂和 $`S(q,a,k)` 的二次情形。此时 $`q` 为奇数、$`q\equiv2\pmod4` 或 $`4\mid q` 三种情形的模长依次为 $`\sqrt q`、$`0`、$`\sqrt{2q}`。把整数代表元换成剩余类的公式对任意次数 $`k` 都适用。

{docstring completeExpSum_as_residue_sum}

{docstring norm_completeExpSum_quadratic}

# 二次指数和的公因子约化
%%%
tag := "quadratic-modulus-reduction"
file := "quadratic-modulus-reduction"
%%%

沿用{ref "complete-quadratic-sums"}[完全二次指数和]的记号。若 $`q=gd`，在模 $`gd` 的一个完全剩余系中，每个模 $`d` 的剩余类出现 $`g` 次。同时 $`e_{gd}(gt)=e_d(t)`。因此有复数恒等式

$$`Q_{gd}(ga,gb)=gQ_d(a,b).`

{docstring AnalyticNumberTheory.AnalyticTools.sum_residues_comp_reduction}

{docstring stdAddChar_mul_comp_reduction}

{docstring completeQuadraticSum_scale}

若只知道首项系数是 $`ga`，把求和变量平移 $`d` 后，每一项都乘上 $`e_g(b)`。当 $`g\nmid b` 时，这迫使 $`Q_{gd}(ga,b)=0`。

{docstring completeQuadraticSum_eq_zero_of_not_dvd}

对任意 $`a,b`，取 $`g=(a,q)`、$`d=q/g`。若 $`g\mid b`，写 $`t=b/g`。当 $`d` 为奇数时，模长为 $`g\sqrt d`。当 $`d` 为偶数时，$`d/2+t` 为偶数给出 $`g\sqrt{2d}`，为奇数给出零。例如 $`Q_{12}(2,1)` 因 $`2\nmid1` 消失，$`Q_{12}(2,4)` 则在约化到模 $`6` 后消失，而 $`|Q_{12}(2,2)|=2\sqrt{12}`。取 $`a=0` 也恢复了线性相位的正交关系。

{docstring norm_completeQuadraticSum_gcd}

# Legendre 特征和与平方相位
%%%
tag := "legendre-gauss-sums"
file := "legendre-gauss-sums"
%%%

设 $`p` 为奇素数，$`\chi_p` 为 Legendre 特征。把 $`x^2` 取同一值的项合并时，每个 $`y` 出现 $`1+\chi_p(y)` 次。特别地，零恰有一个平方根。这给出适用于任意复权重的换元公式。

{docstring sum_over_squares_legendre}

写 $`G_p(a)=\sum_y\chi_p(y)e_p(ay)`。若 $`a\ne0`，常数权重的加法特征和为零，故 $`Q_p(a,0)=G_p(a)=\chi_p(a)G_p(1)`。若 $`a=0`，平方相位和等于 $`p`，而特征和等于零。

{docstring completeQuadraticSum_eq_legendreGaussSum}

配方也能确定加入线性项后相位如何变化。在任意正模数下，若 $`b=2ah` 可解，则 $`Q_q(a,b)=e_q(-ah^2)Q_q(a,0)`。在奇素数模数下，只要 $`a\ne0`，就可取 $`h=b/(2a)`。

{docstring completeQuadraticSum_complete_square}

{docstring completeQuadraticSum_prime_twist}

基本 Gauss 和的平方为 $`G_p(1)^2=(-1)^{(p-1)/2}p`。因此 $`p\equiv1\pmod4` 时它在实轴上，$`p\equiv3\pmod4` 时它在虚轴上。

{docstring legendreGaussSum_one_sq}

# 二次 Gauss 和的符号
%%%
tag := "quadratic-gauss-evaluation"
file := "quadratic-gauss-evaluation"
%%%

{index}[二次 Gauss 和]令 $`S(q)=\sum_{x=0}^{q-1}e(x^2/q)`，其中 $`e(t)=\exp(2\pi i t)`。对每个正整数 $`q`，取非负实平方根，精确值为

$$`S(q)=\sqrt q\,\begin{cases}1+i & q\equiv0\pmod4,\\1 & q\equiv1\pmod4,\\0 & q\equiv2\pmod4,\\i & q\equiv3\pmod4.\end{cases}`

{docstring completeExpSum_quadratic_mod_four}

在区间 $`[0,q]` 上，函数 $`e(t^2/q)` 的端点值都为一。应用{ref "finite-interval-poisson"}[有限区间的 Poisson 求和]，得到一列绝对可和的 Fourier 积分。第 $`k` 项中配方得到

$$`e(-qk^2/4)\int_{-kq/2}^{q-kq/2} e(t^2/q)\,dt.`

{docstring hasSum_quadraticPoissonCoeff}

{docstring quadraticPoissonCoeff_complete_square}

写 $`k=-2j` 或 $`k=-(2j+1)`。偶数频率的积分区间是 $`[jq,(j+1)q]`。奇数频率的区间整体平移 $`q/2`，每项都多一个因子 $`e(-q/4)`。两族区间各自铺满实轴。

{docstring quadraticPoissonCoeff_even}

{docstring quadraticPoissonCoeff_odd}

对每族先取有限多个相邻区间，再令两端趋于无穷。Fresnel 积分给出共同的极限 $`\sqrt q(1+i)/2`，因此 $`S(q)=(1+e(-q/4))\sqrt q(1+i)/2`。例如 $`S(3)=i\sqrt3`，可直接与 $`1+2e(1/3)` 对照。

{docstring tendsto_sum_quadraticFresnelCell}

{docstring completeExpSum_quadratic_fresnel}

在奇素数模数 $`p` 下，{ref "legendre-gauss-sums"}[平方根计数]给出 $`G_p(1)=S(p)`。于是 $`p\equiv1\pmod4` 时 $`G_p(1)=+\sqrt p`，$`p\equiv3\pmod4` 时 $`G_p(1)=+i\sqrt p`。再乘上 Legendre 符号与配方所得的相位，就得到任意 $`a\ne0` 和任意 $`b` 的 $`Q_p(a,b)`。

{docstring legendreGaussSum_one_eq}

{docstring completeQuadraticSum_prime_eq}

# 二次高斯周期
%%%
tag := "quadratic-gaussian-periods"
file := "quadratic-gaussian-periods"
%%%

设 $`p` 是奇素数，$`\zeta=e^{2\pi i/p}`。把非零剩余类拆成二次剩余 $`R` 和非剩余 $`N`，相应的二次高斯周期为 $`\eta_R=\sum_{a\in R}\zeta^a` 和 $`\eta_N=\sum_{a\in N}\zeta^a`。所有非平凡 $`p` 次单位根之和为 $`-1`，而两周期之差是{ref "quadratic-gauss-evaluation"}[Legendre 高斯和] $`\tau_p`。因此

$$`\eta_R=\frac{-1+\tau_p}{2},\qquad \eta_N=\frac{-1-\tau_p}{2}.`

比如 $`p=5` 时，$`R=\{1,4\}`，所以 $`2\cos(2\pi/5)=(\sqrt5-1)/2`。当 $`p\equiv3\pmod4` 时，$`\tau_p=i\sqrt p`，两个周期互为共轭。

{docstring quadraticPeriod}

{docstring quadraticPeriod_add}

{docstring quadraticPeriod_sub}

{docstring quadraticPeriod_values}

乘以非零平方数分别置换两类，乘以非平方数则交换两类。对这两类上的任意有限乘积都可以这样换元。

{docstring sum_eq_zero_add_legendreClasses}

{docstring prod_mul_legendreClass}

# 用加法特征计算有限卷积
%%%
tag := "finite-fourier-specialization"
file := "finite-fourier-specialization"
%%%

设 $`G` 是有限交换群，$`\psi(g+h)=\psi(g)\psi(h)` 是加法特征。对系数映射 $`\varphi:R\to S` 和群代数元素 $`F=\sum_{g\in G} f_g[g]`，在 $`\psi` 处取值就是有限和

$$`\widehat F(\psi)=\sum_{g\in G}\varphi(f_g)\psi(g).`

因为 $`[g][h]=[g+h]`，这个取值保持乘法。于是对系数的卷积，只需将各自的 Fourier 值相乘。

{docstring AnalyticNumberTheory.AnalyticTools.finiteFourierEval_single}

{docstring AnalyticNumberTheory.AnalyticTools.finiteFourierEval_eq_sum}

{docstring AnalyticNumberTheory.AnalyticTools.finiteFourierEval_mul}

例如，取 $`R=\mathbb Z[X]`，把 $`\prod_{a\in A}(X[0]-[a])` 按此法求值，就得到 $`\prod_{a\in A}(\varphi(X)-\psi(a))`。这样可以先在整系数环内展开，最后再选取具体的单位根。

{docstring AnalyticNumberTheory.AnalyticTools.finiteFourierEval_prod_sub}

# 单位指数上的单位根幂和
%%%
tag := "primitive-root-power-sums"
file := "primitive-root-power-sums"
%%%

设 $`\zeta` 是一个本原 $`d` 次单位根。令指数 $`k` 遍历模 $`d` 的单位，则 $`\zeta^k` 恰好遍历所有本原 $`d` 次单位根，各一次。这个参数化也适用于整环中的加权和。

{docstring sum_primitiveRoots_eq_sum_unit_powers}

在复数域中，改选本原根只会重新排列指数。取标准本原根 $`e^{2\pi i/d}` 时，所得的和是频率一处的 Ramanujan 和，等于 $`\mu(d)`。若 $`d\mid q`，把模 $`q` 的单位约化到模 $`d`，每个单位有 $`\varphi(q)/\varphi(d)` 个原像，故

$$`\sum_{k\bmod q,\ (k,q)=1}\zeta^k
   =\frac{\varphi(q)}{\varphi(d)}\mu(d).`

{docstring sum_unit_powers_of_primitiveRoot}

{docstring sum_unit_powers_of_order_dvd}

# 整系数多项式在原始单位根上的取值
%%%
tag := "integral-polynomials-on-primitive-roots"
file := "integral-polynomials-on-primitive-roots"
%%%

设 $`P` 为整系数多项式，$`\zeta` 遍历全部原始 $`q` 次单位根。乘积 $`\prod_\zeta P(\zeta)` 等于分圆多项式 $`\Phi_q` 与 $`P` 的结式，是一个整数。因此，只要每个因子均非零，其中至少一个的绝对值就大于等于一。这一结论允许只用单位指数 $`u\bmod q` 检查 $`P(e^{2\pi i u/q})`。

{docstring AnalyticNumberTheory.AnalyticTools.cyclotomic_resultant_eq_prod}

{docstring AnalyticNumberTheory.AnalyticTools.exists_unit_one_le_norm_cyclotomic_eval}

# 在全部原始单位根上取同一实值
%%%
tag := "constant-values-on-primitive-roots"
file := "constant-values-on-primitive-roots"
%%%

若整系数多项式 $`P` 在所有原始 $`q` 次单位根上都取同一实值 $`x`，则 $`x` 为整数。取 $`n=\lfloor x\rfloor`。若 $`x>n`，多项式 $`P-n` 在每个原始单位根上的绝对值都介于零与一之间，与其非零整数结式矛盾。

{docstring AnalyticNumberTheory.AnalyticTools.integer_of_constant_cyclotomic_values}

# 周期部分和的离散 Fourier 系数
%%%
tag := "cyclic-prefix-fourier"
file := "cyclic-prefix-fourier"
%%%

设 $`f` 定义在 $`\mathbb Z/q\mathbb Z` 上，一个周期的和为零。对剩余类 $`a` 取最小非负代表 $`a_0`，记 $`P(a)=\sum_{0\le n<a_0}f(n)`。从 $`a` 走到下一项有 $`P(a+1)-P(a)=f(a)`。在周期末端，这个等式正好使用整周期和为零的条件。

{docstring AnalyticNumberTheory.AnalyticTools.cyclicPrefix}

{docstring AnalyticNumberTheory.AnalyticTools.cyclicPrefix_add_one}

写 $`e_q(k)=e^{2\pi ik/q}`，采用 $`\widehat f(k)=\sum_a f(a)e_q(-ak)` 的约定。平移一个位置会使 Fourier 系数乘上 $`e_q(k)`。因此

$$`(e_q(k)-1)\widehat P(k)=\widehat f(k),\qquad
\widehat P(k)=\frac{\widehat f(k)}{e_q(k)-1}\quad(k\ne0).`

频率零的等式只给出 $`\widehat f(0)=0`。要确定 $`P` 的平均值，还需使用它的起始值。

{docstring AnalyticNumberTheory.AnalyticTools.dft_translate_one}

{docstring AnalyticNumberTheory.AnalyticTools.dft_cyclicPrefix_mul}

{docstring AnalyticNumberTheory.AnalyticTools.dft_cyclicPrefix_of_ne_zero}

# 锯齿函数在跳点的 Fourier 值
%%%
tag := "midpoint-sawtooth"
file := "midpoint-sawtooth"
%%%

取 $`\psi(x)=\{x\}-1/2`。在整数处，其左极限为 $`1/2`，右极限为 $`-1/2`。把这些点的函数值取为两者的平均数零，所得函数 $`\psi^*` 仍以一为周期。

{docstring midpointSawtooth}

{docstring midpointSawtooth_intCast}

{docstring midpointSawtooth_periodic}

令 $`P_H(x)=\sum_{n=1}^{H}\sin(2\pi n x)/(\pi n)`。每个部分和在整数处都恰好为零。对其余各点，记 $`\|x\|` 为到最近整数的距离，误差满足 $`|\psi^*(x)+P_H(x)|\le6/(1+H\|x\|)`。因此依频率自然顺序求和，对每个实数 $`x` 都有 $`P_H(x)\to-\psi^*(x)`。

{docstring sawtoothSineSum_intCast}

{docstring abs_midpointSawtooth_add_sineSum_le}

{docstring tendsto_sawtoothSineSum}

# 用锯齿函数表示周期部分和
%%%
tag := "cyclic-prefix-sawtooth"
file := "cyclic-prefix-sawtooth"
%%%

设模 $`q` 上的复权 $`f(a)` 满足 $`\sum_a f(a)=0`，把部分和延拓成右连续阶梯函数 $`S_f`，使其在 $`j/q` 处取包括第 $`j` 项的和。记 $`a_0` 为 $`a` 的最小非负代表元。在首个周期内，按 $`a_0\le j` 选取剩余类，正好给出到 $`j` 的通常部分和。

{docstring AnalyticNumberTheory.AnalyticTools.sum_residues_val_le}

记 $`\psi(t)=\{t\}-1/2`，则对每个实数 $`y` 都有

$$`S_f(y)=-\frac1q\sum_a a_0 f(a)-\sum_a f(a)\psi(y-a_0/q).`

在两个相邻网格点之间，右侧各线性项的斜率之和是零。越过 $`a_0/q` 时，右侧跃升 $`f(a)`，而常数项固定了整个阶梯函数的平均高度。

{docstring AnalyticNumberTheory.AnalyticTools.residueStep_cyclicPrefix_eq_sawtooth}

# 平移锯齿函数的左右极限
%%%
tag := "translated-sawtooth-limits"
file := "translated-sawtooth-limits"
%%%

平移 $`r` 后，$`\psi(t-r)` 在 $`r+\mathbb Z` 处有跳跃。其右极限处处等于 $`\psi(y-r)`，在跳点处等于 $`-1/2`。左极限在跳点处等于 $`1/2`，在其余各点也等于函数值。

{docstring tendsto_sawtooth_sub_right}

{docstring tendsto_sawtooth_sub_left}

于是{ref "midpoint-sawtooth"}[正弦级数给出的对称值] $`\psi^*(x)` 恰好等于两个单侧极限的算术平均。

{docstring midpointSawtooth_eq_limits}

# 周期部分和在跳点的正弦逼近
%%%
tag := "cyclic-prefix-sine-series"
file := "cyclic-prefix-sine-series"
%%%

设 $`S_f` 为{ref "cyclic-prefix-sawtooth"}[零和周期权的累加阶梯函数]，记其左右极限的平均为 $`S_f^*(y)`。在锯齿表示中，对每一项取左右极限的平均，便可将 $`\psi` 全部换成 $`\psi^*`。这一步保留了网格点处的半跳跃。

{docstring AnalyticNumberTheory.AnalyticTools.residueStepMidpoint_cyclicPrefix_eq_sawtooth}

把每个 $`-\psi^*(y-a_0/q)` 换成前 $`H` 项调和正弦和，得到 $`T_H(y)`。因为模 $`q` 只有有限个剩余类，可逐项取极限，故对每个 $`y` 均有 $`T_H(y)\to S_f^*(y)`。

{docstring AnalyticNumberTheory.AnalyticTools.cyclicPrefixSineApprox}

{docstring AnalyticNumberTheory.AnalyticTools.tendsto_cyclicPrefixSineApprox}

更精确地，记 $`\|t\|` 为到最近整数的距离，则

$$`|T_H(y)-S_f^*(y)|\le\sum_a |f(a)|\,\frac{6}{1+H\|y-a_0/q\|}.`

在网格点，恰好落在整数上的那一项误差实际为零。离开所有网格点后，每个分母都随截断高度增大而增大。

{docstring AnalyticNumberTheory.AnalyticTools.norm_cyclicPrefixSineApprox_sub_midpoint_le}

# 有理网格上到整数的距离
%%%
tag := "rational-mesh-distances"
file := "rational-mesh-distances"
%%%

记 $`\|x\|` 为到最近整数的距离。对任意整数 $`k`，$`\|k/q\|` 只取决于 $`k\bmod q`。以任何网格点 $`k/q` 为中心，考察到其他各格的距离倒数，得到

$$`\sum_{\substack{a\bmod q\\a\ne k\bmod q}}\frac1{\|(k-a_0)/q\|}\le 2q H_{q-1}.`

其中 $`H_m=\sum_{j=1}^{m}1/j`。证明把代表元 $`a_0` 与 $`q-a_0` 配对。Lean 中零的倒数为零，故有限和可以写成对全部剩余类求和。

{docstring distToInt_int_div_eq_residue}

{docstring sum_inv_distToInt_grid_le}

{docstring sum_inv_distToInt_sub_grid_le}

# 网格点处的周期部分和截断误差
%%%
tag := "cyclic-prefix-mesh-error"
file := "cyclic-prefix-mesh-error"
%%%

对于{ref "cyclic-prefix-sine-series"}[周期部分和的正弦逼近]，有限截断的误差恰好是各个平移正弦和误差的加权和。当一个平移量落在整数上时，它的对称锯齿值和每一个正弦部分和都等于零。

{docstring AnalyticNumberTheory.AnalyticTools.cyclicPrefixSineApprox_sub_midpoint_eq_sum}

因此当 $`H\ge1` 时，可用 $`6/(H\|y-a_0/q\|)` 控制其余各项。在 $`y=k/q` 上，利用{ref "rational-mesh-distances"}[网格距离倒数的调和和估计]，若 $`|f(a)|\le B`，则

$$`|T_H(k/q)-S_f^*(k/q)|\le \frac{12BqH_{q-1}}H.`

这个误差界适用于全部整数 $`k`，其常数与选取的网格点无关。

{docstring AnalyticNumberTheory.AnalyticTools.norm_cyclicPrefixSineApprox_sub_midpoint_le_inv}

{docstring AnalyticNumberTheory.AnalyticTools.norm_cyclicPrefixSineApprox_sub_midpoint_on_grid_le}

# 差集上的有限傅里叶估计
%%%
tag := "finite-difference-spectrum"
file := "finite-difference-spectrum"
%%%

给定模 $`q` 的函数 $`F` 和有限样本点 $`u_i`，记 $`T(k)=\sum_i e(ku_i/q)`。对每个差 $`u_i-u_j` 使用有限 Fourier 反演，再交换有限求和顺序，就有

$$`q\sum_{i,j}F(u_i-u_j)=\sum_{k\bmod q}\widehat F(k)|T(k)|^2.`

{docstring sum_differences_mul_level_eq_dft}

若样本点两两不同，则 $`\sum_k|T(k)|^2=q\,\#\{i\}`。因此只要 $`|\widehat F(k)|\le B` 对所有频率成立，差集上总和的绝对值就至多为 $`B\,\#\{i\}`。证明在频率一侧用到了平方权的非负性。

{docstring sum_sq_norm_sample_phase}

{docstring norm_sum_differences_le_of_dft}

# 剩余类数组的加法卷积
%%%
tag := "cyclic-convolution"
file := "cyclic-convolution"
%%%

对模 $`q` 的两个复值数组，取计数测度定义加法卷积 $`(F*G)(x)=\sum_{a\bmod q}F(a)G(x-a)`。换元 $`a\mapsto x-a` 给出交换律。

{docstring AnalyticNumberTheory.AnalyticTools.cyclicConvolution}

{docstring AnalyticNumberTheory.AnalyticTools.cyclicConvolution_comm}

在 $`\widehat F(k)=\sum_a F(a)e(-ak/q)` 的归一化下，卷积的 Fourier 系数是两个因子的系数的乘积，满足 $`\widehat{F*G}(k)=\widehat F(k)\widehat G(k)`。证明把 $`x=a+b` 代入，各自依赖 $`a,b` 的两项便可分别求和。

{docstring AnalyticNumberTheory.AnalyticTools.dft_cyclicConvolution}

# 剩余类上的离散锯齿函数
%%%
tag := "residue-sawtooth"
file := "residue-sawtooth"
%%%

将周期一的锯齿函数 $`\psi(t)=\{t\}-1/2` 限制到网格 $`k/q` 上，得到剩余类数组 $`B_q(a)=a_0/q-1/2`。它取值于 $`[-1/2,1/2)`，其中 $`a_0` 是最小非负代表元。

{docstring AnalyticNumberTheory.AnalyticTools.residueSawtooth}

{docstring AnalyticNumberTheory.AnalyticTools.sawtooth_int_div_eq_residueSawtooth}

特别地，$`\psi(a_0/q-b_0/q)=B_q(a-b)`。这一等式把各个平移锯齿值的加权和写成有限循环群上的卷积。

{docstring AnalyticNumberTheory.AnalyticTools.sawtooth_sub_grid_eq_residueSawtooth}

{docstring AnalyticNumberTheory.AnalyticTools.norm_residueSawtooth_le_half}

# 离散锯齿函数的精确方差
%%%
tag := "residue-sawtooth-variance"
file := "residue-sawtooth-variance"
%%%

模 $`q` 的最小非负代表元等距分布在 $`0,\ldots,q-1`，平均数为 $`(q-1)/2`。将{ref "residue-sawtooth"}[网格锯齿函数]向上平移 $`1/(2q)`，得到零均值数组

$$`B_q^0(a)=\frac{a_0-(q-1)/2}{q}.`

{docstring AnalyticNumberTheory.AnalyticTools.centeredResidueSawtooth}

{docstring AnalyticNumberTheory.AnalyticTools.centeredResidueSawtooth_eq_add_const}

{docstring AnalyticNumberTheory.AnalyticTools.sum_centeredResidueSawtooth}

展开平方并代入 $`\sum_{n=0}^{q-1}n` 与 $`\sum_{n=0}^{q-1}n^2` 的公式，便有 $`\sum_a|B_q^0(a)|^2=(q^2-1)/(12q)`。

{docstring AnalyticNumberTheory.AnalyticTools.sum_sq_norm_centeredResidueSawtooth}

# 周期系数的高斯矩
%%%
tag := "periodic-gaussian-moments"
file := "periodic-gaussian-moments"
%%%

给周期为 $`q` 的复数列 $`F`，记 $`\Theta_j(F,x)=\sum_{n\in\mathbb Z}F(n)n^j\exp(-\pi n^2x/q)`。在 $`x>0` 时，零阶和一阶级数都无条件收敛。按 $`n=a+qk` 拆分后，高斯核的中心移至 $`a/q`，尺度变为 $`qx`。一阶矩中 $`n=q(k+a/q)` 贡献额外的因子 $`q`。

{docstring AnalyticNumberTheory.AnalyticTools.periodicTheta}

{docstring AnalyticNumberTheory.AnalyticTools.hasSum_periodicTheta_zero}

{docstring AnalyticNumberTheory.AnalyticTools.periodicTheta_zero_eq_evenKernel}

{docstring AnalyticNumberTheory.AnalyticTools.hasSum_periodicTheta_one}

{docstring AnalyticNumberTheory.AnalyticTools.periodicTheta_one_eq_oddKernel}

# 余弦核、正弦核与正频率权
%%%
tag := "fourier-gaussian-kernels"
file := "fourier-gaussian-kernels"
%%%

采用负指数的离散 Fourier 变换时，$`\widehat F(-n)=\sum_aF(a)e^{2\pi ian/q}`。用这一恒等式重排有限和，余弦核给出权为 $`\widehat F(-n)` 的零阶高斯矩。正弦核含有因子 $`-in`，因此得到一阶矩的 $`-i` 倍。

{docstring AnalyticNumberTheory.AnalyticTools.dft_neg_int_eq_sum_positive_phase}

{docstring AnalyticNumberTheory.AnalyticTools.sum_cosKernel_eq_fourierTheta}

{docstring AnalyticNumberTheory.AnalyticTools.sum_sinKernel_eq_fourierTheta}

# 周期 theta 级数的倒数变换
%%%
tag := "periodic-theta-reflection"
file := "periodic-theta-reflection"
%%%

设 $`F^\vee(n)=\widehat F(-n)`。对平移后的高斯核应用 Poisson 求和，可得
$$`\Theta_0(F,1/x)=\sqrt{x/q}\,\Theta_0(F^\vee,x),\qquad
\Theta_1(F,1/x)=-ix\sqrt{x/q}\,\Theta_1(F^\vee,x).`
这两个等式都对任意正实参数和任意周期系数成立。

{docstring AnalyticNumberTheory.AnalyticTools.periodicTheta_const_mul}

{docstring AnalyticNumberTheory.AnalyticTools.periodicTheta_zero_one_div}

{docstring AnalyticNumberTheory.AnalyticTools.periodicTheta_one_one_div}

# 二次剩余类的分圆因子
%%%
tag := "quadratic-class-polynomials"
file := "quadratic-class-polynomials"
%%%

设 $`\zeta=e^{2\pi i/p}`。对二次特征的符号 $`\varepsilon=\pm1`，写 $`P_\varepsilon(X)=\prod_{(\frac ap)=\varepsilon}(X-\zeta^a)`。在代入 $`\zeta` 之前，可在群代数 $`\mathbb Z[X][\mathbb Z/p\mathbb Z]` 中取乘积

$$`F_\varepsilon=\prod_{(\frac ap)=\varepsilon}\bigl(X[0]-[a]\bigr).`

把它写成 $`F_\varepsilon=\sum_a B_a(X)[a]`，每个 $`B_a(X)` 都是整系数多项式。

{docstring quadraticClassPolynomial}

{docstring quadraticClassLift}

乘以单位 $`u` 把指数 $`a` 送到 $`ua`，把符号 $`\varepsilon` 送到 $`(\frac up)\varepsilon`。特别是 $`a,b\ne0` 且符号相同时，$`b/a` 是平方，故 $`B_a=B_b`。所有系数仅按零、剩余、非剩余三类取值。

{docstring coeff_quadraticClassLift_mul}

{docstring coeff_quadraticClassLift_eq_of_sign}

用{ref "finite-fourier-specialization"}[加法特征求值]把 $`[a]` 送到 $`\zeta^{ua}`，即可从同一组整系数恢复两个分圆因子。两组单位根之和正是{ref "quadratic-gaussian-periods"}[二次高斯周期]。

{docstring quadraticClassPolynomial_eq_sum_coeff}

# 二次分圆因子的整系数表示
%%%
tag := "quadratic-cyclotomic-descent"
file := "quadratic-cyclotomic-descent"
%%%

设素数 $`p\equiv1\pmod4`，$`P_R` 和 $`P_N` 是指数分别取遍二次剩余和非剩余的{ref "quadratic-class-polynomials"}[分圆因子]。存在整系数多项式 $`Y,Z\in\mathbb Z[X]`，使

$$`2P_R=Y-\sqrt p\,Z,\qquad 2P_N=Y+\sqrt p\,Z.`

这里的整系数可以从群代数中直接读出。把剩余类因子提升后，指数零、剩余、非剩余的系数分别记为 $`a,b,d`。取单位根值便给出 $`P_R=a+b\eta_R+d\eta_N`，乘以一个非平方数交换两周期，故 $`P_N=a+b\eta_N+d\eta_R`。代入{ref "quadratic-gaussian-periods"}[高斯周期的值]，就可取 $`Y=2a-b-d` 和 $`Z=d-b`。

{docstring sum_mul_legendreClass}

{docstring quadraticClassPolynomial_eq_periods}

{docstring exists_int_quadraticClassPolynomials}

例如，$`p=5` 时，$`Y=2X^2+X+2`，$`Z=X`。两个分圆因子的和为 $`Y`，而它们的差只在一次项上出现 $`\sqrt5`。

# 单位根的弦长乘积
%%%
tag := "cyclotomic-chord-products"
file := "cyclotomic-chord-products"
%%%

设 $`q\ge1`，$`\zeta_q=e^{2\pi i/q}`。取所有从 $`1` 指向其余 $`q` 次单位根的弦，将相应的复数因子相乘，有

$$`\prod_{n=1}^{q-1}(1-\zeta_q^n)=q.`

将 $`(X^q-1)/(X-1)=1+X+\cdots+X^{q-1}` 按非平凡单位根分解，再代入 $`X=1` 就得到这个公式。$`q=1` 时，两端都是一。

{docstring AnalyticNumberTheory.AnalyticTools.isPrimitiveRoot_stdAddChar_one}

{docstring AnalyticNumberTheory.AnalyticTools.prod_one_sub_stdAddChar}

由于 $`0<\pi n/q<\pi`，弦长等于正数 $`2\sin(\pi n/q)`。对上式取绝对值，便有

$$`\prod_{n=1}^{q-1}2\sin(\pi n/q)=q.`

{docstring AnalyticNumberTheory.AnalyticTools.norm_one_sub_stdAddChar_nat}

{docstring AnalyticNumberTheory.AnalyticTools.prod_two_sin_pi_mul_div}

# 线性素数指数和的权重
%%%
tag := "linear-prime-exponential-sums"
file := "linear-prime-sums"
%%%

写 $`e(t)=\exp(2\pi it)`。同一频率 $`\alpha` 给出三个不同的有限和

$$`\Psi_\alpha(x)=\sum_{n\le x}\Lambda(n)e(\alpha n),\qquad
   \Theta_\alpha(x)=\sum_{p\le x}(\log p)e(\alpha p),\qquad
   P_\alpha(x)=\sum_{p\le x}e(\alpha p).`

前两个和相差的项全来自高次素数幂。逐项取模就有 $`|\Psi_\alpha(x)-\Theta_\alpha(x)|\le\psi(x)-\vartheta(x)`。对 $`x>1`，每个 $`p\le x` 还满足 $`1-\log p/\log x\ge0`，这给出去掉对数权重时的点态误差。

{docstring norm_primeExpSum_sub_logPrimeExpSum_le}

{docstring norm_unweightedPrimeExpSum_sub_div_log_le}

当 $`|\,\alpha-a/q\,|\le q^{-2}`、$`(a,q)=1` 且 $`x\ge2` 时，令

$$`V(x,q)=xq^{-1/2}+x^{4/5}+\sqrt{xq}.`

{index}[Vaughan 恒等式]把 von Mangoldt 加权和分解为可以分别估计的双线性和，给出 $`|\Psi_\alpha(x)|\le 10000 V(x,q)\log^4 x`。再用高次素数幂的总权重界，可得 $`|\Theta_\alpha(x)|\le 10016 V(x,q)\log^4 x`。

{docstring vinogradov_prime_exp_sum_bound}

{docstring logPrimeExpSum_vaughan_bound}

对无权和，从 $`\lceil\sqrt x\rceil` 处分开求和。小素数的贡献至多为 $`2\sqrt x`。在剩余部分对单调权 $`1/\log p` 使用 Abel 求和，若截至 $`x` 的对数加权部分和的模都不超过 $`H`，这一部分至多为 $`4H/\log x`。这一步保留了 $`q` 的依赖，并把 $`\log^4 x` 降为 $`\log^3 x`。

{docstring AnalyticNumberTheory.PrimeDistribution.norm_sum_primes_le_sqrt_add_of_log_bound}

{docstring unweightedPrimeExpSum_vaughan_bound}

更一般地，设 $`V\ge\sqrt x`，$`L=1+\log x`，$`k` 为非负整数。剔除高次素数幂时，$`CVL^{k+1}` 变为 $`(C+2)VL^{k+1}`。若所有中间截点的素数对数加权和都满足 $`CVL^{k+1}` 的上界，则 $`x\ge2` 时，无权和至多为 $`(2+12C)VL^k`。

{docstring norm_logPrimeExpSum_le_of_primeExpSum}

{docstring norm_unweightedPrimeExpSum_le_of_logPrimeExpSum}

若 $`0<Q\le x^{2/5}` 且 $`Q\le q\le x/Q`，则 $`V(x,q)\le 3x/\sqrt Q`。例如取 $`Q=x^{2/5}`，所有 $`x^{2/5}\le q\le x^{3/5}` 都给出 $`P_\alpha(x)\ll x^{4/5}\log^3 x`。

{docstring prime_exp_sums_balanced_bound}

# 从特征平均到有理频率
%%%
tag := "rational-prime-sums-density"
file := "rational-prime-sums"
%%%

取 $`(a,q)=1`。在可逆剩余类上展开 $`e(an/q)`，特征 $`\chi` 的系数绝对值至多为 $`\sqrt{\operatorname{cond}(\chi)}/\varphi(q)\le\sqrt q/\varphi(q)`。不可逆剩余类上只有素数底数整除 $`q` 的素数幂有贡献，其总权重至多为 $`(\log q/\log2)\log y`。

{docstring norm_primeExpSum_le_character_mean}

在{ref "fixed-modulus-character-means"}[固定模数的特征平均]中乘入这个 Gauss 系数界，再用 $`q/\varphi(q)\le6(1+\log q)`。对于 $`x\ge4`、$`1\le q\le x` 和任意 $`0\le y\le x`，这给出

$$`\left|\sum_{n\le y}\Lambda(n)e(an/q)\right|
 \ll \left(\frac{x}{\sqrt q}+x^{4/5}q^{1/10}+\sqrt{xq}\right)(1+\log x)^{11}.`

在这里，中间的 $`q^{1/10}` 来自零点平均中的 $`q^{3/5}` 与 Gauss 系数中的 $`q^{-1/2}`。整数分子可以为负，改变频率的符号会把整个素数和变为其复共轭。

{docstring primeExpSum_rational_zero_density}

# 从有理逼近到实频率
%%%
tag := "density-real-prime-frequencies"
file := "prime-frequency-approximation"
%%%

给定既约分数 $`a/q`，设 $`|\alpha-a/q|\le q^{-2}`。若 $`x|\alpha-a/q|\le2`，对{ref "rational-prime-sums-density"}[有理频率的估计]作一次 Abel 求和，就能控制实频率 $`\alpha`。频率移动 $`\beta` 至多使部分和界增加因子 $`1+2\pi x|\beta|`。

{docstring norm_primeExpSum_shift_of_bound}

当 $`x|\alpha-a/q|>2` 时，以 $`x/q` 为分母上限重新作 Dirichlet 逼近。两个不同既约分数的间距至少是其分母乘积的倒数。由此得到第二个分数 $`b/r`，满足

$$`\frac q2<r\le\frac{x}{q},\qquad x|\alpha-b/r|<2.`

{docstring AnalyticNumberTheory.AdditiveNumberTheory.exists_narrow_rational_approximation}

将 $`r\le x/q` 代入有理频率估计，原来的中间项至多为 $`x^{4/5}(x/q)^{1/10}=x^{9/10}q^{-1/10}`。合并宽、窄两种情形，令

$$`W(x,q)=\frac{x}{\sqrt q}+x^{4/5}q^{1/10}+\sqrt{xq}+\frac{x^{9/10}}{q^{1/10}}.`

于是 $`x\ge4` 时，对每个 $`0\le y\le x` 都有 $`|\Psi_\alpha(y)|\ll W(x,q)(1+\log x)^{11}`。

{docstring primeExpSum_zero_density}

去掉高次素数幂得到素数对数加权和的同一上界，再用{ref "linear-prime-exponential-sums"}[分部求和去掉素数对数]，无权和节省一个对数因子。当 $`0<Q\le x^{1/4}` 且 $`Q\le q\le x/Q`，四项都不超过 $`x/\sqrt Q`。在这个区间，三种素数和共享分母节省 $`Q^{-1/2}`。

{docstring logPrimeExpSum_zero_density}

{docstring unweightedPrimeExpSum_zero_density}

{docstring densityPrimeScale_le_of_denominator_range}

{docstring prime_sums_zero_density_balanced}

# 有理频率处的平滑素数和
%%%
tag := "logarithmic-prime-character-sums"
file := "smoothed-prime-sums"
%%%

在{ref "linear-prime-exponential-sums"}[von Mangoldt 指数和]中加入 $`\log(x/n)`，记所得的和为 $`S_1(\alpha,x)`。在有理频率 $`\alpha=a/q`，指数相位在每个剩余类上恒定。对可逆剩余类用 Dirichlet 特征展开，得到系数 $`\tau(\overline\chi,a)/\varphi(q)`。对每个特征，相应的平滑和在 $`\sigma>1` 时等于

$$`\frac1{2\pi}\int_{\mathbb R}
    \frac{-L'(\sigma+it,\chi)}{L(\sigma+it,\chi)}
    \frac{x^{\sigma+it}}{(\sigma+it)^2}\,dt.`

这条等式由{ref "logarithmic-perron"}[对数平滑的 Perron 公式]给出，对本原和非本原特征都成立。

{docstring logSmoothedPsiChar_eq_logDeriv_integral}

不可逆剩余类中有贡献的项是素数底数整除 $`q` 的素数幂。截至 $`t`，它们的总权重至多为 $`(\log q/\log 2)\log t`。从 $`1` 到 $`x` 对此界关于 $`dt/t` 积分，得到平滑特征展开的总误差至多为 $`\log q\,(\log x)^2/(2\log 2)`。

{docstring norm_logSmoothedPrimeExpSum_sub_characters}

从 $`x` 移到 $`y>x` 时，原有各项的权重全都增加 $`\log(y/x)`。因此 $`S_1(\alpha,y)-S_1(\alpha,x)` 的主项是 $`\log(y/x)\Psi_\alpha(x)`，近似误差只取决于短区间 $`(x,y]` 的 von Mangoldt 质量，至多为 $`\log(y/x)(\psi(y)-\psi(x))`。

{docstring norm_logSmoothedPrimeExpSum_difference}

# 素数权与 Möbius 权的短特征多项式
%%%
tag := "short-prime-polynomial-moments"
file := "short-polynomial-moments"
%%%

设 $`s=1/2+it`，记 $`P_a(s,\chi)=\sum_{n\le N}a_n\chi(n)n^{-s}`。平方后的多项式长为 $`N^2`，其中 $`k` 的系数是所有 $`uv=k`、$`u,v\le N` 的 $`a_ua_v` 之和。把{ref "critical-pointwise-character-means"}[固定模数特征均方]用在这个平方上，即可对任意给定的高度估计四阶矩。

{docstring AnalyticNumberTheory.DirichletLFunctions.critical_polynomial_fourth_energy}

当 $`|a_n|\le1` 时，平方系数的模至多为 $`d(k)`。利用{ref "divisor-power-means"}[除数函数的调和二阶矩]可得
$`\sum_{\chi\bmod q}|P_a(s,\chi)|^4\le(q+N^2)(1+\log(N^2))^4`。
对 $`a_n=\mu(n)`，相应的二阶矩至多为 $`(q+N)(1+\log N)`。

{docstring AnalyticNumberTheory.DirichletLFunctions.bounded_critical_polynomial_fourth}

{docstring AnalyticNumberTheory.PrimeDistribution.fixed_modulus_mobius_polynomial_moments}

取 $`a_n=\Lambda(n)`。由 $`\sum_{u\mid k}\Lambda(u)=\log k`，平方系数 $`b_k` 至多为 $`(\log N)\log k`。再按乘积把 $`\sum b_k/k` 拆回 $`(\sum_{n\le N}\Lambda(n)/n)^2`，Mertens 第一估计便给出 $`\sum b_k^2/k\ll(1+\log N)^4`。因此二阶矩与四阶矩分别至多为 $`O((q+N)(1+\log N)^2)` 和 $`O((q+N^2)(1+\log N)^4)`，两个常数对模数和高度一致。

{docstring AnalyticNumberTheory.PrimeDistribution.norm_factorPairWeight_vonMangoldt_le}

{docstring AnalyticNumberTheory.PrimeDistribution.vonMangoldt_square_harmonic_energy}

{docstring AnalyticNumberTheory.PrimeDistribution.fixed_modulus_vonMangoldt_polynomial_moments}

# 平滑素数和的两条积分线
%%%
tag := "prime-two-contours"
file := "two-contours"
%%%

设 $`\chi` 是模 $`q\ge2` 的非主特征，$`X=\lfloor x\rfloor`。在系数上把 Möbius 函数截于 $`U`，把 von Mangoldt 函数截于 $`V\ge1`。记相应的短特征多项式为 $`M_U` 和 $`P_V`，再记截短系数的 Dirichlet 卷积所给出的多项式为 $`I_{U,V}`。它的长度至多为 $`UV`。临界线上的分子为

$$`E(s)=P_V(s)-M_U(s)L'(s,\chi)-I_{U,V}(s)L(s,\chi).`

{docstring primeContourRegularPart}

右侧积分线上的分子 $`B(s)` 由两个有限尾段相乘得到。第一段的系数为 $`\sum_{d\mid m,\,d>U}\mu(d)`，范围为 $`U<m\le X/V`。第二段的系数为 $`\Lambda(k)`，范围为 $`V<k\le X`。两段都带同一个特征的权。对数 Perron 核在 $`mk>x` 时取逆所得权重为零，故这个矩形范围精确给出原来的双曲线和。

{docstring primeContourTailPart}

用{ref "log-perron-contour-shift"}[归一化积分] $`\mathcal P_\sigma` 表示，两条积分线给出的恒等式是

$$`\sum_{n\le x}\Lambda(n)\chi(n)\log(x/n)
=\mathcal P_{1/2}(E;x)+\mathcal P_1(B;x).`

{docstring logSmoothedPsiChar_two_contours}

证明对 Vaughan 的系数恒等式使用有限求和，再对每一项应用{ref "critical-character-perron-inversion"}[非主特征的临界线反演]和有限多项式乘法公式。等式对所有正实 $`x` 成立，两项均绝对可积。

{docstring AnalyticNumberTheory.DirichletLFunctions.logPerron_intervalCharacter_product}

在 $`\Re s=1` 上，$`|x^s|=x`，而 $`(2\pi)^{-1}\int_{\mathbb R}(1+t^2)^{-1}\,dt=1/2`，因此尾项的特征平均带有精确因子 $`x/2`。分别对两个因子应用{ref "fixed-modulus-tail-energy"}[剩余类尾和估计]。Möbius 尾段的系数由 $`d(m)` 控制，素数尾段使用 Mertens 的带权估计。

{docstring typeII_tail_polynomial_energy}

{docstring vonMangoldt_tail_polynomial_energy}

{docstring primeContourTail_integral_mean}

# 平滑素数特征和的固定模数平均
%%%
tag := "smoothed-prime-character-mean"
file := "smoothed-character-mean"
%%%

设 $`2\le q\le x`，写 $`L=1+\log x`。在{ref "prime-two-contours"}[双直线分解]中取相等的整数截断 $`A`。临界线上的短多项式长度依次为 $`A,A,A^2`。若 $`A^2\le x`，记 $`R=\sqrt q+A`，则三个多项式在特征群上的平方和开根后分别至多为 $`4RL,RL,RL^2`。这些界在每个实高度上成立。

{docstring primeContour_short_scale}

在临界线上对每个乘积使用 Cauchy 不等式，再把 $`L(s,\chi)` 和 $`L'(s,\chi)` 的{ref "critical-pointwise-character-means"}[特征均方]关于 $`dt/|s|^2` 积分，得到左侧积分的绝对值之和。右侧积分则使用尾段的剩余类估计。两侧的上界分别为

$$`C\sqrt x\sqrt q\,(\sqrt q+A)L^3,\qquad
2x(q/A+L)L^3.`

{docstring primeContourRegular_integral_mean}

{docstring primeContourTail_balanced}

取 $`Y=(xq)^{1/4}` 和 $`A=\lfloor Y\rfloor`。由 $`Y/2\le A\le Y` 和 $`\sqrt q\le Y`，两侧依赖截断的项都至多为常数倍的 $`(xq)^{3/4}L^3`。因此平滑特征和 $`\psi_1(x,\chi)=\sum_{n\le x}\chi(n)\Lambda(n)\log(x/n)` 满足

$$`\sum_{\chi\bmod q,\ \chi\ne\chi_0}|\psi_1(x,\chi)|
\ll xL^4+(xq)^{3/4}L^3.`

{docstring exists_primeContour_cutoff}

{docstring logSmoothedPsiChar_nonprincipal_mean}

# 平滑素数指数和的有理频率界
%%%
tag := "smoothed-rational-prime-bound"
file := "smoothed-rational-bound"
%%%

把 Chebyshev 的初等估计 $`|\psi(t,\chi)|\le(\log 4+4)t` 从 $`1` 到 $`x` 关于 $`dt/t` 积分，即得 $`|\psi_1(x,\chi)|\le(\log 4+4)(x-1)`。将此界用于主特征后，{ref "smoothed-prime-character-mean"}[固定模数平均]也适用于整个特征群。模数为一时只有主特征。

{docstring norm_logSmoothedPsiChar_le}

{docstring logSmoothedPsiChar_mean}

在{ref "logarithmic-prime-character-sums"}[有理频率的特征展开]中，每个既约分子对应的 Gauss 系数绝对值至多为 $`\sqrt q/\varphi(q)`。结合 $`q/\varphi(q)\le6(1+\log q)`，对每个 $`1\le q\le x`、每个与 $`q` 互素的整数 $`a`，得到

$$`\left|\sum_{n\le x}\Lambda(n)e(an/q)\log(x/n)\right|
\ll \frac{x}{\sqrt q}(1+\log x)^5
+x^{3/4}q^{1/4}(1+\log x)^4.`

第一项随分母增大而减小，第二项随分母增大而增加。两个端点 $`q=1`、$`q=x` 均包含在估计中。

{docstring norm_logSmoothedPrimeExpSum_le_character_mean}

{docstring logSmoothedPrimeExpSum_rational_contour}

把 $`q/\varphi(q)` 保留到最后一步，模数的贡献可更精确地写为 $`\log\log(10q)`。由{ref "reciprocal-totient"}[欧拉函数的下界]，每个 Gauss 系数至多为常数倍的 $`\sqrt{\operatorname{cond}(\chi)}\log\log(10q)/q`。平滑和因此满足

$$`|S_1(a/q,x)|\ll
\log\log(10q)\left(\frac{x}{\sqrt q}(1+\log x)^4
+x^{3/4}q^{1/4}(1+\log x)^3\right).`

{docstring AnalyticNumberTheory.AdditiveNumberTheory.rationalCharacterCoefficient_loglog}

{docstring logSmoothedPrimeExpSum_rational_totient}

{docstring logSmoothedPrimeExpSum_rational_loglog}

# 用对数平滑和恢复截断素数和
%%%
tag := "prime-log-desmoothing"
file := "logarithmic-desmoothing"
%%%

写 $`S(\alpha,x)=\sum_{n\le x}\Lambda(n)e(\alpha n)`，用 $`S_1` 表示再乘 $`\log(x/n)` 后的和。设 $`1\le x<y`。两个平滑和相减，所有 $`n\le x` 的项都得到同一个因子 $`\log(y/x)`。除以它后，余项至多为 $`\psi(y)-\psi(x)`。区间 $`(x,y]` 中每项的 von Mangoldt 权重至多为 $`\log y`，其中的整数个数至多为 $`y-x+1`。

{docstring AnalyticNumberTheory.PrimeDistribution.psi_sub_le_length_mul_log}

{docstring norm_primeExpSum_le_logSmoothed_difference}

假定 $`[x,2x]` 上的每个平滑和的模都不超过 $`M`，且 $`M\ge L=1+\log x`。取 $`H=\sqrt{xM/L}`。当 $`H<x` 时选 $`y=x+H`，于是 $`\log(y/x)\ge H/(2x)`。两种误差分别来自端点的平滑和与短区间的素数幂，均为 $`O(\sqrt{xLM})`。当 $`H\ge x` 时，Chebyshev 的初等上界已足够。对任意实频率，最终得到 $`|S(\alpha,x)|\le8\sqrt{xLM}`。

{docstring norm_primeExpSum_le_of_logSmoothed_bound}

# 有理频率的截断素数和
%%%
tag := "sharp-rational-contour"
file := "sharp-rational-contour"
%%%

对既约分数 $`a/q`，记{ref "smoothed-rational-prime-bound"}[平滑和的两项上界]为 $`T(x,q)`，省略绝对常数。端点从 $`x` 移到 $`[x,2x]` 内的任意点，$`T` 最多增大 $`64` 倍。因而可把同一个上界代入{ref "prime-log-desmoothing"}[有限差分估计]。

{docstring primeContourSmoothedScale_le_double}

由 $`\sqrt{u+v}\le\sqrt u+\sqrt v`，$`\sqrt{x(1+\log x)\,T(x,q)}` 展开为两项上界。对 $`1\le q\le x`，写 $`L=1+\log x`，得到

$$`\left|\sum_{n\le x}\Lambda(n)e(an/q)\right|
\ll \frac{x}{q^{1/4}}L^3 + x^{7/8}q^{1/8}L^{5/2}.`

{docstring sqrt_primeContourSmoothedScale_le}

{docstring primeExpSum_rational_contour}

若 $`1\le Q\le q^2` 且 $`qQ\le x`，则 $`q^{-1/2}\le Q^{-1/4}`，且 $`x^{3/4}q^{1/4}\le xQ^{-1/4}`。平滑和由此节省因子 $`Q^{-1/4}`，去掉平滑权重后的和节省 $`Q^{-1/8}`。

{docstring primeContourScales_le_of_denominator_range}

{docstring primeExpSums_rational_contour_balanced}

# 双直线法在实频率处的素数和
%%%
tag := "real-prime-contour"
file := "real-prime-contour"
%%%

设 $`a/q` 为既约分数，$`|\alpha-a/q|\le q^{-2}`。为了从{ref "sharp-rational-contour"}[有理频率界]转移到 $`\alpha`，先对每个中间端点 $`0\le t\le x` 取同一个上界。若 $`t<q`，用 $`t\le x^{7/8}q^{1/8}` 就能吸收初等估计。

{docstring primeExpSum_rational_contour_uniform}

当 $`x|\alpha-a/q|\le2` 时，分部求和转移相位的因子至多为 $`1+4\pi`。否则利用{ref "density-real-prime-frequencies"}[Farey 分数之间的间距]，取一个距离 $`\alpha` 小于 $`2/x` 的新分数 $`b/r`，其中 $`q/2<r\le x/q`。前一条件控制 $`x/r^{1/4}`，后一条件给出 $`x^{7/8}r^{1/8}\le x/q^{1/8}`。

{docstring primeContour_scale_of_refinement}

因此，令 $`W=x/q^{1/8}+x^{7/8}q^{1/8}` 和 $`L=1+\log x`，可得

$$`|\Psi_\alpha(y)|\ll WL^3\qquad(0\le y\le x,\ x\ge1).`

{docstring primeExpSum_contour}

对数加权素数和也满足 $`O(WL^3)`，无权素数和满足 $`O(WL^2)`。对每个 $`Q>0` 和 $`Q\le q\le x/Q`，两项各自至多为 $`x/Q^{1/8}`，三个和因此共享这个分母节省。证明中的绝对常数对分子、分母和实频率一致。

{docstring logPrimeExpSum_contour}

{docstring unweightedPrimeExpSum_contour}

{docstring prime_sums_contour_balanced}

# 例外实零点的傅里叶主项
%%%
tag := "exceptional-fourier-term"
file := "exceptional-fourier-term"
%%%

{index}[例外实零点的傅里叶积分]在{ref "exceptional-character-main-term"}[小模数的特征显式公式]中，单实零点 $`\beta` 的贡献是 $`-(y^\beta-1)/\beta`。把和中的每一项乘以 $`e(zn)=\exp(2\pi i zn)` 后，对应的主项变为 $`-I_\beta(y,z)`，其中

$$`I_\beta(y,z)=\int_1^y t^{\beta-1}e(zt)\,dt,\qquad
\lvert I_\beta(y,z)\rvert\le\frac{2y}{1+y\lvert z\rvert}\quad(y\ge1,\ \beta\le1).`

这个界在 $`z=0` 和 $`\beta=1` 时也成立。线性相位的原函数在非零频率处给出与 $`1/\lvert z\rvert` 成正比的界，再对递减的实幂权作分部积分即可。

{docstring AnalyticNumberTheory.AdditiveNumberTheory.powerWeightFourierIntegral}

{docstring AnalyticNumberTheory.AdditiveNumberTheory.norm_integral_e_linear}

{docstring AnalyticNumberTheory.AdditiveNumberTheory.norm_powerWeightFourierIntegral_le}

设算术序列的部分和在 $`[1,y]` 上与可微函数 $`F` 相差至多 $`E`，且 $`F(1)=0`、$`F'` 连续。连续 Abel 求和给出

$$`\left\lvert\sum_{n\le y,\ n\ge1}a_n e(zn)-\int_1^y F'(t)e(zt)\,dt\right\rvert
\le E(1+2\pi y\lvert z\rvert).`

{docstring AnalyticNumberTheory.AdditiveNumberTheory.norm_expSum_sub_integral_of_partial_sums}

{docstring AnalyticNumberTheory.AdditiveNumberTheory.norm_expSum_sub_powerWeightFourierIntegral}

对 $`q\le\exp(\kappa\sqrt{\log x})` 的非主特征，可以取 $`E=Cx\exp(-(\kappa/2)\sqrt{\log x})`。同一个例外本原特征适用于整批模数；对它诱导的每个特征，零点 $`\beta` 的选择同时适用于 $`1\le y\le x` 和所有实频率 $`z`。

{docstring AnalyticNumberTheory.AdditiveNumberTheory.characterPrimeSum_sub_powerWeight}

{docstring AnalyticNumberTheory.AdditiveNumberTheory.page_characterPrimeSum_explicit}

# 小分母有理频率附近的两项估计
%%%
tag := "small-denominator-expansion"
file := "small-denominator-expansion"
%%%

{index}[小分母与实频移]设 $`q\le e^{\kappa\sqrt{\log x}}`，$`\gcd(a,q)=1`，$`1\le y\le x`，$`x\ge2`。对任意实数 $`z`，von Mangoldt 加权指数和 $`S(y,\alpha)=\sum_{n\le y}\Lambda(n)e(\alpha n)` 满足

$$`\left\lvert S\!\left(y,\frac aq+z\right)\right\rvert
\ll \frac{\log\log(10q)}{\sqrt q}\frac{y}{1+y\lvert z\rvert}
+qx e^{-b\sqrt{\log x}}(1+2\pi y\lvert z\rvert).`

这里 $`b,\kappa` 均为绝对正常数。第一项来自{ref "principal-uniform-main-term"}[主特征的线性主项]和{ref "exceptional-fourier-term"}[可能的例外实零点]。两个主项都具有同样的频率衰减。第二项控制其余特征以及各主项的部分求和误差。

{docstring primeExpSum_small_denominator_expansion}

对固定的模数，导子和诱导它的本原特征唯一确定原来的特征。因此，在正交展开里，至多两个系数需要乘以第一项中的傅里叶积分界；其余项只累积一致误差。

{docstring AnalyticNumberTheory.AdditiveNumberTheory.character_inducingPair_injective}

{docstring AnalyticNumberTheory.AdditiveNumberTheory.norm_sum_rationalCharacterCoefficient_exceptional}

在与 $`q` 互素的指标上，有限特征反演精确恢复有理加法相位；在其余指标上，展开等于零。给每项再乘以 $`e(zn)` 保持其模，因而丢弃的素数幂对任何实数 $`z` 的总误差仍至多为 $`(\log q)(\log y)/\log 2`。

{docstring AnalyticNumberTheory.AdditiveNumberTheory.sum_rationalCharacterCoefficient_mul_char}

{docstring AnalyticNumberTheory.AdditiveNumberTheory.norm_primeExpSum_shift_sub_character_expansion}

# 小分母主弧上的三种素数和
%%%
tag := "small-denominator-prime-sums"
file := "small-denominator-prime-sums"
%%%

{index}[小分母主弧]令 $`u=\sqrt{\log x}`。存在绝对常数 $`\eta,C>0`，使得对 $`x\ge2`、既约分数 $`a/q` 和实数 $`z`，只要 $`q\le e^{\eta u}` 且 $`x\lvert z\rvert\le e^{\eta u}`，就可以用同一个量控制三个素数指数和。写 $`\alpha=a/q+z` 并置

$$`V(x,q,z)=\frac{x\log\log(10q)}{\sqrt q\,(1+x\lvert z\rvert)}.`

则每个 $`1\le y\le x` 都满足

$$`\left\lvert\sum_{n\le y}\Lambda(n)e(\alpha n)\right\rvert\le CV(x,q,z),
\qquad \left\lvert\sum_{p\le y}(\log p)e(\alpha p)\right\rvert\le CV(x,q,z).`

无权和还节省一个对数：

$$`\left\lvert\sum_{p\le x} e(\alpha p)\right\rvert
\le C\,\frac{V(x,q,z)}{1+\log x}.`

这三个不等式包括 $`q=1`、$`z=0` 和负分子。在弧中心，频率因子等于一；离开中心时，它随 $`x\lvert z\rvert` 增大而衰减。

{docstring smallDenominatorPrimeScale}

{docstring primeExpSum_small_denominator}

{docstring prime_sums_small_denominator}

在{ref "small-denominator-expansion"}[小分母的两项估计]中选 $`4\eta\le b`。移到不等式的同一侧后，分母、弧宽和部分求和引入的因子合计至多是 $`e^{4\eta u}` 的常数倍，因而被 $`e^{-bu}` 吸收。去掉高次素数幂的代价为 $`O(\sqrt x)`。对素数作部分求和时，先分出 $`p\le\sqrt x`，其余项用对数权和的统一端点界估计。

{docstring smallDenominator_error_absorption}

{docstring sqrt_mul_log_le_smallDenominatorPrimeScale}

# 有限 Poisson 求和与倒数相位
%%%
tag := "poisson-reciprocal-phase"
file := "reciprocal-phase"
%%%

{index}[有限 Poisson 求和]设整数端点为 $`a<b`，相位导数单调且取值在 $`[\alpha,\beta]` 内。下面的定理在声明所列的延长区间上要求导数界。它把 $`\sum_{a<n\le b}e(f(n))` 化成有限多个积分 $`\int_a^b e(f(t)-mt)\,dt`。只需保留 $`\lfloor\alpha\rfloor-1\le m\le\lceil\beta\rceil+1`，总误差至多为 $`64(1+\log(2+\beta-\alpha))`。

{docstring vanDerCorput_poisson_sharp}

对 $`e(A/t+vt)`，驻点 $`t=\sqrt{A/v}` 落在 $`[a,b]` 内恰对应于 $`A/b^2\le v\le A/a^2`。以 $`r=\sqrt{A/v}` 和 $`w=(t-r)/\sqrt{t}` 代换后，相位恰为 $`2vr+vw^2`。由 Fresnel 积分 $`\int_0^\infty e(w^2)\,dw=(1+i)/4`，可读出驻相主项

$$`\frac{1+i}{2}\, A^{1/4}v^{-3/4}e(2\sqrt{Av}).`

当 $`0<a\le b\le2a` 且 $`A>0`，形式化估计同时控制两端点的截断误差，允许驻点与端点重合。

{docstring AnalyticNumberTheory.AnalyticTools.tendsto_integral_fresnel_half}

{docstring reciprocal_transform_integral}

把有限 Poisson 求和与驻相估计合用，就得到倒数相位的离散变换。整数 $`a<n\le b` 对应半开频率区间 $`A/b^2<m\le A/a^2`。当 $`1\le a\le b\le2^J a` 时，余项至多为
$`249J(1+\sqrt{b^3/A})(1+\log(6+4A/a^2))`。半开区间保证拼接相邻区间时端点频率只出现一次。{ref "divisor-voronoi-formula"}[除数问题的截断公式]就是这一变换的应用。

{docstring reciprocal_vanDerCorput_interval}

# 高阶导数检验
%%%
tag := "higher-derivative-tests"
file := "higher-derivatives"
%%%

设 $`k\ge2` 为整数，区间长度不超过 $`M`，且相位的连续 $`k` 阶导数处处满足 $`0<\lambda\le |f^{(k)}(t)|\le c\lambda`。取 $`\alpha=1/(2^k-2)`。van der Corput 的导数检验给出

$$`\left|\sum_{a<n\le b}e(f(n))\right|
 \ll_{k,c} M\lambda^\alpha + M^{1-2^{2-k}}\lambda^{-\alpha}.`

当 $`k=2` 时，右边是 $`M\sqrt{\lambda}+1/\sqrt{\lambda}`。提高一阶时，对相位作 Weyl 差分，由中值定理可用原相位的高阶导数控制差分相位的导数，然后选取差分长度。

{docstring vanDerCorput_higher_derivative}
