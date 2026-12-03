import AnalyticNumberTheory.PrimeDistribution.BarbanDavenportHalberstam
import AnalyticNumberTheory.PrimeDistribution.BombieriVinogradovByZeroDensity
import AnalyticNumberTheory.PrimeDistribution.BombieriVinogradovPrimeCounting
import AnalyticNumberTheory.PrimeDistribution.ReducedPrimeClassMoments
import AnalyticNumberTheory.PrimeDistribution.ThetaProgressionVariance
import AnalyticNumberTheory.PrimeDistribution.CongruentPrimePairs
import AnalyticNumberTheory.PrimeDistribution.ThetaVarianceCentering
import AnalyticNumberTheory.PrimeDistribution.ThetaVarianceDiagonal
import AnalyticNumberTheory.PrimeDistribution.BarbanPrimePairReduction
import AnalyticNumberTheory.PrimeDistribution.PrimePairDivisorSwitch
import AnalyticNumberTheory.PrimeDistribution.PrimePairSliceWeights
import AnalyticNumberTheory.PrimeDistribution.PrimePairSliceEstimate
import AnalyticNumberTheory.PrimeDistribution.HooleyPrimePairTail
import AnalyticNumberTheory.PrimeDistribution.PrimeWeightedBarbanBound
import AnalyticNumberTheory.PrimeDistribution.HooleyVarianceInterval
import AnalyticNumberTheory.PrimeDistribution.HooleyVarianceConstants
import AnalyticNumberTheory.PrimeDistribution.LogarithmicVarianceCutoff
import AnalyticNumberTheory.PrimeDistribution.HooleyVariance
import AnalyticNumberTheory.PrimeDistribution.SparseModulusVariance
import AnalyticNumberTheory.PrimeDistribution.SingleModulusVariance
import AnalyticNumberTheory.PrimeDistribution.HooleyModulusConstant
import AnalyticNumberTheory.PrimeDistribution.SharpCharacterPerronDifference
import AnalyticNumberTheory.PrimeDistribution.ConductorBlockMeans
import AnalyticNumberTheory.PrimeDistribution.ConductorTailPolynomialEnergy
import AnalyticNumberTheory.PrimeDistribution.ConductorPrimeTailMean
import AnalyticNumberTheory.PrimeDistribution.MaximalCharacterContourBound
import AnalyticNumberTheory.ExponentialSums.FactoredPrimeContour
import AnalyticNumberTheory.PrimeDistribution.ConductorShortPrimeMoments
import AnalyticNumberTheory.PrimeDistribution.ConductorCriticalNumerator
import AnalyticNumberTheory.PrimeDistribution.ConductorRegularContourMean
import AnalyticNumberTheory.PrimeDistribution.ConductorTwoContourBound
import AnalyticNumberTheory.PrimeDistribution.LargeConductorContourMean
import AnalyticNumberTheory.PrimeDistribution.ContourConductorLogSaving
import AnalyticNumberTheory.PrimeDistribution.BombieriVinogradovByContours
import AnalyticNumberTheory.PrimeDistribution.MaximalProgressionUnderGRH
import AnalyticNumberTheory.PrimeDistribution.BombieriVinogradovUnderGRH
import AnalyticNumberTheory.PrimeDistribution.DilatedProgressionWeights
import AnalyticNumberTheory.PrimeDistribution.ConcentratedDilationWeights
import AnalyticNumberTheory.PrimeDistribution.DilationWeightObstruction
import VersoManual

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open AnalyticNumberTheory.PrimeDistribution

#doc (Manual) "Bombieri–Vinogradov 平均值定理" =>
%%%
tag := "bombieri-vinogradov"
file := "bombieri-vinogradov"
%%%

{index}[Bombieri–Vinogradov 定理]设 $`E(x;q)` 为 $`|\psi(x;q,a)-x/\varphi(q)|` 在模 $`q` 的简化剩余类上的最大值。对任意固定实数 $`A`，存在 $`B,C`，使得在 $`x\ge2` 且 $`1\le Q\le\sqrt x/(\log x)^B` 时有

$$`\sum_{q\le Q}E(x;q)\le C\frac{x}{(\log x)^A}.`

这里对剩余类取最大值，对模数求和。这个量词次序使模数的范围能从{ref "primes-in-progressions"}[逐模数的对数幂范围]延伸到接近平方根。

{docstring bombieriVinogradov}

特征正交关系将问题化为原始特征和的平均估计。对小导子，Siegel–Walfisz 估计的指数衰减吸收了导子个数带来的对数因子。

{docstring sum_smallConductor_psiChar_le}

对大导子，Vaughan 恒等式把素数和分成两类。第一类的短变量可以直接求和，另一个变量上的特征在完整周期中相消。第二类的双线性和带有 $`mn\le x` 的双曲截断。将列区间二分，在每层应用{ref "sieve-methods"}[乘法大筛]，可以处理随行变量改变的求和终点。

{docstring primitiveCharacterMean_cutoff_pow_two}

扣除高次素数幂的贡献后，$`\theta(x;q,a)` 同样满足这一平均值估计。

{docstring bombieriVinogradov_theta}

# 对截点也取上确界
%%%
file := "maximal-endpoints"
tag := "maximal-endpoints"
%%%

对每个模数，可以分别在 $`0\le y\le x` 和简化剩余类上取上确界，再将所得误差相加。于是每个模数甚至可以选取不同的截点。证明将区间划成对数幂个小段，用固定截点定理控制网格点，用单调性控制相邻网格点之间的变化。

{docstring bombieriVinogradov_maximal}

{docstring bombieriVinogradov_maximal_theta}

对素数计数函数作分部求和，主项变成 $`\mathrm{Li}(y)/\varphi(q)`，其中 $`\mathrm{Li}(y)=\int_2^y dt/\log t`。此时截点的范围是 $`2\le y\le x`。

{docstring bombieriVinogradov_piAP}


# 由零密度估计控制显式公式中的零点和
%%%
tag := "primitive-family-zero-weights"
file := "primitive-family-zero-weights"
%%%

{index}[加权零点和]设 $`Q\ge1`、$`T,x\ge2`，并记 $`H=Q^2T`。对每个导子不超过 $`Q` 的原始特征，把开临界带中 $`|\Im\rho|\le T` 的每个零点按重数计入。有

$$`\sum_{q\le Q}\sum_{\chi\bmod q}^{*}\ \sum_{\rho=\beta+i\gamma}x^\beta
\ll \bigl(\sqrt{x}\,H+xH^{1/3}\bigr)\log x\,(\log(QT))^8.`

{docstring primitive_family_zero_power_sum}

当 $`\beta\le1/2` 时，每个权重至多是 $`\sqrt{x}`，可以直接使用族的零点总数界。对右半带，在实部方向作分部求和，得到含有尾计数 $`N(\sigma,T)` 的积分。{ref "primitive-family-ingham-density"}[Ingham 估计]的指数不超过 $`(5-4\sigma)/3`。乘上 $`x^\sigma` 后，上界的对数是 $`\sigma` 的一次函数，所以最大值出现在 $`1/2` 或 $`1`。这两个端点分别给出 $`\sqrt{x}H` 和 $`xH^{1/3}`。

{docstring AnalyticNumberTheory.AnalyticTools.weighted_rpow_sum_le_of_tail}

{docstring density_weight_affine_le}

显式公式给虚部 $`\gamma` 的零点附上 $`1/(1+|\gamma|)` 的权重。把高度分成 $`1+|\gamma|\asymp 2^j` 的区间后，零点和估计中的 $`T` 项每层贡献一个常数，$`T^{1/3}` 项则给出收敛的几何级数。这样得到对所有 $`T\ge1` 成立的加权界，包括虚部为零的零点。

{docstring primitive_family_zero_reciprocal_sum}

取 $`T=\sqrt{x}`，设 $`1\le Q\le\sqrt{x}`、$`x\ge4`。导子不超过 $`2Q` 的原始特征族满足

$$`\sum_{q\le2Q}\sum_{\chi\bmod q}^{*}\sum_{|\gamma|\le\sqrt{x}}\frac{x^\beta}{1+|\gamma|}
\ll \sqrt{x}\,Q^2(\log x)^{10}+xQ^{2/3}(\log x)^9.`

{docstring primitive_dyadic_zero_reciprocal_sum}

# 从单个特征的显式公式到导子平均
%%%
tag := "density-mean-character-sums"
file := "density-mean-character-sums"
%%%

设 $`M_\chi(x)=\sup_{0\le y\le x}|\sum_{n\le y}\Lambda(n)\chi(n)|`。零密度证法所需的单特征输入是以下截断估计。对原始特征 $`\chi\bmod q`，其中 $`2\le q\le2\sqrt{x}`，要求

$$`M_\chi(x)\ll \sqrt{x}\,(1+\log(qx))^2+
 \sum_{|\gamma|\le\sqrt{x}}\frac{x^\beta}{1+|\gamma|}.`

{docstring PrimitivePsiExplicitBound}

应用{ref "character-truncated-explicit-formula"}[非主特征的截断显式公式]，对 $`Q<q\le R\le2Q` 求和，$`1/\varphi(q)` 的权与原始特征计数相配合，得到

$$`\sum_{Q<q\le R}\frac1{\varphi(q)}\sum_{\chi\bmod q}^{*}M_\chi(x)
\ll \sqrt{x}\,Q(\log x)^{11}+xQ^{-1/3}(\log x)^{10}.`

{docstring primitive_dyadic_mean_of_explicit_bound}

对 $`d<q\le D` 的各个二倍区间求和，第一项由最大的 $`D` 控制，第二项由最小的 $`d` 控制。这一步保留了上式的两个对数次数。

{docstring primitive_large_conductor_mean_of_density}

对给定的 $`A`，取 $`k=\max(0,\lceil A\rceil)`。Siegel–Walfisz 定理控制 $`q\le(\log x)^{3(k+10)}` 的小导子。若 $`D\le\sqrt{x}/(\log x)^{k+11}`，两个大导子项都至多是 $`O(x/(\log x)^A)`。下面的归约将这个估计接到算术级数中的 Bombieri–Vinogradov 定理。

在小导子估计中，可以在每个特征上分别取截点上确界。对于 $`y\ge\sqrt{x}`，Siegel–Walfisz 定理中的导子对数幂加倍便覆盖原范围；更小的 $`y` 由初等 Chebyshev 界控制。

{docstring sum_smallConductor_maximalPsiChar_le}

{docstring primitive_density_maximal_log_saving}

{docstring bombieriVinogradov_of_density_explicit}

把每个特征的截断公式代入导子平均，就得到零密度证法的无条件结论。设 $`x\ge4`、$`Q\ge1`。对于任意自然数 $`k`，若 $`Q\le\sqrt{x}/(\log x)^{k+12}`，则把每个模数的剩余类和截点 $`y` 分别最大化后，$`\psi` 的误差总和仍为 $`O_k(x/(\log x)^k)`。同一级别适用于 $`\theta` 和 $`\pi`，素数计数的主项为 $`\mathrm{Li}(y)/\varphi(q)`。

{docstring primitive_dyadic_mean_by_zero_density}

{docstring bombieriVinogradov_maximal_by_zero_density}

{docstring bombieriVinogradov_maximal_theta_by_zero_density}

{docstring bombieriVinogradov_maximal_pi_by_zero_density}

# 所有整数截点共用的两条积分轮廓
%%%
tag := "two-fixed-contours-for-sharp-prime-sums"
file := "two-fixed-contours-for-sharp-prime-sums"
%%%

对非主特征 $`\chi` 固定两个 Vaughan 截断参数以及整数上界 $`X`。临界线上的分子由短多项式、$`L` 和 $`L'` 组成，直线 $`\Re s=1` 上的分子是两个尾多项式之积。后者的求和范围可以在所有截点上固定，因为超出乘积限制的项经对数反演后权重为零。由此，$`\psi(N,\chi)` 在每个 $`1\le N\le X` 处都精确等于同一对轮廓在 $`N` 与 $`N+1/2` 处的归一化差。

{docstring AnalyticNumberTheory.PrimeDistribution.logSmoothedPsiChar_two_contours_fixed}

{docstring AnalyticNumberTheory.PrimeDistribution.psiChar_eq_two_contour_difference}

# 原始特征的倒欧拉权平均
%%%
tag := "reciprocal-totient-mean-on-a-conductor-block"
file := "reciprocal-totient-mean-on-a-conductor-block"
%%%

对 $`Q<q\le R` 的每个原始特征赋权 $`1/\varphi(q)`。这种写法可把每个模数上的特征求和合成一个有限加权和。它保持大小关系，与有限求和及常数倍交换，两个特征函数乘积的平均可用它们的加权二次矩控制。

{docstring AnalyticNumberTheory.PrimeDistribution.conductorBlockCharacters}

{docstring AnalyticNumberTheory.PrimeDistribution.conductorBlockMean}

{docstring AnalyticNumberTheory.PrimeDistribution.conductorBlockMean_eq_sum}

{docstring AnalyticNumberTheory.PrimeDistribution.conductorBlockMean_mul_le}

# 实部为一的尾多项式二次矩
%%%
tag := "large-sieve-energy-of-a-conductor-tail"
file := "large-sieve-energy-of-a-conductor-tail"
%%%

在 $`\Re s=1` 上写 $`P_\chi(s)=\sum_{A<n\le X}a_n\chi(n)n^{-s}`。若 $`X\le2^k` 且 $`A,Q\ge1`，倒欧拉权下 $`|P_\chi(s)|^2` 的导子区间平均至多为 $`k(2R/A+1/Q)\sum_{A<n\le X}|a_n|^2/n`。证明对每个二倍区间分别使用大筛，保留了下端点 $`A` 带来的节省。

{docstring AnalyticNumberTheory.PrimeDistribution.conductor_interval_polynomial_second_one}

{docstring AnalyticNumberTheory.PrimeDistribution.conductor_tail_polynomial_second}

# 素数双轮廓中长乘积的导子平均
%%%
tag := "dyadic-conductor-mean-of-the-prime-tail"
file := "dyadic-conductor-mean-of-the-prime-tail"
%%%

取 $`1\le D\le Q`，$`R\le2Q`，并使两个尾多项式都从 $`A=QD` 开始。第一个因子的系数由约数个数控制，第二个因子的对角和由 von Mangoldt 函数的 Mertens 估计控制。对两者应用加权 Cauchy–Schwarz，在直线 $`\Re s=1` 的每个高度，长乘积分子的导子平均至多为 $`40(1+\log X)^4/D`。

{docstring AnalyticNumberTheory.PrimeDistribution.conductor_prime_tail_mean}

{docstring AnalyticNumberTheory.PrimeDistribution.conductor_prime_tail_dyadic}

# 扭曲素数和在所有实截点上的轮廓上界
%%%
tag := "maximal-character-prime-sums-on-two-contours"
file := "maximal-character-prime-sums-on-two-contours"
%%%

令 $`\lfloor x\rfloor\le X`，并取 $`H=2X+1`。对于每个非主特征，$`\sup_{0\le y\le x}|\psi(y,\chi)|` 至多为两个整轴范数积分之和。临界线的因子是 $`3\sqrt X`，实部为一的直线因子是 $`3X`。取上确界时两个分子和积分权都保持固定，因此可对每个特征单独最大化，再对导子求和。

{docstring AnalyticNumberTheory.PrimeDistribution.maximalPsiCharNorm_le_two_contours}

# 临界素数轮廓中短卷积的精确分解
%%%
tag := "factorization-of-the-critical-prime-numerator"
file := "factorization-of-the-critical-prime-numerator"
%%%

令 $`M` 为截到 $`U` 的 Möbius 多项式，$`P` 为截到 $`V` 的 von Mangoldt 多项式。短卷积系数的完整多项式恰为 $`MP`，因此轮廓分子可写为 $`P-ML'-MPL`。这一恒等式允许在三重乘积中对 $`P` 使用二次矩，对 $`M` 和 $`L` 使用四阶矩。

{docstring AnalyticNumberTheory.ExponentialSums.vaughanTypeI_polynomial_eq_product}

{docstring AnalyticNumberTheory.ExponentialSums.primeContourRegularPart_eq_factored}

# 平衡截点下两个短多项式的矩
%%%
tag := "short-polynomial-moments-at-balanced-conductor-cutoffs"
file := "short-polynomial-moments-at-balanced-conductor-cutoffs"
%%%

设 $`1\le D\le Q\le X`，$`Q<q\le R\le2Q`，并把两个多项式同时截在 $`QD`。记 $`\ell=1+\log X`。素数多项式与 Möbius 多项式的导子二次矩分别至多为 $`130Q\ell^2` 与 $`10Q\ell^2`，后者的四阶矩至多为 $`1280QD^2\ell^4`。这些界对临界线上的高度一致。

{docstring AnalyticNumberTheory.PrimeDistribution.conductorBlockMean_one_le}

{docstring AnalyticNumberTheory.PrimeDistribution.conductor_short_prime_moments}

# 短多项式与 L 函数的混合乘积
%%%
tag := "mixed-products-in-the-critical-prime-numerator"
file := "mixed-products-in-the-critical-prime-numerator"
%%%

记 $`\ell=1+\log X`。将素数多项式除以 $`\ell`，将三重乘积中的 Möbius 多项式除以 $`\sqrt D\,\ell`，按各自的矩估计。取导子平均后，短多项式贡献至多 $`2000Q`，剩余两项为 $`|L|^4/\ell^4` 与 $`|L'|^4/\ell^8` 的导子平均，整体因子为 $`\sqrt D\,\ell^3`。

{docstring AnalyticNumberTheory.PrimeDistribution.familyPrimeRegular}

{docstring AnalyticNumberTheory.PrimeDistribution.familyPrimeRegular_eq}

{docstring AnalyticNumberTheory.PrimeDistribution.conductor_regular_numerator_le}

# 临界素数轮廓的整轴积分均值
%%%
tag := "integrated-critical-prime-conductor-mean"
file := "integrated-critical-prime-conductor-mean"
%%%

取 $`H=2X+1`，用尖锐 Perron 权积遍整条临界线。积分权本身的质量贡献一个对数。$`L` 和 $`L'` 的整轴四阶矩分别被 $`(1+\log X)^4` 与 $`(1+\log X)^8` 归一化，也各只余一个对数。由此得到临界分子积分的绝对均值界 $`O(Q\sqrt D(1+\log X)^4)`，常数对所有导子区间一致。

{docstring AnalyticNumberTheory.PrimeDistribution.continuous_familyPrimeRegular_critical}

{docstring AnalyticNumberTheory.PrimeDistribution.conductor_regular_integral_mean}

# 两条轮廓给出的逐段导子均值
%%%
tag := "dyadic-two-contour-prime-mean"
file := "dyadic-two-contour-prime-mean"
%%%

设 $`Q<q\le R\le2Q`，以 $`1/\varphi(q)` 为权对原始特征求和。所有截点共用同一个可积权，因此可先在每个特征上取最大值，再交换有限和与竖线积分。令 $`L=1+\log X`。取平衡的短截点后，两条竖线分别贡献 $`O(\sqrt X\,Q\sqrt D\,L^4)` 和 $`O(XL^5/D)`。这里 $`1\le D\le Q\le X`，而每个特征的截点可以独立选取。

{docstring AnalyticNumberTheory.PrimeDistribution.conductorBlockMean_weighted_integral}

{docstring AnalyticNumberTheory.PrimeDistribution.conductor_maximal_prime_le_integrals}

{docstring AnalyticNumberTheory.PrimeDistribution.primitive_dyadic_mean_by_contours}

# 大导子上的最大特征和
%%%
tag := "large-conductor-maximal-prime-mean"
file := "large-conductor-maximal-prime-mean"
%%%

固定 $`1\le d`，在从 $`d` 到 $`N` 的每个二倍区间上使用同一个分割参数 $`D=d`。若 $`x\ge4,\ N\le x`，总和由 $`O(\sqrt x\,N\sqrt d\,(\log x)^5+x(\log x)^6/d)` 控制。两个指数中的最后一个对数来自区间数。当 $`N\le d` 时，大导子部分是空和。

{docstring AnalyticNumberTheory.PrimeDistribution.primitive_large_conductor_mean_by_contours}

# 小导子与大导子的对数节省
%%%
tag := "log-saving-from-the-two-contours"
file := "log-saving-from-the-two-contours"
%%%

记 $`L=\log x`。对任意实数 $`A\ge0`，取 $`d=\lfloor L^{A+6}\rfloor`。小导子部分由允许截点变化的 Siegel–Walfisz 估计控制。大导子估计中的第二项由 $`d\ge L^{A+6}/2` 控制。第一项中 $`\sqrt d\le L^{A/2+3}`。于是在 $`Q\le\sqrt{x}/L^{3A/2+8}` 时，所有非平凡原始特征的加权最大和至多为 $`O_A(x/L^A)`。

{docstring AnalyticNumberTheory.PrimeDistribution.primitive_contour_maximal_log_saving}

# 实对数指数下的最大误差转移
%%%
tag := "real-exponents-for-maximal-progression-means"
file := "real-exponents-for-maximal-progression-means"
%%%

设每个模数上待估计的量至多为 $`D(E_\psi(x,q)+\sqrt x)`，其中 $`E_\psi` 是对截点与既约类取最大值所得的误差。当模数上界为 $`\sqrt{x}/(\log x)^b` 且 $`k\le b` 时，所有平方根误差之和至多为 $`x/(\log x)^k`。这个转移允许 $`k,b` 取实数，因此保留了轮廓法给出的半整数常数。

{docstring AnalyticNumberTheory.PrimeDistribution.maximal_mean_transfer_at_real_level}

# 复积分法证明最大形式的 Bombieri–Vinogradov 定理
%%%
tag := "bombieri-vinogradov-by-complex-integration"
file := "bombieri-vinogradov-by-complex-integration"
%%%

令 $`E_\psi(x,q)=\sup_{0\le y\le x}\max_{(a,q)=1}|\psi(y;q,a)-y/\varphi(q)|`。对每个实数 $`A\ge0`，双轮廓法给出 $`\sum_{q\le Q}E_\psi(x,q)\ll_A x/(\log x)^A`，其中 $`x\ge4` 且 $`1\le Q\le\sqrt x/(\log x)^{3A/2+19/2}`。由原始特征返回剩余类时，对导子的倍数求和花费一个对数，所以先在原始特征估计中使用 $`A+1`。对 $`\theta` 以及以 $`\operatorname{li}(y)/\varphi(q)` 为主项的 $`\pi`，相同的模数范围与误差阶仍然成立。

{docstring AnalyticNumberTheory.PrimeDistribution.bombieriVinogradov_by_contours}

{docstring AnalyticNumberTheory.PrimeDistribution.bombieriVinogradov_maximal_by_contours}

{docstring AnalyticNumberTheory.PrimeDistribution.bombieriVinogradov_maximal_theta_by_contours}

{docstring AnalyticNumberTheory.PrimeDistribution.bombieriVinogradov_maximal_pi_by_contours}

# 伸缩算术级数与单点权
%%%
tag := "dilated-prime-progressions-and-point-weights"
file := "dilated-prime-progressions-and-point-weights"
%%%

对正整数 $`a`，在 $`an\le y,\ an\equiv l\pmod q` 的项上对 $`\Lambda(n)` 求和。若 $`(a,q)=1` 且 $`ar\equiv l\pmod q`，结果恰为 $`\psi(y/a;q,r)`。将它减去 $`\psi(y/a)/\varphi(q)`，再对伸缩因子加权求和。仅在 $`a=t` 处取值 $`t` 的权函数满足 $`\sum_{a\le u}g(a)\le u`。取 $`y=2t,\ l=2t` 时，唯一有正权的整数是 $`n=2`。只要 $`(t,q)=1,\ q\ge3`，该加权误差便至少是 $`t\log(2)/2`。

{docstring AnalyticNumberTheory.PrimeDistribution.dilatedPsi}

{docstring AnalyticNumberTheory.PrimeDistribution.dilatedPsi_eq_psiAP}

{docstring AnalyticNumberTheory.PrimeDistribution.dilatedPsiError}

{docstring AnalyticNumberTheory.PrimeDistribution.weightedDilatedPsiError}

{docstring AnalyticNumberTheory.PrimeDistribution.singleDilationWeight}

{docstring AnalyticNumberTheory.PrimeDistribution.singleDilationWeight_nonneg}

{docstring AnalyticNumberTheory.PrimeDistribution.singleDilationWeight_prefix}

{docstring AnalyticNumberTheory.PrimeDistribution.singleDilationWeight_prefix_log}

{docstring AnalyticNumberTheory.PrimeDistribution.weightedDilatedPsiError_single_double}

# 同一截点上的奇模数下界
%%%
tag := "lower-bound-from-odd-moduli"
file := "lower-bound-from-odd-moduli"
%%%

令 $`t=2^k`，在每个奇模数上选取 $`l=2t`，在偶模数上选取 $`l=1`。这些类全部既约。对 $`3,5,\ldots,2M+1` 中的每个模数，固定截点 $`y=2t` 已给出 $`t\log(2)/2` 的误差。因此只要 $`D\ge2M+1`，模数至 $`D` 的绝对误差和至少为 $`Mt\log(2)/2`。

{docstring AnalyticNumberTheory.PrimeDistribution.doubleDilationClass}

{docstring AnalyticNumberTheory.PrimeDistribution.doubleDilationClass_coprime}

{docstring AnalyticNumberTheory.PrimeDistribution.concentrated_dilation_mean_lower}

# 前缀和受控的权函数仍可产生大误差
%%%
tag := "prefix-mass-obstruction-for-dilated-progressions"
file := "prefix-mass-obstruction-for-dilated-progressions"
%%%

取 $`x=u^{12},\ u=2^k`，使伸缩截点为 $`t=x^{3/4}=u^9`。在前一估计中令 $`M=u^4=x^{1/3}`。对任意固定实数 $`B`，当 $`k` 足够大时，$`2M+1\le\sqrt x/(\log x)^B`。这给出至少 $`(\log 2)x^{13/12}/2` 的误差和，超过任意固定的 $`Cx`。这里一直使用同一族权函数，$`g_x(a)=a` 当 $`a=\lfloor x^{3/4}\rfloor`，其余处为零。即使在所有 $`x` 上一致要求 $`\sum_{a\le u}g_x(a)\le u`，单靠这一条件也无法推出伸缩算术级数的最大平均定理。

{docstring AnalyticNumberTheory.PrimeDistribution.cube_root_moduli_below_log_level}

{docstring AnalyticNumberTheory.PrimeDistribution.concentrated_dilation_exceeds_linear}

{docstring AnalyticNumberTheory.PrimeDistribution.concentrated_dilation_no_log_saving}

# 既约剩余类上的一次矩
%%%
tag := "first-moment-of-primes-over-reduced-classes"
file := "first-moment-of-primes-over-reduced-classes"
%%%

把所有 $`p\le x` 按 $`p\bmod q` 分组。只取既约类时，遗漏的恰好是整除 $`q` 的素数，它们的对数权之和介于 $`0` 与 $`\log q` 之间。分组恒等式保留了任意素数权和任意剩余类权，所以同一等式也可以展开二次矩。

{docstring AnalyticNumberTheory.PrimeDistribution.primeClassSum_eq_primesLE_filter}

{docstring AnalyticNumberTheory.PrimeDistribution.sum_reduced_primeClassSum_mul}

{docstring AnalyticNumberTheory.PrimeDistribution.sum_reduced_thetaAP}

{docstring AnalyticNumberTheory.PrimeDistribution.primesLE_filter_not_coprime}

{docstring AnalyticNumberTheory.PrimeDistribution.theta_sub_sum_reduced_thetaAP}

# 减去主项怎样改变二次矩
%%%
tag := "centering-the-prime-weighted-variance"
file := "centering-the-prime-weighted-variance"
%%%

固定 $`q`，在既约类上分别对 $`\theta(x;q,a)^2` 与 $`(\theta(x;q,a)-x/\varphi(q))^2` 求和。展开平方，两者相差主项 $`x^2/\varphi(q)` 和一项一次矩误差。后一项的绝对值至多为 $`2x(|\theta(x)-x|+\log q)/\varphi(q)`。

{docstring AnalyticNumberTheory.PrimeDistribution.thetaProgressionVariance}

{docstring AnalyticNumberTheory.PrimeDistribution.thetaProgressionSquareSum}

{docstring AnalyticNumberTheory.PrimeDistribution.thetaProgressionVariance_centering}

{docstring AnalyticNumberTheory.PrimeDistribution.abs_thetaProgressionVariance_centering}

# 二次矩中相同与不同的素数
%%%
tag := "distinct-congruent-primes-in-the-second-moment"
file := "distinct-congruent-primes-in-the-second-moment"
%%%

每个 $`\theta(x;q,a)^2` 都是一组有序素数对的加权和。若 $`p\ne r` 且 $`p\equiv r\bmod q`，则 $`p` 不可能整除 $`q`，否则 $`p` 也要整除 $`r`。所以对既约类求和时，异素数对可全部计入，而相同素数的对角和只取 $`p\nmid q`。

{docstring AnalyticNumberTheory.PrimeDistribution.congruentPrimePairSum}

{docstring AnalyticNumberTheory.PrimeDistribution.coprime_of_distinct_congruent_primes}

{docstring AnalyticNumberTheory.PrimeDistribution.thetaProgressionSquareSum_eq_diagonal_add_pairs}

# 任意一组模数的方差修正
%%%
tag := "centering-error-on-a-set-of-moduli"
file := "centering-error-on-a-set-of-moduli"
%%%

对任意 $`S\subseteq[1,x]` 中的正整数模数，将逐模数的一次矩误差相加。因 $`\sum_{q\le x}1/\varphi(q)\ll\log x`，总误差仍为 $`O_A(x^2/(\log x)^A)`。方差的主修正因而是 $`-x^2\sum_{q\in S}1/\varphi(q)`。

{docstring AnalyticNumberTheory.PrimeDistribution.sum_thetaProgressionVariance_centering}

# 方差中的素数对角项
%%%
tag := "diagonal-of-the-prime-progression-variance"
file := "diagonal-of-the-prime-progression-variance"
%%%

每个模数所遗漏的对角贡献至多为 $`(\log q)^2`。利用{ref "diagonal-sum-of-squared-prime-logarithms"}[素数对数平方和]，在任意模数集 $`S\subseteq[1,x]` 上，对角主项为 $`|S|(x\log x-x)`。余下的主和只计互不相同的同余素数对。

{docstring AnalyticNumberTheory.PrimeDistribution.primeLogSquareSum_sub_coprime}

{docstring AnalyticNumberTheory.PrimeDistribution.sum_thetaProgressionSquareSum_diagonal}

# Hooley 的模数区间方差分解
%%%
tag := "hooley-reduction-of-the-interval-variance"
file := "hooley-reduction-of-the-interval-variance"
%%%

在实数端点 $`0\le U\le V\le x` 之间取模数。记未减主项的二次矩为 $`H`，异素数对贡献为 $`J`。则 $`H=(V-U)(x\log x-x)+J+O_A(x^2/(\log x)^A)`；中心化的方差为 $`H-x^2\sum_{U<q\le V}1/\varphi(q)+O_A(x^2/(\log x)^A)`。从整数模数个数改为区间长度所产生的端点误差也已计入。

{docstring AnalyticNumberTheory.PrimeDistribution.barban_theta_interval_decomposition}

# 以互补因子替换素数对的大模数
%%%
tag := "switching-large-prime-pair-moduli"
file := "switching-large-prime-pair-moduli"
%%%

固定一对素数 $`r<p`。每个 $`q>Q` 且 $`q\mid p-r` 都对应于 $`l=(p-r)/q\le x/Q`。交换求和次序后，条件变为 $`r\equiv p\bmod l` 和 $`p-r>lQ`。两个排列的对数权相同，所以只对 $`r<p` 求和再乘以二即可。

{docstring AnalyticNumberTheory.PrimeDistribution.congruentPrimePairSum_eq_twice_ordered}

{docstring AnalyticNumberTheory.PrimeDistribution.primePairSlice}

{docstring AnalyticNumberTheory.PrimeDistribution.sum_large_modulus_prime_pairs_switch}

# 互补因子固定后的严格素数和
%%%
tag := "strict-prime-sums-after-divisor-switching"
file := "strict-prime-sums-after-divisor-switching"
%%%

固定较大的素数 $`p` 及互补模数 $`l` 后，较小素数的上界为 $`p-h`，并且必须严格小于这个上界。由{ref "strict-prime-cutoffs-in-a-reduced-class"}[严格截点估计]得到主权 $`(p-h)_+/\varphi(l)`。去掉 $`p\mid l` 的线性对数权，损失至多为 $`x\log l`。

{docstring AnalyticNumberTheory.PrimeDistribution.primePairSlice_eq_strictThetaAP}

{docstring AnalyticNumberTheory.PrimeDistribution.primeLinearWeightSum_sub_reduced}

# 具有给定最小间距的素数对
%%%
tag := "triangular-main-term-for-congruent-prime-pairs"
file := "triangular-main-term-for-congruent-prime-pairs"
%%%

对 $`1\le h\le x`，限制素数对满足 $`p-r>h`、$`r\equiv p\bmod l`。当 $`l\le\min(x,(\log x)^B)` 时，其对数权主项为 $`(x-h)^2/(2\varphi(l))`。分子正是区域 $`0<r<p-h,\ p\le x` 面积的两倍。误差对阈值和模数同时一致。

{docstring AnalyticNumberTheory.PrimeDistribution.primePairSlice_asymptotic}

# Hooley 的大模数素数对相关和
%%%
tag := "hooley-large-modulus-prime-pair-correlation"
file := "hooley-large-modulus-prime-pair-correlation"
%%%

取 $`1\le Q\le x` 且 $`Q\ge x/(\log x)^B`。把 $`Q<q\le x` 上的异素数对相关和相加，互补模数范围内的主项合为 $`x^2\sum_{l\le x/Q}(1-lQ/x)^2/\varphi(l)`。当 $`x/Q` 为整数时，末项权重恰为零。对任意固定的 $`A`，总误差为 $`O_{A,B}(x^2/(\log x)^A)`。

{docstring AnalyticNumberTheory.PrimeDistribution.hooley_prime_pair_tail}

# 素数权的 Barban–Davenport–Halberstam 定理
%%%
tag := "barban-davenport-halberstam-for-prime-weights"
file := "barban-davenport-halberstam-for-prime-weights"
%%%

从 $`\psi` 改用 $`\theta` 时，要删去指数至少为二的素数幂。固定模数，对所有剩余类的删去量求和恰为 $`\psi(x)-\theta(x)`。由此得到不超过 $`O(x)` 的额外平方和，并导出素数权的 $`O_b(xQ\log x)` 大模数均方界。

{docstring AnalyticNumberTheory.PrimeDistribution.sum_psiAP_sub_thetaAP_all}

{docstring AnalyticNumberTheory.PrimeDistribution.thetaProgressionVariance_le_psi_mean}

{docstring AnalyticNumberTheory.PrimeDistribution.barban_davenport_halberstam_theta}

# 模数区间上的 Hooley 方差分解
%%%
tag := "hooley-reduction-for-a-variance-interval"
file := "hooley-reduction-for-a-variance-interval"
%%%

记 $`G(x,Q)=\sum_{q\le Q}\sum_{a\bmod q}^{*}(\theta(x;q,a)-x/\varphi(q))^2`，星号表示只取既约剩余类。大模数区间 $`(Q,x]` 的方差由对角项 $`(x-Q)(x\log x-x)`、异素数对给出的二次加权和 $`x^2 S_2(x/Q)`，以及中心化项 $`-x^2\sum_{Q<q\le x}1/\varphi(q)` 确定。

{docstring AnalyticNumberTheory.PrimeDistribution.thetaVarianceSum}

{docstring AnalyticNumberTheory.PrimeDistribution.thetaVarianceSum_nonneg}

{docstring AnalyticNumberTheory.PrimeDistribution.thetaVarianceSum_mono}

{docstring AnalyticNumberTheory.PrimeDistribution.thetaVarianceSum_sub}

{docstring AnalyticNumberTheory.PrimeDistribution.hooley_variance_interval_reduction}

# Hooley 方差的两个次项系数
%%%
tag := "hooley-variance-secondary-constants"
file := "hooley-variance-secondary-constants"
%%%

设 $`\sum_{n\le u}1/\varphi(n)=A\log u+B+o(1)`，二次加权和的倒数次项为 $`(\log u+C_2)/u`。代入区间方差后，$`A\log(x/Q)` 相消，得到全模数系数 $`D_1=B-3A/2-1<0` 和截断系数 $`D_2=-(1+C_2)`。其中 $`D_1` 的最后一项来自素数对角和。

{docstring AnalyticNumberTheory.PrimeDistribution.hooleyTotalVarianceConstant}

{docstring AnalyticNumberTheory.PrimeDistribution.hooleyModulusVarianceConstant}

{docstring AnalyticNumberTheory.PrimeDistribution.hooleyTotalVarianceConstant_neg}

{docstring AnalyticNumberTheory.PrimeDistribution.hooley_variance_interval_asymptotic}

# Hooley 方差中乘在 Qx 前的常数
%%%
tag := "explicit-hooley-modulus-coefficient"
file := "explicit-hooley-modulus-coefficient"
%%%

在含有 $`Qx\log Q` 的区间公式中，次项系数为 $`D_2=-1-C_S-\log(2\pi)`。因为 $`C_S+\log(2\pi)>0`，所以 $`D_2<-1`。

{docstring AnalyticNumberTheory.PrimeDistribution.hooleyModulusVarianceConstant_eq}

{docstring AnalyticNumberTheory.PrimeDistribution.hooleyModulusVarianceConstant_lt_neg_one}

# 方差估计中的辅助模数截点
%%%
tag := "logarithmic-cutoff-for-hooley-variance"
file := "logarithmic-cutoff-for-hooley-variance"
%%%

给定目标节省 $`(\log x)^{-a}`，可选择一个 $`V=\max(1,x/(\log x)^b)`，使 $`xV\log x\ll_a x^2/(\log x)^a`。对 $`1\le Q\le V`，方差的候选主项以及 $`Q^{5/4}x^{3/4}` 都能用同一误差尺度控制。

{docstring AnalyticNumberTheory.PrimeDistribution.exists_logarithmic_variance_cutoff}

{docstring AnalyticNumberTheory.PrimeDistribution.hooley_power_error_le}

{docstring AnalyticNumberTheory.PrimeDistribution.abs_modulus_variance_main_le}

# Hooley 的素数剩余类方差渐近式
%%%
tag := "hooley-asymptotic-for-primes-in-residue-classes"
file := "hooley-asymptotic-for-primes-in-residue-classes"
%%%

固定实数 $`a`。对每个 $`x\ge3`，全模数方差满足 $`G(x,x)=x^2\log x+D_1x^2+O_a(x^2/(\log x)^a)`，其中 $`D_1<0`。对整个实数范围 $`1\le Q\le x`，还有 $`G(x,Q)=Qx\log Q+D_2Qx+O_a(Q^{5/4}x^{3/4}+x^2/(\log x)^a)`。证明在大模数端使用互补因子换序，在小模数端使用素数权的均方上界。

{docstring AnalyticNumberTheory.PrimeDistribution.exists_hooley_initial_range}

{docstring AnalyticNumberTheory.PrimeDistribution.hooley_total_variance}

{docstring AnalyticNumberTheory.PrimeDistribution.hooley_variance}

# 模数超过算术截点时的方差
%%%
tag := "variance-for-moduli-beyond-the-endpoint"
file := "variance-for-moduli-beyond-the-endpoint"
%%%

当 $`q\ge x\ge3` 时，每个剩余类中很少有不超过 $`x` 的素数。结合 $`q/\varphi(q)\ll\log q` 及 $`(\log t)/t` 的单调性，可无条件地把这个模数的中心化方差控制在 $`O(x\log x)` 内。

{docstring AnalyticNumberTheory.PrimeDistribution.thetaProgressionVariance_sparse}

# 广义黎曼猜想下单个模数的素数方差
%%%
tag := "single-modulus-prime-variance-under-grh"
file := "single-modulus-prime-variance-under-grh"
%%%

假设广义黎曼猜想。对每个正模数 $`q` 和每个实数 $`x\ge4`，有 $`\sum_{a\bmod q}^{*}(\theta(x;q,a)-x/\varphi(q))^2\ll x\log^4x`。对 $`q\le x`，Parseval 恒等式中的 $`1/\varphi(q)` 恰好抵消特征数。更大模数已有无条件的稀疏估计。

{docstring AnalyticNumberTheory.PrimeDistribution.progressionVariance_le_of_character_bound}

{docstring AnalyticNumberTheory.PrimeDistribution.thetaProgressionVariance_of_grh}

# 广义黎曼猜想下所有截点的剩余类误差
%%%
tag := "maximal-progression-error-under-grh"
file := "maximal-progression-error-under-grh"
%%%

单个既约类的 $`\theta` 误差平方是单模数方差中的一项。在狄利克雷 $`L` 函数的广义黎曼猜想下，开平方得到 $`|\theta(y;q,a)-y/\varphi(q)|\ll\sqrt y(\log y)^2`，对 $`y\ge4` 及每个正模数一致。素数幂的贡献至多为 $`O(\sqrt y)`。单独处理 $`0\le y<4` 后，$`\psi` 在全部 $`0\le y\le x` 及全部既约类上的最大误差为 $`O(\sqrt x(\log x)^2)`。

{docstring AnalyticNumberTheory.PrimeDistribution.thetaAP_class_sq_le_variance}

{docstring AnalyticNumberTheory.PrimeDistribution.abs_thetaAP_sub_main_of_grh}

{docstring AnalyticNumberTheory.PrimeDistribution.maximalPsiAPError_of_grh}

# 广义黎曼猜想下的模数上界
%%%
tag := "bombieri-vinogradov-level-under-grh"
file := "bombieri-vinogradov-level-under-grh"
%%%

对每个正模数，广义黎曼猜想给出同一绝对常数下的 $`O(\sqrt x(\log x)^2)` 最大误差。把它在 $`q\le Q` 上相加，若 $`Q\le\sqrt x/(\log x)^{A+2}`，总和便至多为 $`O(x/(\log x)^A)`。同一上界对 $`\theta` 和以 $`\int_2^y dt/\log t` 为主项分子的 $`\pi` 成立。这里的假设覆盖所有原始狄利克雷特征，导子一的情形包含黎曼 $`\zeta` 函数。

{docstring AnalyticNumberTheory.PrimeDistribution.bombieriVinogradov_maximal_psi_of_grh}

{docstring AnalyticNumberTheory.PrimeDistribution.bombieriVinogradov_maximal_theta_of_grh}

{docstring AnalyticNumberTheory.PrimeDistribution.bombieriVinogradov_maximal_pi_of_grh}

# 素数在剩余类中的平方均值
%%%
tag := "barban-davenport-halberstam"
file := "barban-davenport-halberstam"
%%%

{index}[Barban–Davenport–Halberstam 定理]设 $`A>0` 为常数，$`x`、$`Q` 为实数，且 $`x\ge2`、$`x/(\log x)^A\le Q\le x`。在每个模数的全部简化剩余类上，把 $`\psi(x;q,a)` 与 $`x/\varphi(q)` 之差平方再求和，则

$$`\sum_{q\le Q}\ \sum_{\substack{0\le a<q\\ (a,q)=1}}
 \left(\psi(x;q,a)-\frac{x}{\varphi(q)}\right)^2 \ll_A xQ\log x.`

{docstring barban_davenport_halberstam}

这里的 $`\psi` 用 von Mangoldt 函数加权，每个素数幂均按其权重计入。以 $`Q=x` 为例，平方误差总和是 $`O_A(x^2\log x)`。证明的第一步是对每个模数应用特征正交性。任取实数 $`m` 作为中心项的分子，Parseval 恒等式给出

$$`\sum_{(a,q)=1}\left(\psi(x;q,a)-\frac{m}{\varphi(q)}\right)^2
=\frac{1}{\varphi(q)}\sum_{\chi\bmod q}
 \left|\psi(x,\chi)-\mathbf{1}_{\chi=\chi_0}m\right|^2.`

{docstring progressionVariance_eq_character_mean}

取 $`m=x`。素数定理控制主特征产生的误差。其余特征由原始特征诱导，替换时只须扣除整除模数的素数幂。最后按导子重排：小导子用 Siegel–Walfisz 定理，大导子用大筛。写 $`q=kd` 后保留 $`d\le Q/k`，使大筛估计中关于上限的线性项可对 $`k` 求和。

{docstring progressionVariance_le_conductor_energy}

{docstring barban_conductor_mean}
