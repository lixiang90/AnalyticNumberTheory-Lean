import AnalyticNumberTheory.SieveMethods.CharacterGaussLargeSieve
import AnalyticNumberTheory.SieveMethods.PrimePairEight
import AnalyticNumberTheory.SieveMethods.BrunTitchmarshRealZeros
import AnalyticNumberTheory.SieveMethods.BrunTitchmarshStrict
import AnalyticNumberTheory.SieveMethods.LinearSieveQuantitative
import AnalyticNumberTheory.SieveMethods.WeightedFareySieve
import AnalyticNumberTheory.SieveMethods.ShiftedAlmostPrimes
import AnalyticNumberTheory.AnalyticTools.HilbertKernelEstimates
import AnalyticNumberTheory.SieveMethods.LinearSieve
import AnalyticNumberTheory.SieveMethods.BrunTitchmarshConstant
import AnalyticNumberTheory.SieveMethods.LinearSieveEulerProducts
import AnalyticNumberTheory.SieveMethods.LinearSievePrimeContraction
import AnalyticNumberTheory.SieveMethods.LinearSieveMonotonicity
import AnalyticNumberTheory.SieveMethods.DickmanFunction
import AnalyticNumberTheory.SieveMethods.CombinatorialSieve
import AnalyticNumberTheory.SieveMethods.LargeSieve
import AnalyticNumberTheory.SieveMethods.LegendrePrimeCounting
import AnalyticNumberTheory.SieveMethods.SelbergSieve
import AnalyticNumberTheory.SieveMethods.ConductorDivisorLargeSieve
import AnalyticNumberTheory.SieveMethods.InducingIntervalSieve
import AnalyticNumberTheory.SieveMethods.ReciprocalConductorLargeSieve
import AnalyticNumberTheory.SieveMethods.SiftedCharacterLargeSieve
import AnalyticNumberTheory.SieveMethods.PrimeHybridSieve
import AnalyticNumberTheory.SieveMethods.LinearSieveFunctions
import AnalyticNumberTheory.SieveMethods.RosserSiftedCount
import AnalyticNumberTheory.SieveMethods.SelbergDenominatorRemainder
import AnalyticNumberTheory.SieveMethods.BrunLayerWeights
import AnalyticNumberTheory.SieveMethods.BrunGeometricSupport
import AnalyticNumberTheory.SieveMethods.BrunLayerRemainder
import AnalyticNumberTheory.SieveMethods.SieveDimensionWindows
import AnalyticNumberTheory.SieveMethods.BrunSiftedCounts
import AnalyticNumberTheory.AnalyticTools.ElementarySymmetricBounds
import AnalyticNumberTheory.AnalyticTools.FactorialExponentialBound
import AnalyticNumberTheory.SieveMethods.BrunFactorialRemainder
import AnalyticNumberTheory.SieveMethods.BrunEvenLayers
import AnalyticNumberTheory.SieveMethods.BinarySieveProduct
import AnalyticNumberTheory.AnalyticTools.GeometricRescaling
import AnalyticNumberTheory.SieveMethods.BinarySieveWindows
import AnalyticNumberTheory.SieveMethods.TwoResidueWindowBounds
import AnalyticNumberTheory.SieveMethods.TwoResidueLowerSieve
import AnalyticNumberTheory.SieveMethods.GoldbachBrunData
import AnalyticNumberTheory.SieveMethods.TwoResidueErrors
import AnalyticNumberTheory.SieveMethods.BrunEighthRoot
import AnalyticNumberTheory.SieveMethods.RoughFactorPairs
import AnalyticNumberTheory.SieveMethods.BrunAlmostPrimePairs
import AnalyticNumberTheory.SieveMethods.PureBrunErrors
import AnalyticNumberTheory.SieveMethods.PureBrunTruncation
import AnalyticNumberTheory.SieveMethods.PureBrunPrimeBounds
import AnalyticNumberTheory.SieveMethods.PureBrunEstimate
import AnalyticNumberTheory.SieveMethods.PureBrunRange
import AnalyticNumberTheory.SieveMethods.PureBrunAsymptotic
import AnalyticNumberTheory.SieveMethods.EratosthenesError
import AnalyticNumberTheory.SieveMethods.BuchstabRemainders
import AnalyticNumberTheory.SieveMethods.IntervalSieve
import AnalyticNumberTheory.SieveMethods.RoughHarmonic
import AnalyticNumberTheory.SieveMethods.EratosthenesPrimeCounting
import AnalyticNumberTheory.SieveMethods.EratosthenesLogCutoff
import AnalyticNumberTheory.SieveMethods.RoughIntervalAsymptotic
import VersoManual

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open AnalyticNumberTheory.SieveMethods

#doc (Manual) "筛法的容斥与大筛不等式" =>
%%%
tag := "sieve-methods"
file := "sieve-methods"
%%%

{index}[Legendre 筛]从有限整数集合 $`A` 中筛去与 $`P` 有共同素因子的元素。对每个正因子 $`d\mid P`，记 $`A_d` 为 $`A` 中 $`d` 的倍数。用 Möbius 函数作容斥，得到精确公式

$$`\#\{a\in A:\gcd(a,P)=1\}=\sum_{d\mid P}\mu(d)\,\#A_d.`

例如 $`A=\{1,\ldots,10\}`、$`P=6` 时，依次扣掉二与三的倍数，再补回六的倍数，得到 $`10-5-3+1=3`。留下的是 $`1,5,7`。

{docstring legendre_inclusion_exclusion_int}

取 $`A=\{1,\ldots,N\}`，让 $`P` 等于所有不超过 $`\sqrt N` 的素数之积。每个合数都有一个不超过其平方根的素因子，故筛余的恰是 $`1` 和大于 $`\sqrt N` 的素数。于是用 $`\lfloor N/d\rfloor` 代替各个倍数的个数，便得到素数计数的精确公式。

{docstring legendre_primeCounting}

{index}[大筛不等式]大筛的分析形式控制一组三角多项式采样值的平方和。若采样点模一的两两距离至少为 $`\delta`，则长度为 $`N\ge1` 的多项式的平方和至多是其系数平方和的 $`N-1+\delta^{-1}` 倍。采样点越接近，系数中的 $`\delta^{-1}` 越大。

{docstring analytic_large_sieve}

{index}[Selberg 上界筛]同时筛去使 $`n` 或 $`n+2` 有小素因子的剩余类，便可控制孪生素数对的个数。对于 $`x\ge3`，Selberg 筛给出 $`O(x/(\log x)^2)` 的上界。

{docstring selberg_twin_primes_bound}

# 筛余数目、局部密度与算术余项
%%%
tag := "sifted-sets-local-densities-and-remainders"
file := "sifted-sets-local-densities-and-remainders"
%%%

令 $`P` 为选定素数的乘积，$`S` 为有限集 $`A` 中与 $`P` 互素的元素个数。对于 $`d\mid P`，把 $`A` 中 $`d` 的倍数个数写成 $`X\rho(d)/d+r_d`。其中 $`X` 是总体大小的近似值，$`\rho` 是乘法函数。若模 $`p` 要删去 $`\rho(p)` 个类，则一个整数在这一处留下的比例为 $`1-\rho(p)/p`。各处相乘得到 $`V=\prod_{p\mid P}(1-\rho(p)/p)`，筛法要比较的就是 $`S` 与 $`XV`。

{docstring AnalyticNumberTheory.SieveMethods.siftedCount}

{docstring AnalyticNumberTheory.SieveMethods.SieveData.density}

{docstring AnalyticNumberTheory.SieveMethods.SieveData.rem}

{docstring AnalyticNumberTheory.SieveMethods.SieveData.card_sieveMultiple_eq}

{docstring AnalyticNumberTheory.SieveMethods.SieveData.eulerProd}

{docstring AnalyticNumberTheory.SieveMethods.SieveData.eulerProd_eq_sum_divisors}

# 埃拉托色尼筛的主项和带符号余项
%%%
tag := "eratosthenes-main-term-and-signed-error"
file := "eratosthenes-main-term-and-signed-error"
%%%

在完整容斥式中，将每个模数的计数分成主项和余项，可得 $`S=XV+R`，其中 $`R=\sum_{d\mid P}\mu(d)r_d`。先保留符号，便能追踪不同模数之间的抵消。若只知道 $`|r_d|\le\rho(d)`，逐项取绝对值给出 $`|R|\le\prod_{p\mid P}(1+\rho(p))`。当 $`P` 含有 $`k` 个不同的素因子且每个 $`\rho(p)\le A` 时，最后这个乘积至多为 $`(1+A)^k`。

{docstring AnalyticNumberTheory.SieveMethods.SieveData.legendreError}

{docstring AnalyticNumberTheory.SieveMethods.SieveData.siftedCount_eq_main_add_error}

{docstring AnalyticNumberTheory.SieveMethods.SieveData.abs_legendreError_le_prod}

{docstring AnalyticNumberTheory.SieveMethods.eratosthenes_sieve_bound}

# Buchstab 恒等式中的主项与余项
%%%
tag := "buchstab-identity-for-signed-sieve-remainders"
file := "buchstab-identity-for-signed-sieve-remainders"
%%%

这里采用严格截点，$`P(z)` 只含选定的 $`p<z`。把筛限从 $`w` 增至 $`z`，新删去的元素按首次使它出局的素数 $`w\le p<z` 分类。对筛余数目和局部乘积各做一次分解，可以看出两者怎样同步变化。

在 $`q` 的倍数中筛去与 $`q` 互素的素数时，主项的总量改为 $`X\rho(q)/q`，余项改为 $`R(q,z)=\sum_{d\mid P(z)}\mu(d)r_{qd}`。按除数的最大素因子分组，利用 $`\mu(pd)=-\mu(d)`，得到 $`R(q,w)-R(q,z)=\sum_{w\le p<z}R(qp,p)`。这个余项恒等式对任意实值函数 $`r` 都成立。

{docstring AnalyticNumberTheory.SieveMethods.sieve_buchstab_window}

{docstring AnalyticNumberTheory.SieveMethods.sieveEulerBelow_sub}

{docstring AnalyticNumberTheory.SieveMethods.signedSieveErrorBelow}

{docstring AnalyticNumberTheory.SieveMethods.siftedCountOf_multiples_eq_main_add_error}

{docstring AnalyticNumberTheory.SieveMethods.signedSieveErrorBelow_sub}

{docstring AnalyticNumberTheory.SieveMethods.signedSieveErrorBelow_eq_sub_sum}

# 在实区间内筛去小素因子
%%%
tag := "sieving-translated-real-intervals"
file := "sieving-translated-real-intervals"
%%%

设 $`x,u\ge0`。区间 $`(x,x+u]` 内 $`d` 的倍数共有 $`\lfloor(x+u)/d\rfloor-\lfloor x/d\rfloor` 个。两个取整误差相减，绝对值至多为一，与起点 $`x` 无关。每个素数只筛掉零剩余类，故 $`\rho(p)=1`。筛去所有 $`p\le z` 后，筛余数目与 $`u\prod_{p\le z}(1-1/p)` 之差的绝对值至多为 $`2^{\pi(z)}`。

{docstring AnalyticNumberTheory.SieveMethods.card_sieveMultiple_Ioc}

{docstring AnalyticNumberTheory.SieveMethods.abs_card_sieveMultiple_Ioc_sub_le_one}

{docstring AnalyticNumberTheory.SieveMethods.intervalSieveData}

{docstring AnalyticNumberTheory.SieveMethods.intervalSieveData_eulerProd}

{docstring AnalyticNumberTheory.SieveMethods.intervalSieveData_pureBrunBounds}

{docstring AnalyticNumberTheory.SieveMethods.interval_eratosthenes_discrepancy}

# 用调和和估计筛乘积
%%%
tag := "harmonic-sums-and-sieve-products"
file := "harmonic-sums-and-sieve-products"
%%%

给每个正整数 $`n\le N` 赋权 $`1/n`。在与 $`D` 互素的数中，若 $`n=pm`，则 $`m` 也与 $`D` 互素，而 $`1/n=(1/p)(1/m)`。因此再筛掉 $`p` 的倍数，至多损失原权重的 $`1/p`。

逐个筛去 $`p\le z`，取 $`N=\lfloor z\rfloor`。当 $`z>1` 时只剩下 $`1`，故 $`H_N\prod_{p\le z}(1-1/p)\le1`。再用 $`H_N\ge\log(N+1)` 得到乘积上界 $`1/\log z`。

{docstring AnalyticNumberTheory.SieveMethods.siftedHarmonic}

{docstring AnalyticNumberTheory.SieveMethods.siftedHarmonic_mul_prime_le}

{docstring AnalyticNumberTheory.SieveMethods.harmonic_mul_prod_le_siftedHarmonic}

{docstring AnalyticNumberTheory.SieveMethods.prime_survival_prod_le_inv_log}

# 用完整容斥估计区间中的素数
%%%
tag := "prime-counts-from-the-eratosthenes-sieve"
file := "prime-counts-from-the-eratosthenes-sieve"
%%%

对 $`(x,x+u]` 作筛，区间中大于 $`z` 的素数都会留下。小于或等于 $`z` 的素数可能已被筛掉，另计至多 $`\pi(z)` 个。对任意 $`z>1`，由此得到 $`\pi(x+u)-\pi(x)\le u/\log z+2^{\pi(z)}+\pi(z)`。取 $`x=0` 即为素数计数函数的上界。

{docstring AnalyticNumberTheory.SieveMethods.primePi_sub_le_interval_siftedCount_add}

{docstring AnalyticNumberTheory.SieveMethods.eratosthenes_primePi_interval}

{docstring AnalyticNumberTheory.SieveMethods.eratosthenes_primePi_le}

# 如何为完整容斥选择筛限
%%%
tag := "logarithmic-cutoff-in-the-eratosthenes-sieve"
file := "logarithmic-cutoff-in-the-eratosthenes-sieve"
%%%

增大 $`z` 可以减小 $`u/\log z`，却会增加容斥中的除数项数。试取 $`z=\log u`。由 $`\pi(z)\le z`，除数误差至多为 $`2^{\log u}=u^{\log 2}`。因为 $`\log 2<1`，它与另计的 $`\log u` 都是 $`o(u/\log\log u)`。给定 $`\varepsilon>0`，只要长度充分大，所有非负起点都满足同一上界 $`(1+\varepsilon)u/\log\log u`。

{docstring AnalyticNumberTheory.SieveMethods.eratosthenes_primePi_log_cutoff}

{docstring AnalyticNumberTheory.SieveMethods.eventually_eratosthenes_primePi_interval}

# 纯 Brun 筛的奇偶截断
%%%
tag := "odd-and-even-truncations-of-bruns-pure-sieve"
file := "odd-and-even-truncations-of-bruns-pure-sieve"
%%%

在容斥公式中，保留至多含 $`r` 个不同素因子的除数，给它们赋权 $`\mu(d)`。若某个元素恰好被 $`h>0` 个筛素数整除，它得到的总权重为 $`\sum_{j=0}^r(-1)^j\binom hj=(-1)^r\binom{h-1}r`。与筛积互素的元素总权重为一。因此偶数阶截断给出上界，奇数阶截断给出下界。

{docstring AnalyticNumberTheory.SieveMethods.brunPureWeights}

{docstring AnalyticNumberTheory.SieveMethods.brunPureWeights_even_isUpperSieveWeights}

{docstring AnalyticNumberTheory.SieveMethods.brunPureWeights_odd_isLowerSieveWeights}

{docstring AnalyticNumberTheory.SieveMethods.brun_pure_upper}

{docstring AnalyticNumberTheory.SieveMethods.brun_pure_lower}

# 限制素因子个数后的算术误差
%%%
tag := "arithmetic-error-at-a-prime-factor-cutoff"
file := "arithmetic-error-at-a-prime-factor-cutoff"
%%%

若每个 $`|r_d|\le\rho(d)`，阶数至多为 $`k` 的算术误差之和不超过 $`(1+\sum_{p\mid P}\rho(p))^k`。证明把平方自由除数换成素数子集。插入一个新素数时，含它的子集只剩 $`k-1` 个位置，不含它的子集仍可选 $`k` 个。这个估计对任意有限集合上的非负权都成立。

{docstring AnalyticNumberTheory.SieveMethods.sum_powerset_prod_card_le}

{docstring AnalyticNumberTheory.SieveMethods.sum_abs_pure_brun_rem_le}

# 相邻阶数与纯筛主项的相对误差
%%%
tag := "adjacent-orders-in-the-pure-sieve"
file := "adjacent-orders-in-the-pure-sieve"
%%%

设 $`L=\log(1/V)`。同时使用 $`k-1` 阶和 $`k` 阶截断，便可从两侧控制 $`S-XV`。当 $`L\le k+1` 时，指数级数的第 $`k+1` 项至多等于第 $`k` 项，因此两侧主项的绝对误差都至多是 $`|X|L^k/k!`。若再有 $`L\le uk` 且 $`0<u\le1`，相对于 $`|X|V` 的误差因子可以取 $`(ue^{1+u})^k`。

{docstring AnalyticNumberTheory.SieveMethods.brun_pure_abs_sub_le_of_order}

{docstring AnalyticNumberTheory.SieveMethods.brun_pure_relative_error_le}

{docstring AnalyticNumberTheory.SieveMethods.brun_pure_order_bound}

# 从素数估计到筛乘积的对数界
%%%
tag := "prime-sums-in-the-pure-brun-sieve"
file := "prime-sums-in-the-pure-brun-sieve"
%%%

假设每个筛素数都不超过 $`z`，且 $`\rho(p)\le A`、$`1-\rho(p)/p\ge1/B`。由 Mertens 乘积定理和 $`\gamma<1`，充分大的 $`z` 满足 $`\sum_{p\le z}1/p\le1+\log\log z`。再用 $`-\log(1-t)\le t/(1-t)`，便有 $`\log(1/V)\le AB(1+\log\log z)`。Chebyshev 上界还给出 $`1+\sum_{p\mid P}\rho(p)\le z`，用于控制算术余项。

{docstring AnalyticNumberTheory.SieveMethods.eventually_sum_inv_primeFinset_le}

{docstring AnalyticNumberTheory.SieveMethods.eventually_one_add_sum_omega_le}

{docstring AnalyticNumberTheory.SieveMethods.eventually_log_inv_eulerProd_le}

# 随筛限增长的纯 Brun 筛阶数
%%%
tag := "a-growing-order-for-bruns-pure-sieve"
file := "a-growing-order-for-bruns-pure-sieve"
%%%

取 $`u>0` 使 $`Q=ue^{1+u}<1`，置 $`T=AB(1+\log\log z)/u`。用整数阶数 $`k=\lfloor T\rfloor+1` 截断，得到

$$`|S-XV|\le |X|VQ^T+z^{1+T}.`

第一项随着截断阶数增加而相对缩小，第二项随之增长。两者的平衡决定了能取多大的筛限。这个不等式对所有满足上述局部界和 $`|r_d|\le\rho(d)` 的筛序列一致成立。

{docstring AnalyticNumberTheory.SieveMethods.pureBrunOrder}

{docstring AnalyticNumberTheory.SieveMethods.SieveData.pureBrunBounds}

{docstring AnalyticNumberTheory.SieveMethods.eventually_pure_brun_estimate}

# 纯筛中截断阶数的取整损失
%%%
tag := "rounding-the-order-in-the-logarithmic-sieve-range"
file := "rounding-the-order-in-the-logarithmic-sieve-range"
%%%

当 $`\log z\le a\log X/\log\log X` 时，充分大的 $`X` 满足 $`z^{1+T}\le X^{aAB/u}`。取整增加的一阶可由 $`\log\log X-\log\log z` 的增长抵消。另有 $`V^{-1}\le e^{AB}(\log z)^{AB}`，所以只要 $`aAB/u<1`，算术余项除以 $`XV` 就趋于零。

{docstring AnalyticNumberTheory.SieveMethods.eventually_pure_brun_level_le}

{docstring AnalyticNumberTheory.SieveMethods.eventually_pure_brun_inv_product_le}

# 纯 Brun 筛的渐近公式
%%%
tag := "the-asymptotic-formula-for-bruns-pure-sieve"
file := "the-asymptotic-formula-for-bruns-pure-sieve"
%%%

令 $`X,z` 都趋于无穷，筛素数集合和被筛序列都可以变化。固定满足 $`ue^{1+u}<1` 的正数 $`u` 和 $`0<a<u/(AB)`。在 $`\log z\le a\log X/\log\log X` 的范围内，若局部界与算术余项界成立，就有 $`S/(XV)\to1`。例如筛限可以取 $`\exp(a\log X/\log\log X)`。要把筛限推进到 $`X` 的固定正次幂，可以对不同大小的素因子分别限制个数，见{ref "brun-weights-with-nested-prime-cutoffs"}[分层 Brun 筛权]。

{docstring AnalyticNumberTheory.SieveMethods.tendsto_pure_brun_ratio}

# 移动区间中无小素因子整数的渐近公式
%%%
tag := "rough-numbers-in-translating-intervals"
file := "rough-numbers-in-translating-intervals"
%%%

记 $`\Phi(x,u,z)` 为 $`(x,x+u]` 中没有素因子 $`p\le z` 的整数个数。设 $`u,z` 同时趋于无穷，且 $`\log z\le a\log u/\log\log u`，其中 $`a>0` 满足 $`2a e^{1+2a}<1`。例如可取 $`a=1/8`。起点 $`x` 可以随区间变化，只需最终非负。

区间筛的局部参数可取 $`A=1,B=2`。纯 Brun 筛说明 $`\Phi` 与 $`u\prod_{p\le z}(1-1/p)` 之比趋于一。再用 Mertens 第三定理，得到 $`\Phi(x,u,z)\log z/u\to e^{-\gamma}`。

{docstring AnalyticNumberTheory.SieveMethods.tendsto_rough_interval}

{docstring AnalyticNumberTheory.SieveMethods.tendsto_rough_interval_eighth}

# 按大素因子个数分层的 Brun 筛权
%%%
tag := "brun-weights-with-nested-prime-cutoffs"
file := "brun-weights-with-nested-prime-cutoffs"
%%%

把无平方因子整数 $`d` 的素因子从大到小排列。对每个截点 $`w_i`，限制不小于 $`w_i` 的素因子个数至多为 $`k_i`。全部限制成立时取权 $`\mu(d)`，否则取零。若所有 $`k_i` 为偶数，就得到上界筛权，若全为奇数，就得到下界筛权。原因是某层第一次越界时，已选取的素因子恰有 $`k_i+1` 个，并且全部落在该层的上方。这也给出了按奇偶前缀检验筛权的等价写法。

{docstring AnalyticNumberTheory.SieveMethods.brunLayerCount}

{docstring AnalyticNumberTheory.SieveMethods.brunLayerAdmissible}

{docstring AnalyticNumberTheory.SieveMethods.brunLayer_upper_prefix_iff}

{docstring AnalyticNumberTheory.SieveMethods.brunLayer_lower_prefix_iff}

{docstring AnalyticNumberTheory.SieveMethods.brunLayerWeight}

{docstring AnalyticNumberTheory.SieveMethods.brunLayerWeight_eq_rosserPlus}

{docstring AnalyticNumberTheory.SieveMethods.brunLayerWeight_eq_rosserMinus}

{docstring AnalyticNumberTheory.SieveMethods.brunLayerWeight_isUpper}

{docstring AnalyticNumberTheory.SieveMethods.brunLayerWeight_isLower}

{docstring AnalyticNumberTheory.SieveMethods.brunLayer_first_failure}

# 几何截点下筛因子的大小
%%%
tag := "support-of-brun-weights-at-geometric-cutoffs"
file := "support-of-brun-weights-at-geometric-cutoffs"
%%%

取 $`0\le q<1`，第 $`i` 个截点为 $`w_i=z^{q^{i+1}}`，容量为 $`r+2i`，从 $`i=0` 开始。若 $`d` 的素因子均不超过 $`z` 且满足各层限制，则 $`d\le z^{r+2q/(1-q)}`。最大的 $`r` 个素因子每个贡献至多 $`\log z`，余下素因子每两个分成一组，每组对 $`\log d` 的贡献依次至多为 $`2q\log z,2q^2\log z,\ldots`。因此筛余项只涉及一个固定幂次以下的除数。

{docstring AnalyticNumberTheory.SieveMethods.brunGeometricCutoff}

{docstring AnalyticNumberTheory.SieveMethods.brunGeometric_divisor_le}

# 筛维数与素数区间的欧拉乘积
%%%
tag := "sieve-dimension-and-prime-window-products"
file := "sieve-dimension-and-prime-window-products"
%%%

在筛维数 $`\kappa` 的假设下，从 $`z` 向下移到 $`w` 时，区间内的倒欧拉乘积至多为 $`A(\log z/\log w)^\kappa`。若以纵坐标 $`v` 表示对数尺度的变化，即 $`\log w=e^{-v}\log z`，这个上界变为 $`Ae^{\kappa v}`，即使截点低于最小的素数仍然有效。转移定理把有限素数列上的相对余项界用于算术筛资料，只需要筛素数处的局部密度。

{docstring AnalyticNumberTheory.SieveMethods.SieveDimensionBound}

{docstring AnalyticNumberTheory.SieveMethods.sieveWindowFactor_le_exp_of_dimension}

{docstring AnalyticNumberTheory.SieveMethods.SieveData.hasDimensionAt}

{docstring AnalyticNumberTheory.SieveMethods.SieveData.rosserRemainder_le_eulerProd_mul_of_dimension}

# 分层 Brun 筛对有限集合的上下界
%%%
tag := "upper-and-lower-brun-bounds-for-sifted-integers"
file := "upper-and-lower-brun-bounds-for-sifted-integers"
%%%

设筛集合的近似大小为 $`X`，局部乘积为 $`V(z)`，首层容量为 $`r`，截点对数的公比为 $`0<q<1`。偶容量给出 $`S\le XV(z)(1+E)+R`，奇容量给出 $`S\ge XV(z)(1-E)-R`。这里 $`H=q^{-\kappa}`，只要 $`H^{1+a}<a^2`，便可取 $`E=A^{1+a}H^{1+a}/(a^{r+1}(1-H^{1+a}/a^2))`。算术余项 $`R` 只对 $`d\mid P(z)` 且 $`d\le z^{r+2q/(1-q)}` 的 $`|r_d|` 求和。这样，选取筛参数时可以同时看到主项损失和需要控制的除数范围。

{docstring AnalyticNumberTheory.SieveMethods.brunLayerLoss}

{docstring AnalyticNumberTheory.SieveMethods.brunLayer_model_remainder}

{docstring AnalyticNumberTheory.SieveMethods.siftedCount_brun_geometric_bounds}

# 分层 Brun 筛的主项损失
%%%
tag := "euler-product-error-in-bruns-layered-sieve"
file := "euler-product-error-in-bruns-layered-sieve"
%%%

令 $`V=\prod_p(1-g(p))`，其中 $`0\le g(p)<1`。把首次越界的前缀按长度分类。若第 $`i` 层的倒欧拉乘积至多为 $`D_i`，则任选 $`a_i>0`，该层给主项带来的损失至多为 $`V D_i^{1+a_i}/a_i^{k_i+1}`。对互异的容量将这些量求和即可。在 $`k_i=r+2i`、$`D_i\le D H^{i+1}` 且统一取 $`a_i=a` 时，各层上界构成公比 $`H^{1+a}/a^2` 的几何级数。公比小于一即给出与层数无关的显式误差。

{docstring AnalyticNumberTheory.SieveMethods.brunLayer_remainder_le}

{docstring AnalyticNumberTheory.SieveMethods.brunLayer_geometric_remainder_le}

# 定长素因子选择与初等对称和
%%%
tag := "fixed-length-selections-and-elementary-symmetric-sums"
file := "fixed-length-selections-and-elementary-symmetric-sums"
%%%

给一列元素赋非负权 $`g_j`，记总质量为 $`S=\sum_j g_j`。从不同位置选出 $`k` 项，权重乘积之和至多为 $`S^k/k!`。展开乘方时，每一组选出的不同位置有 $`k!` 种排列，其余项也非负。Lean 中按列表的位置选取子列，因此原列表允许重复元素，空子列的权重是 $`1`。在筛法中，列表按素数降序排列，每个子列给出一个平方自由除数。

{docstring AnalyticNumberTheory.AnalyticTools.sublistProductSum}

{docstring AnalyticNumberTheory.AnalyticTools.sublistProductSum_eq_sum_if_length}

{docstring AnalyticNumberTheory.AnalyticTools.sublistProductSum_le_pow_div_factorial}

# 筛余项所需的阶乘指数界
%%%
tag := "an-exponential-bound-for-factorial-ratios"
file := "an-exponential-bound-for-factorial-ratios"
%%%

令 $`a_n=n^n/n!`。相邻两项之比为 $`(1+1/n)^n\le e`，从 $`a_2=2` 起迭代得到 $`a_n\le 2e^{n-2}`。保留起点的常数，可以把 Brun 下筛的偶数阶损失控制在主项以内。

{docstring AnalyticNumberTheory.AnalyticTools.pow_self_div_factorial_succ_le}

{docstring AnalyticNumberTheory.AnalyticTools.pow_self_div_factorial_le_two_exp}

# 按首次越界长度估计 Brun 筛余项
%%%
tag := "factorial-bounds-for-first-failure-in-bruns-sieve"
file := "factorial-bounds-for-first-failure-in-bruns-sieve"
%%%

若某层的容量为 $`k-1`，首次越界时必须在该层选出 $`k` 个素数。记该层的素数密度和为 $`M`，倒欧拉乘积为 $`D`，全体素数的筛乘积为 $`V`。把越界的选择嵌入所有定长选择中，可得这一层的损失至多为 $`VDM^k/k!`。对容量互异的各层求和便给出总余项界。

{docstring AnalyticNumberTheory.SieveMethods.sieveWindowMass}

{docstring AnalyticNumberTheory.SieveMethods.rosser_slice_window_factorial}

{docstring AnalyticNumberTheory.SieveMethods.brunLayer_remainder_le_factorials}

{docstring AnalyticNumberTheory.SieveMethods.rosser_slice_le_window_selections}

{docstring AnalyticNumberTheory.SieveMethods.brunLayer_remainder_eq_sum_slices}

# 使二维下筛保留正主项的参数
%%%
tag := "a-positive-lower-sieve-with-support-below-the-eighth-power"
file := "a-positive-lower-sieve-with-support-below-the-eighth-power"
%%%

下筛的各层容量依次为 $`1,3,5,\ldots`，首次越界长度为 $`2n`。若第 $`n` 层的密度和至多为 $`2un`，倒乘积至多为 $`e^{2un}`，各层损失之和除以 $`V` 至多为 $`2u^2e^{2u}/(1-u^2e^{2+2u})`。取 $`u=253/1000`、$`q=777/1000`，这个比值严格小于一，同时筛权支撑指数 $`1+2q/(1-q)` 严格小于八。这两个条件分别控制主项和算术余项。

{docstring AnalyticNumberTheory.SieveMethods.brun_lower_remainder_even_layers}

{docstring AnalyticNumberTheory.SieveMethods.brun_seven_factor_parameters}

# 两个剩余类的筛乘积与孪生素数常数
%%%
tag := "the-two-residue-product-and-the-twin-prime-constant"
file := "the-two-residue-product-and-the-twin-prime-constant"
%%%

在奇素数处删去两个剩余类，在 $`2` 处删去一个，所得有限乘积记为 $`P(z)`。把每个局部因子除以 $`(1-1/p)^2`，在 $`2` 处得到 $`2`，在奇素数处得到 $`1-1/(p-1)^2`。后者的乘积趋于孪生素数常数 $`C_2`。结合 Mertens 第三定理，即得 $`(\log z)^2P(z)\to 2e^{-2\gamma}C_2>0`。同一分解也给出实际有限截点的精确恒等式。

{docstring AnalyticNumberTheory.SieveMethods.tendsto_primeFinset_prod_of_hasProd}

{docstring AnalyticNumberTheory.SieveMethods.binarySieveProduct}

{docstring AnalyticNumberTheory.SieveMethods.twinSieveData_eulerProd}

{docstring AnalyticNumberTheory.SieveMethods.binarySieveProduct_pos}

{docstring AnalyticNumberTheory.SieveMethods.binarySieveProduct_le_one}

{docstring AnalyticNumberTheory.SieveMethods.binarySieveProduct_factorization}

{docstring AnalyticNumberTheory.SieveMethods.tendsto_log_sq_mul_binarySieveProduct}

# 几何缩放下的一致估计
%%%
tag := "uniform-comparison-under-geometric-rescaling"
file := "uniform-comparison-under-geometric-rescaling"
%%%

设 $`A(t),B(t)\to c>0`，且 $`B` 在非负半轴上有上界。对任意 $`q>0`、$`b>1`，充分大的 $`t` 同时满足所有 $`n\ge1` 的不等式 $`B(tq^n)\le A(t)b^n`。证明先用 $`b^n` 的增长控制所有大指标，再对剩下的有限多个指标逐一取极限。这样使用筛乘积的渐近式时，指标数可以随截点增长。

{docstring AnalyticNumberTheory.AnalyticTools.eventually_geometric_rescalings_le}

# 二维筛乘积在几何截点间的比值
%%%
tag := "euler-product-ratios-at-bruns-geometric-cutoffs"
file := "euler-product-ratios-at-bruns-geometric-cutoffs"
%%%

令 $`w_i=\exp(q^{i+1}\log z)`。当 $`e^{-u}<q<1` 时，对充分大的 $`z` 及所有 $`i\ge0`，有 $`P(w_i/2)/P(z)\le e^{2u(i+1)}`。证明在变量 $`t=\log z` 上比较 $`t^2P(e^t)` 和 $`t^2P(e^t/2)`，两者具有同一个正极限。左端截点取半，使得恰好等于 $`w_i` 的素数也计入上界。

{docstring AnalyticNumberTheory.SieveMethods.eventually_binarySieveProduct_windows}

# 局部筛密度的和与乘积
%%%
tag := "uniform-mass-and-product-bounds-for-two-residue-sieves"
file := "uniform-mass-and-product-bounds-for-two-residue-sieves"
%%%

若每个筛素数的密度 $`g(p)` 不超过双剩余类模型的密度，那么任一闭区间 $`[w,z]` 内的倒筛乘积都不超过 $`P(w/2)/P(z)`。由 $`e^{g(p)}\le(1-g(p))^{-1}`，同一区间内的密度和至多为倒乘积的对数。因此，充分大的 $`z` 同时给出各层所需的两个界 $`e^{2u(i+1)}` 和 $`2u(i+1)`。筛素数可以只是 $`z` 以内素数的一部分。

{docstring AnalyticNumberTheory.SieveMethods.exp_sieveWindowMass_le_factor}

{docstring AnalyticNumberTheory.SieveMethods.sieveWindowFactor_le_binarySieveProduct_quotient}

{docstring AnalyticNumberTheory.SieveMethods.eventually_two_residue_layer_bounds}

# 每个奇素数至多筛去两类的下界
%%%
tag := "bruns-lower-bound-for-two-residue-sieves"
file := "bruns-lower-bound-for-two-residue-sieves"
%%%

设 $`S` 是筛余集合的大小，$`X` 是序列的近似大小。若奇素数处至多删去两个剩余类，在 $`2` 处至多删去一个，且所用素数不超过 $`z`，则存在绝对常数 $`c>0` 和 $`0<\beta<8`，使得充分大的 $`z` 满足

$$`S\ \ge\ \frac{cX}{(\log z)^2}-\sum_{\substack{d\mid P\\d\le z^\beta}} |r_d|.`

这里 $`P` 是筛素数的乘积。先用局部密度控制首次越界的各层，再用双剩余类乘积给出统一的主项下界。常数和 $`z` 的起始值都可独立于被筛序列选取，因而也适用于随目标偶数变化的剩余类。

{docstring AnalyticNumberTheory.SieveMethods.binarySieveProduct_le_eulerProd}

{docstring AnalyticNumberTheory.SieveMethods.eventually_brun_lower_two_residues}

{docstring AnalyticNumberTheory.SieveMethods.exists_brun_lower_two_residues}

{docstring AnalyticNumberTheory.SieveMethods.siftedCount_brun_lower_of_remainder}

{docstring AnalyticNumberTheory.SieveMethods.prod_map_descPrimeList}

{docstring AnalyticNumberTheory.SieveMethods.rosserRemainder_congr}

# 偶数分拆的局部根数与同余误差
%%%
tag := "local-roots-for-the-even-sum-sieve"
file := "local-roots-for-the-even-sum-sieve"
%%%

对给定偶数 $`2N`，在 $`1\le n\le N` 上筛 $`n(2N-n)`。模素数 $`p` 的两个根是 $`0` 和 $`2N`，恰在 $`p\mid 2N` 时重合。由中国剩余定理，模平方自由数 $`d` 的根数是各素数处根数的乘积。每个根类在区间内的计数与 $`N/d` 相差至多一，故 $`|r_d|\le 2^{\omega(d)}`。这里 $`\omega(d)` 计不同的素因子。

{docstring AnalyticNumberTheory.SieveMethods.goldbachOmega_le_twinOmega_prime}

{docstring AnalyticNumberTheory.SieveMethods.goldbachBrunData}

{docstring AnalyticNumberTheory.SieveMethods.abs_goldbachBrunData_rem_le}

{docstring AnalyticNumberTheory.SieveMethods.abs_goldbachBrunData_rem_le_two_pow}

# 双剩余类筛的余项总和
%%%
tag := "summing-the-errors-of-two-residue-sieves"
file := "summing-the-errors-of-two-residue-sieves"
%%%

对正整数 $`d`，平方自由除数共有 $`2^{\omega(d)}` 个，至多为全部正除数的个数 $`\tau(d)`。若筛余项满足 $`|r_d|\le 2^{\omega(d)}`，将求和范围扩大到 $`1\le d\le Y`，再用除数函数的初等平均值界，就得到 $`\sum_{d\mid P,\,d\le Y}|r_d|\le Y(1+\log Y)`。

{docstring AnalyticNumberTheory.SieveMethods.two_pow_primeFactors_card_le_divisors_card}

{docstring AnalyticNumberTheory.SieveMethods.sum_abs_two_residue_rem_le}

# 在八次方根处截断 Brun 筛
%%%
tag := "bruns-lower-sieve-at-the-eighth-root"
file := "bruns-lower-sieve-at-the-eighth-root"
%%%

取 $`z=(2N)^{1/8}`、$`Y=z^\beta`。因为 $`\beta<8`，所以 $`Y(1+\log Y)+1=o(z^8/(\log z)^2)`。于是对近似大小为 $`N`、每个平方自由模数的误差至多为 $`2^{\omega(d)}` 的双剩余类筛，筛余数目至少为 $`1+cN/(\log(2N))^2`。保留的一个单位供后面扣除 $`n=1`。

{docstring AnalyticNumberTheory.SieveMethods.eventually_brun_level_error_small}

{docstring AnalyticNumberTheory.SieveMethods.exists_brun_eighth_root_lower}

# 从没有小素因子的乘积到几乎素数对
%%%
tag := "counting-prime-factors-in-a-sifted-pair"
file := "counting-prime-factors-in-a-sifted-pair"
%%%

如果正整数 $`m<z^k` 的每个素因子都大于 $`z`，那么它的素因子总数严格小于 $`k`。这里按重数计算，例如 $`12=2^2\cdot3` 计三个。对筛余乘积 $`nF(n)` 的两个因子分别使用这一结论即可。一个乘积即使有多个原像，也只会让符合条件的 $`n` 更多，因而下界不需要乘积映射单射。

{docstring AnalyticNumberTheory.SieveMethods.primeFactorsList_length_lt_of_coprime_primeProd}

{docstring AnalyticNumberTheory.SieveMethods.almostPrimePairStarts}

{docstring AnalyticNumberTheory.SieveMethods.siftedCount_le_almostPrimePairStarts_add_one}

# 七素因子分拆与相差二的几乎素数对
%%%
tag := "seven-prime-factors-in-even-sums-and-gap-two-pairs"
file := "seven-prime-factors-in-even-sums-and-gap-two-pairs"
%%%

每个充分大的偶数都能写成 $`a+b`，其中 $`a,b\ge2`，两者各自至多含七个素因子，重数计入。相差二且满足同样条件的整数对也有无穷多组。

更精确地说，存在同一个常数 $`c>0`，对所有充分大的 $`N`，在 $`2\le n\le N` 中，使 $`n,2N-n` 都符合条件的选择至少有 $`cN/(\log(2N))^2` 个。对 $`n,n+2` 也有这个下界。证明在 $`(2N)^{1/8}` 处筛去小素因子。每个分量都严格小于 $`2N`，八个剩下的素因子相乘就会超过这个上限。

{docstring AnalyticNumberTheory.SieveMethods.brun_seven_factor_pair_counts}

{docstring AnalyticNumberTheory.SieveMethods.eventually_even_sum_two_seven_factor_numbers}

{docstring AnalyticNumberTheory.SieveMethods.infinite_seven_factor_pairs_gap_two}

# 孪生素数与二元 Goldbach 表示
%%%
tag := "brun-and-selberg"
file := "brun-selberg"
%%%

{index}[Brun 定理]对所有 $`p,p+2` 都是素数的 $`p`，级数 $`\sum 1/p` 收敛。证明把 $`p` 按 $`2^k\le p<2^{k+1}` 分组，再用 Brun 筛所得的计数上界估计每一组。

{docstring brun_twin_primes_summable}

对于偶数 $`2N`，Selberg 筛还给出素数表示 $`2N=p+p'` 的个数上界。奇素数 $`\ell` 通常筛去两个剩余类，当 $`\ell\mid N` 时这两个类重合。由此在统一上界 $`O(N/(\log N)^2)` 上出现修正因子 $`\prod_{\ell\mid N,\,\ell>2}(1+1/(\ell-2))`。{ref "goldbach-exceptional-set"}[Goldbach 例外集]一文则说明有表示的偶数占多大比例。

{docstring selberg_goldbach_upper_bound}

# 粗数支撑上的特征大筛
%%%
tag := "sifted-character-large-sieve"
%%%

设 $`a_n` 支撑在 $`M<n\le M+N`，且 $`a_n\ne0` 时 $`n` 没有不超过 $`Q` 的素因子，$`Q\ge1` 可以是实数。记 $`P(\chi)=\sum_{M<n\le M+N}a_n\chi(n)`。则本原特征的大筛估计保留随导子 $`q` 变化的对数权：

$$`\sum_{q\le Q}\log(Q/q)\sum_{\chi\bmod q}^{*}|P(\chi)|^2
\le (N-1+\lfloor Q\rfloor^2)\sum_{M<n\le M+N}|a_n|^2.`

{docstring rough_character_large_sieve_log_weight}

更一般地，记 $`\tau_q(\bar\chi,n)=\sum_{c\bmod q}\bar\chi(c)e(nc/q)`。在固定的 $`q` 上，有限 Parseval 恒等式把全部特征的 Gauss 变换平方和准确地化成分母为 $`q` 的既约分数上的平方和。由此对任意系数得到

$$`\sum_{q\le Q}\frac1{\varphi(q)}\sum_{\chi\bmod q}
\left|\sum_{M<n\le M+N}a_n\tau_q(\bar\chi,n)\right|^2
\le (N-1+Q^2)\sum_{M<n\le M+N}|a_n|^2.`

{docstring gauss_polynomial_large_sieve}


证明先对全体特征引入 Gauss 和权 $`|\tau(\overline\chi)|^2/\varphi(q)`，用正交性把加权均方化为 Farey 分数处的三角多项式均方。一个导子为 $`q` 的本原特征可以提升到 $`qd\le Q`，其中 $`d` 无平方因子且与 $`q` 互素。粗数支撑使这些提升在多项式中取值相同。对 $`d\le Q/q` 加权求和便产生 $`\log(Q/q)`。

{docstring gauss_weighted_character_large_sieve}

把同一模数 $`q` 的每个特征换为诱导它的本原特征 $`\chi^*`，对任意系数有

$$`\sum_{\chi\bmod q}\left|\sum_{M<n\le M+N}a_n\chi^*(n)\right|^2
\le (N-1+q)\sum_{M<n\le M+N}|a_n|^2.`

把左侧按导子 $`d\mid q` 分组后，每组都能用分母为 $`d` 的简化分数处的加法均方控制。这些分数在同一分母为 $`q` 的网格上，相邻点模一的间距至少为 $`1/q`。

{docstring inducing_characters_large_sieve}

对任意系数也有按导子截断的估计。设 $`1\le D`，在 $`D<q\le Q` 的本原特征上，以 $`1/\varphi(q)` 取均方。对通常的特征大筛作分部求和，得到

$$`\sum_{D<q\le Q}\frac1{\varphi(q)}
\sum_{\chi\bmod q}^{*}|P(\chi)|^2
\le\left(2Q+\frac{2N}{D}\right)\sum_{M<n\le M+N}|a_n|^2.`

在整数截点 $`D,Q` 上，右侧的 $`2N/D` 可以换为 $`N/D`。对 von Mangoldt 系数使用这一估计，可在 Barban 方差的导子和中保留上截点所带的因子。

{docstring reciprocal_conductor_large_sieve_real}

# 固定模数本原诱导特征的区间大筛
%%%
tag := "inducing-interval-large-sieve"
file := "inducing-interval-large-sieve"
%%%

令 $`\chi^*` 为诱导模 $`q` 特征 $`\chi` 的本原特征。对任意复系数和任意起点 $`M`，长度 $`N\ge1` 的区间满足

$$`\sum_{\chi\bmod q}\left|\sum_{M<n\le M+N}a_n\chi^*(n)\right|^2
\le q\left(1+\left\lfloor\frac{N-1}{q}\right\rfloor\right)\sum_{M<n\le M+N}|a_n|^2.`

有限维对偶性把左侧的估计化为一个非负周期权的区间估计。用{ref "periodic-interval-mass"}[完整周期补齐区间]，再用{ref "inducing-character-parseval"}[本原诱导特征的均方恒等式]计算每个周期的总量。尤其当 $`1\le N\le q` 时，系数就是 $`q`。

{docstring inducing_characters_interval_large_sieve}

# 素数支撑的混合大筛
%%%
tag := "prime-hybrid-sieve"
file := "prime-hybrid-sieve"
%%%

设 $`Q,T\ge1`，$`Y\ge[Q^2(T+2)]^8`。在任意有限素数集 $`S\subset(Y,\infty)` 上给定复系数 $`a_p`，同时对模数不超过 $`Q` 的原特征和高度 $`|t|\le T` 取均方，有

$$`\sum_{q\le Q}\ \sum_{\chi\bmod q}^{*}\int_{-T}^{T}
\left|\sum_{p\in S}a_p\chi(p)p^{-it}\right|^2dt
\le\frac{6\pi^3}{\log Y}\sum_{p\in S}p\,|a_p|^2.`

利用系数只支撑在素数上，可把同一个特征提升到多个辅助模数。对这些模数应用大筛，会在分母得到 $`\log Y`。界与 $`S` 中最大素数无关，也包括模一的特征。

{docstring prime_hybrid_large_sieve}

# 线性筛函数
%%%
tag := "linear-sieve-functions"
file := "linear-sieve"
%%%

{index}[线性筛函数]一维筛的上、下主项分别涉及函数 $`F(u)` 和 $`f(u)`。筛限与筛除素数上界之比以对数尺度参数 $`u` 表示。归一化取 $`1\le u\le2` 时 $`uF(u)=2e^\gamma`，$`uf(u)=0`，其中 $`\gamma` 是 Euler 常数。对 $`u>2`，二者满足

$$`(uF(u))'=f(u-1),\qquad (uf(u))'=F(u-1).`

右端只用到一个单位之前的值。因此从初始区间出发，每次积分就能把两函数再延拓一个单位。形式化给出在 $`[1,\infty)` 上的连续解，并证明初始值与积分递推唯一决定这个解。

{docstring hasDerivAt_mul_linearSieveFunction}

{docstring linearSieveFunction_unique}

在 $`1\le u\le3` 上，上筛函数保持 $`F(u)=2e^\gamma/u`。下筛函数从 $`u=2` 处的零开始，在 $`2\le u\le4` 上等于 $`2e^\gamma\log(u-1)/u`。这个对数来自积分 $`\int_2^u (v-1)^{-1}\,dv`。

{docstring linearSieveUpper_eq_of_le_three}

{docstring linearSieveLower_eq_of_le_four}

从算术筛权也能读出截断误差的符号。把筛权与乘性密度的乘积按平方自由因子求和，完整的 Möbius 展开给出 Euler 乘积。按素因子递减次序在第一个违反截断条件的前缀处分组，便得到剩余贡献的精确有限和。上筛的密度和等于 Euler 乘积加上这项非负余量，下筛的密度和等于 Euler 乘积减去相应余量。

{docstring rosser_main_term_eq}

{docstring betaSieve_main_terms}

随着参数 $`u` 增大，可以统一压低两种余量。设 $`V(z)=\prod_{p\le z}(1-g(p))`，乘积取在指定的筛素数上，并假设任意窗口 $`[w,z']` 上的局部积满足筛维数条件，常数为 $`A,\kappa`。取 $`y=z^u` 和 $`\beta=1+u/3`。对所有充分大的 $`u`，上、下筛的首次截断余量均至多为

$$`2A\,V(z)\exp\!\left(-\tfrac12 u\log u\right).`

下述定理对任意给定的有限递减素数表成立。门槛 $`u_0` 只依赖筛维数条件中的 $`A,\kappa`。

{docstring rosser_fundamental_lemma}

对实际筛余计数 $`S`，设 $`X` 为原序列的总量模型，$`r_d` 为被 $`d` 整除的项数与其模型值之差。将两侧筛权的界代入，可得

$$`|S-XV(z)|\le 2A X V(z)e^{-u\log u/2}
+\sum_{\substack{d\mid P(z)\\ d<z^u}} |r_d|.`

第一项只取决于筛密度，第二项保留了原序列在截断范围内的算术误差。

{docstring siftedCount_fundamental_lemma}

# Dickman 函数与上下筛之差
%%%
tag := "sieve-dickman"
file := "dickman"
%%%

{index}[Dickman 函数]在 $`0\le v\le 1` 上取一，随后满足 $`v\rho'(v)=-\rho(v-1)`。这个延迟方程把线性筛的两个主函数联系起来。对 $`u\ge1` 有

$$`F(u)-f(u)=\frac{2e^\gamma}{u}\rho(u-1).`

{docstring linearSieve_gap_eq_dickman}

滑动区间上的积分恒等式给出 $`\rho(v)>0`，并可逐个单位区间迭代。对整数 $`n\ge0` 和 $`v\ge n`，有 $`\rho(v)\le1/n!`。因此在 $`u\ge n+1` 时，上下筛主函数之差严格为正，且至多为 $`2e^\gamma/(u\,n!)`。

{docstring dickman_le_inv_factorial}

{docstring linearSieve_gap_le_factorial}

# Buchstab 函数与线性筛的归一化
%%%
tag := "sieve-buchstab-limit"
file := "buchstab-limit"
%%%

{index}[Buchstab 函数]在 $`1\le u\le2` 上有 $`\omega(u)=1/u`，此后满足 $`(u\omega(u))'=\omega(u-1)`。这个递推给出大参数时的振幅界，从而证明极限存在。对延迟方程取 Laplace 变换，再求指数积分在零点的常数项，得到

$$`\lim_{u\to\infty}\omega(u)=e^{-\gamma}.`

{docstring log_one_add_buchstabLaplace}

{docstring tendsto_buchstab}

线性筛主函数满足 $`F(u)+f(u)=2e^\gamma\omega(u)`，而它们的差由 Dickman 函数给出。因此 $`F,f` 都趋于一。$`F` 在 $`[1,\infty)` 上严格递减，$`f` 在 $`[2,\infty)` 上严格递增。对每个整数 $`n\ge0`，当 $`u\ge n+1` 时，两者偏离一的绝对值都至多为 $`2e^\gamma/(u\,n!)`。

{docstring tendsto_linearSieve}

{docstring linearSieve_bracket_one}

{docstring linearSieve_factorial_error}

# 一维筛的乘积比较与两步递推
%%%
tag := "linear-sieve-products"
file := "euler-products"
%%%

记 $`V(t)=\prod_{p<t}(1-g(p))`。假设筛选区间内任意 $`[u,v)` 都满足
$`-L\le\sum_{u\le p<v}g(p)\log p-\log(v/u)\le A`，且 $`0\le g(p)\le1-1/B`。分部求和给出 $`\log(V(w)/V(z))` 与 $`\log(\log z/\log w)` 的双向比较。令 $`K=(A+1)+B(A+1)(1+2(A+1))`，对于 $`2\le w\le t\le z` 有

$$`\left|V(t)-V(z)\frac{\log z}{\log t}\right|
  \le e^{2K}(L+K)\frac{V(z)\log z}{(\log w)^2}.`

{docstring sieveEulerBelow_uniform_comparison}

对 Rosser 下筛，连续取两层素数时，第二层满足 $`q<p` 和 $`pq^3<y`。写 $`u=\log y/\log z`。若 $`u\ge2` 并且每个子区间的乘积比较误差满足声明中的 $`\eta\le10^{-4}` 条件，则以 $`V(q)\exp[-\log(y/pq)/\log q]` 加权的两层总贡献至多为 $`(19/20)V(z)e^{-u}`。进一步估计连续积分后，同一组假设下收缩因子可降至 $`74/100`。这样可在迭代中逐对控制余项。

{docstring linearSieve_prime_pair_contraction}

{docstring linearSieve_prime_pair_contraction_sharp}

# 等差数列的 Selberg 上界
%%%
tag := "selberg-progression-weights"
file := "progression-weights"
%%%

{index}[Brun–Titchmarsh 不等式]在 $`(x,x+y]` 中计数模 $`q` 的既约剩余类 $`a` 的素数。给定 $`z\ge1`，令 $`S` 为不超过 $`z` 且与 $`q` 互素的无平方因子正整数，定义

$$`G=\sum_{d\in S}\frac{1}{\varphi(d)},\qquad
 H=\sum_{d\in S}\frac{\sigma_1(d)}{\varphi(d)},\qquad \sigma_1(d)=\sum_{b\mid d}b.`

用 Selberg 权估计筛余数目，分别按逐项上界与权的绝对值总和估计计数误差，得到

$$`\pi(x+y;q,a)-\pi(x;q,a)\le z+\frac{y}{qG}+
    \min\left\{z^2,\left(\frac HG\right)^2\right\}.`

这里 $`z` 包含筛选时需要单独计入的小素数。保留 $`G,H` 的有限和，可以直接代入指定的筛限计算。

{docstring selberg_sieve_ap_upper_bound_refined}

# Rosser 线性筛的上下界
%%%
tag := "rosser-linear-sieve-bounds"
file := "rosser-linear-sieve"
%%%

令 $`P(z)` 为待筛素数中小于 $`z` 者的乘积，$`V(z)=\prod_{p\mid P(z)}(1-g(p))`。在总规模为 $`X` 的序列中，记 $`S(z)` 为与 $`P(z)` 互素的项数，$`r_d` 为 $`d` 的倍数的实际计数与预期计数之差。假设局部密度与一保持固定距离，且所有子区间满足{ref "linear-sieve-products"}[一维对数和条件]，其中的常数固定。

对任意 $`\varepsilon>0`，存在只依赖于这些常数和 $`\varepsilon` 的筛限。当 $`z` 超过此筛限时，对全部 $`u\ge1` 有

$$`XV(z)(f(u)-\varepsilon)-R\ \le\ S(z)\ \le\
 XV(z)(F(u)+\varepsilon)+R,\qquad R=\sum_{\substack{d\mid P(z)\\d<z^u}}|r_d|.`

同一个 $`z` 下界对所有合乎条件的序列都适用。特别地，取固定 $`2<u\le4`，主项中的下筛函数为 $`2e^\gamma\log(u-1)/u>0`，因此在算术余项足够小时能得到正的筛余数目。

{docstring linearSieve_sifted_bounds}

# 线性筛余项的衰减率
%%%
tag := "quantitative-linear-sieve"
file := "quantitative-linear-sieve"
%%%

写 $`y` 为筛权的水平，取 $`2\le z\le y` 并令 $`u=\log y/\log z`。固定 $`A,D\ge0` 和 $`B>0`，假设每个待筛素数满足 $`g(p)\le1-1/B`。对于每个 $`2\le w\le v\le z`，要求 $`\sum_{w\le p<v}g(p)\log p-\log(v/w)` 落在 $`[-L,A]`，其中 $`0\le L\le D\log y/(\log\log y)^5`。求和只取待筛素数。

存在只依赖于 $`A,B,D` 的 $`c>0`，使得对充分大的 $`y` 和上述全部 $`z`，有

$$`XV(z)(f(u)-E)-R\le S(z)\le XV(z)(F(u)+E)+R,
\qquad E=c(\log\log y)^{-3/10},\quad R=\sum_{\substack{d\mid P(z)\\d<y}}|r_d|.`

两侧使用同一个算术余项 $`R`，其中每个除数的系数都是一。主项中的误差随 $`y` 衰减，即使 $`z` 靠近区间的任一端点也适用。

{docstring linearSieve_quantitative_bounds}

# 全范围 Brun–Titchmarsh 不等式
%%%
tag := "brun-titchmarsh-full"
file := "brun-titchmarsh-full"
%%%

对实数 $`x\ge0`、整数 $`q\ge1` 和区间长度 $`y>q`，记 $`\pi(x;q,a)` 为不超过 $`x` 且同余于 $`a\bmod q` 的素数个数。则

$$`\pi(x+y;q,a)-\pi(x;q,a)\le \frac{2y}{\varphi(q)\log(y/q)}.`

上式对任意剩余类和任意实区间端点成立，还可把不等号加强为严格小于。取 $`q=1` 就得到普通素数计数函数的区间上界。

{docstring brun_titchmarsh_two}

{docstring brun_titchmarsh_strict}

{docstring brun_titchmarsh_primeCounting}

证明中，$`1<y/q\le20000` 的部分用至多六个小素数做有限容斥。对于 $`y/q\ge16000`，把候选下标平移为没有小素因子的整数，再用{ref "large-sieve-local-gaps"}[保留分母权重的大筛]。此处需要对每个实截点成立的数值估计。记 $`D(x)=\sum_{d\le x}\mu^2(d)/\varphi(d)`，则 $`x\ge6` 时 $`D(x)\ge\log x+1.076`。用 Abel 分部求和可推出，在 $`z\ge100` 时有

$$`\sum_{d\le z}\frac{\mu^2(d)}{\varphi(d)(1+d/z)}\ge\log z+0.31.`

{docstring selbergDenominator_ge_log_surplus}

{docstring selbergWeightedDenominator_ge_log}

# Selberg 均值系数在半平面上的绝对收敛
%%%
tag := "absolute-convergence-of-selberg-mean-coefficients"
file := "absolute-convergence-of-selberg-mean-coefficients"
%%%

对 $`0\le c\le1`，系数的素数幂贡献只出现在 $`p,p^2`。当 $`1/2<s\le1` 时，两项的绝对值之和至多为 $`7p^{-2s}`。这给出余项估计所需的全部分数阶矩。

{docstring AnalyticNumberTheory.SieveMethods.selbergMeanCoefficient_summable_at}

# 筛分母误差中小于二分之一的任意指数
%%%
tag := "selberg-denominator-all-exponents-below-a-half"
file := "selberg-denominator-all-exponents-below-a-half"
%%%

给定 $`0<\delta<1/2`，存在 $`C_\delta` 使所有 $`x>0` 都满足 $`|G(x)-\log x-C_S|\le C_\delta x^{-\delta}`。把上一条目的 $`s` 取作 $`1-\delta`，即可将调和卷积余项逐项求和。

{docstring AnalyticNumberTheory.SieveMethods.abs_selbergDenominator_sub_log_constant_of_lt_half}

# 无限制 Selberg 筛分母的幂次余项
%%%
tag := "power-saving-in-the-selberg-denominator"
file := "power-saving-in-the-selberg-denominator"
%%%

只保留平方自由数后，$`\sum_{d\le x}\mu(d)^2/\varphi(d)=\log x+C+O(x^{-1/4})`，其中 $`C=\gamma+\sum_p\log p/(p(p-1))`。筛权的 Möbius 反演在指数 $`3/4` 处绝对收敛，这提供了误差所需的四分之一次矩。

{docstring AnalyticNumberTheory.SieveMethods.selbergDenominator_eq_harmonic_convolution}

{docstring AnalyticNumberTheory.SieveMethods.tsum_selbergNormalizedCoefficient_centered}

{docstring AnalyticNumberTheory.SieveMethods.abs_selbergDenominator_sub_log_constant}

# 长区间上的 Brun–Titchmarsh 系数二
%%%
tag := "brun-titchmarsh-two"
file := "brun-titchmarsh"
%%%

给定 $`q\ge1`、$`x\ge0`，令 $`u=y/q`。存在一个与 $`x,q,a` 都无关的绝对常数 $`U>1`，使得当 $`u\ge U` 时，

$$`\pi(x+y;q,a)-\pi(x;q,a)\le\frac{2y}{\varphi(q)\log(y/q)}.`

这里的 $`U` 是存在性结论。这个版本把系数取到二，同时保留区间起点与模数上的一致性。

{docstring brun_titchmarsh_two_eventually}

为消去筛权对模数的依赖，把数列写成 $`qk+a`，先分出不超过筛限的小素数。对模 $`q` 的平移取平均，至少有一个平移保留 $`\varphi(q)/q` 比例的候选下标。用中国剩余定理可令保留的下标同时避开其余所有小素因子。

{docstring selberg_progression_to_rough}

对于{ref "selberg-progression-weights"}[Selberg 权的两个有限和]，在 $`q=1` 时有 $`H(z)/z\to15/\pi^2`，以及
$`G(z)-\log z\to B=\gamma+\sum_p\log p/[p(p-1)]`。这里 $`B>1.28`。取 $`z=\sqrt{u}/2`，不等式 $`(15/\pi^2)^2<4(B-\log2)` 给出严格余量，足以吸收计数误差。这个均值论证采用 Selberg 的平移方法。[Granville 与 Soundararajan，《Multiplicative number theory》，第 1.4.3 节](https://dms.umontreal.ca/~andrew/PDF/Book.To1.4.pdf#page=44)

{docstring tendsto_selbergDenominator_sub_log}

{docstring tendsto_selbergIntervalWeightMass_div}

# 平移素数与三个素因子
%%%
tag := "shifted-almost-primes"
file := "shifted-almost-primes"
%%%

固定非零偶整数 $`h`，令 $`\Omega(n)` 表示按重数计的素因子个数，例如 $`\Omega(12)=3`。存在只依赖于 $`h` 的 $`c_h>0`，使充分大的 $`x` 满足

$$`\#\{p\le x : p\ \text{为素数},\ \Omega(|p-h|)\le3\}
     \ge c_h\frac{x}{(\log x)^2}.`

取 $`h=-2` 即知有无穷多个素数 $`p` 使 $`p+2` 至多有三个素因子。证明对平移后的素数使用 {ref "rosser-linear-sieve-bounds"}[Rosser 线性筛]，再以 Kuhn 权扣除带有中等大小素因子的项。算术级数中的平均误差由 {ref "bombieri-vinogradov"}[Bombieri–Vinogradov 定理]控制。

{docstring shiftedAlmostPrimes_lower}

{docstring infinite_primes_shift_threeFactors}

# 非等距点列的求和常数
%%%
tag := "individual-spacing-sums"
file := "individual-spacings"
%%%

对有限实点列 $`x_r`，给每个点指定 $`\delta_r>0`，满足 $`\delta_r\le|x_r-x_s|` 对所有 $`s\ne r` 成立。在固定点 $`x_s` 两侧，指数核的加权和分别受单侧等距点列控制。将这些指数估计对尺度积分，就得到二次和四次核的显式常数

$$`\sum_{r\ne s}\frac{\delta_r}{(x_r-x_s)^2}\le\frac{\pi^2}{3\delta_s},
\qquad
\sum_{r\ne s}\frac{\delta_r}{(x_r-x_s)^4}\le\frac{\pi^4}{45\delta_s^3}.`

常数分别来自 $`2\zeta(2)` 与 $`2\zeta(4)`。取越来越长的等距点列并固定其中点，两式左边都趋于相应的上界。

{docstring AnalyticNumberTheory.AnalyticTools.sum_separated_exponential_right}

{docstring AnalyticNumberTheory.AnalyticTools.hilbert_quadratic_row}

{docstring AnalyticNumberTheory.AnalyticTools.hilbert_quartic_row}

# 非均匀间距的大筛
%%%
tag := "large-sieve-local-gaps"
file := "local-gap-large-sieve"
%%%

设点 $`\alpha_r` 在圆周 $`\mathbb R/\mathbb Z` 上两两相异。取 $`0<\delta_r\le1`，使每个其他点与 $`\alpha_r` 的圆周距离至少是 $`\delta_r`。对 $`S(\alpha)=\sum_{M<n\le M+N}a_ne^{2\pi i n\alpha}`，有

$$`\sum_r\frac{|S(\alpha_r)|^2}{N+C/(\pi\delta_r)}
     \le\sum_{M<n\le M+N}|a_n|^2,\qquad
 C=\sqrt{\pi^2/3+2\bigl(4+\sqrt{16+\pi^4/45}\bigr)}<4.452.`

例如对 $`Q` 阶 Farey 分数 $`a/q`，与另一既约分数 $`b/d` 的圆周距离至少为 $`1/(qd)`。所以分母为 $`q` 的每一项可取 $`\delta_r=1/(qQ)`，相应的大筛权为 $`N+CqQ/\pi`。把同分母的项合并，就得到按分母加权的算术大筛。

{docstring weighted_analytic_large_sieve}

{docstring weighted_farey_large_sieve}

{docstring weighted_arithmetic_large_sieve}

证明先在实轴上估计带核 $`1/(x_r-x_s)` 的 Hilbert 二次型。将对应的 Hermitian 矩阵平方，在特征向量上，对易子项的二次型为零。剩余项由{ref "individual-spacing-sums"}[逐点间距的二次、四次核估计]及两个不同极点的混合估计控制。最后对各点的整数平移交替求和并取平均，把实轴核化为 $`\pi/\sin(\pi x)`。

{docstring AnalyticNumberTheory.AnalyticTools.hilbert_mixed_quadratic_row_sharp}

{docstring AnalyticNumberTheory.AnalyticTools.weighted_hilbert_inequality}

{docstring weighted_hilbert_cosecant}

# Brun–Titchmarsh 系数与实零点
%%%
tag := "brun-titchmarsh-improvement-zeros"
file := "improved-coefficient-and-zeros"
%%%

固定 $`0<\eta<1` 和 $`0<\alpha<1`。假定对所有充分大的 $`x`，在 $`3\le q<x^\alpha` 的所有既约剩余类上都有
$$`\pi(x;q,a)\le\frac{(2-\eta)x}{\varphi(q)\log(x/q)}.`
这个假设比{ref "brun-titchmarsh-full"}[已证的系数二]强。取非负权 $`\Lambda(n)(1+\Re\chi(n))`，估算其部分和，再与对数导数在一个实零点附近的估计相比，可得 $`1-\beta\ge c/\log q`。同一正数 $`c` 适用于所有 $`q\ge3` 及模 $`q` 的所有实非主特征，包括由较小导子诱导的特征。

{docstring BrunTitchmarshImprovement}

{docstring positiveCharacterMangoldt_of_brunTitchmarsh}

{docstring real_zero_gap_of_brunTitchmarsh_improvement}

# 素数对与二素数表示的筛上界
%%%
tag := "prime-pair-selberg-eight"
file := "prime-pair-upper-bound"
%%%

给定非零偶整数 $`h`，令 $`Z(x,h)` 计数满足 $`p\le x`、$`|p-h|` 也为素数的素数 $`p`。每个奇素数 $`\ell\mid h` 都改变一个局部因子。写成乘积就是

$$`C_2=\prod_{\ell>2}\left(1-\frac{1}{(\ell-1)^2}\right),\qquad
 C(h)=C_2\prod_{\substack{\ell\mid h\\\ell>2}}\frac{\ell-1}{\ell-2},`

其中两处乘积都只取素数。存在绝对常数 $`K>0`，使所有 $`x\ge3` 与上述所有 $`h` 同时满足

$$`Z(x,h)\le 8C(h)\frac{x}{\log^2x}\left(1+K\frac{\log\log x}{\log x}\right).`

取 $`h=-2` 得到孪生素数对的上界。取 $`h=N`、$`x=N`，得到偶数 $`N\ge4` 的有序表示 $`p+q=N` 的上界。后一计数中，$`p\ne q` 的一对素数按两种顺序各计一次。

{docstring primePair_eight}

{docstring twinPrime_eight}

{docstring goldbachRepCount_eight}

系数八来自两个因子。对 $`\ell\nmid h` 的奇素数，条件 $`p\equiv h\bmod\ell` 选中 $`\ell-1` 个既约类中的一个，故 Selberg 分母在 $`\ell` 处的权为 $`1/(\ell-2)`。相应的截断和满足 $`2C(h)D_h(z)\ge\log z-L`，其中 $`L` 是绝对常数。取 $`z^2=\sqrt{x}/(\log x)^B`，则 $`1/\log z` 的主项为 $`4/\log x`。分母的二与筛限的四相乘给出八。

{docstring primePairDenominator_lower}

平均余项需要{ref "bombieri-vinogradov"}[Bombieri–Vinogradov 定理]的带权形式。令 $`E_q(x)` 为 $`2\le y\le x` 和既约剩余类 $`a\bmod q` 上 $`|\pi(y;q,a)-\operatorname{Li}(y)/\varphi(q)|` 的上确界。对任意固定 $`A>0`，可选 $`B\ge0`，使

$$`\sum_{\substack{q\le\sqrt{x}/(\log x)^B\\q\ \text{无平方因子}}}
   \tau(q)^2E_q(x)\ll_A \frac{x}{(\log x)^A}.`

这里 $`\tau(q)` 是正约数个数。Cauchy–Schwarz 不等式将带权和归结为通常的平均误差与 $`\sum_{q\le x,\ q\text{ 无平方因子}}\tau(q)^4/\varphi(q)`，后者由 Mertens 乘积估为 $`O((\log x)^{16})`。

{docstring AnalyticNumberTheory.PrimeDistribution.squarefree_weighted_bombieri_vinogradov}

最后，在 $`(u,2u]` 上用 $`1/u` 控制每个倒数，并对倍增区间求和。对 $`a\ge3`，所得上界对上端点 $`b\ge a` 和偶位移 $`h\ne0` 一致，也适用于无穷尾和。

$$`\sum_{\substack{a<p\le b\\p,\ |p-h|\ \text{均为素数}}}\frac1p
   \ll \frac{C(h)}{\log a}.`

{docstring primePair_reciprocal_tail}
