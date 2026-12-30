import AnalyticNumberTheory.AnalyticTools.EntireFunctions.HadamardFactorization
import AnalyticNumberTheory.AnalyticTools.EntireFunctions.FiniteProductOrders
import AnalyticNumberTheory.AnalyticTools.EntireFunctions.WeierstrassData
import AnalyticNumberTheory.AnalyticTools.EntireFunctions.WeierstrassProduct
import AnalyticNumberTheory.AnalyticTools.EntireFunctions.WeierstrassMultiplicity
import AnalyticNumberTheory.AnalyticTools.EntireFunctions.EntireZeroFamily
import AnalyticNumberTheory.AnalyticTools.EntireFunctions.WeierstrassFactorization
import AnalyticNumberTheory.AnalyticTools.EntireFunctions.WeierstrassLogDerivative
import AnalyticNumberTheory.AnalyticTools.EntireFunctions.FiniteType
import AnalyticNumberTheory.AnalyticTools.EntireFunctions.PolynomialGrowth
import AnalyticNumberTheory.AnalyticTools.EntireFunctions.ExponentialOrder
import AnalyticNumberTheory.AnalyticTools.EntireFunctions.PowerSubstitution
import AnalyticNumberTheory.AnalyticTools.EntireFunctions.CosineOrder
import AnalyticNumberTheory.AnalyticTools.EntireFunctions.FiniteZeroOrder
import AnalyticNumberTheory.AnalyticTools.EntireFunctions.FiniteZeroConsequences
import AnalyticNumberTheory.AnalyticTools.EntireFunctions.CosineSquareRoot
import AnalyticNumberTheory.AnalyticTools.EntireFunctions.ZeroCountGrowth
import AnalyticNumberTheory.AnalyticTools.EntireFunctions.ZeroEnumeration
import AnalyticNumberTheory.AnalyticTools.EntireFunctions.CanonicalGenus
import AnalyticNumberTheory.AnalyticTools.EntireFunctions.CriticalType
import AnalyticNumberTheory.AnalyticTools.EntireFunctions.GenusShift
import AnalyticNumberTheory.AnalyticTools.EntireFunctions.MinimalHadamard
import AnalyticNumberTheory.AnalyticTools.EntireFunctions.HadamardType
import AnalyticNumberTheory.AnalyticTools.EntireFunctions.SequenceExponent
import AnalyticNumberTheory.AnalyticTools.EntireFunctions.LogarithmicExponent
import AnalyticNumberTheory.AnalyticTools.EntireFunctions.SineOrder
import AnalyticNumberTheory.AnalyticTools.EntireFunctions.SineZeros
import AnalyticNumberTheory.AnalyticTools.EntireFunctions.SymmetricProduct
import AnalyticNumberTheory.AnalyticTools.EntireFunctions.OddFactorization
import AnalyticNumberTheory.AnalyticTools.EntireFunctions.SineFactorization
import VersoManual

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open AnalyticNumberTheory.AnalyticTools.EntireFunctions

#doc (Manual) "整函数的典型乘积与零点展开" =>
%%%
tag := "entire-functions"
file := "entire-functions"
%%%

{index}[Weierstrass 因式分解]给出零点和重数后，可以用{ref "weierstrass-primary-factors"}[初等因子]构造相应的整函数。{ref "weierstrass-factorization-theorem"}[Weierstrass 分解定理]解释了为何还需要一个无零点的指数因子。有关收敛的准备可参阅{ref "infinite-products"}[无穷乘积与对数判别]。

{index}[Hadamard 因式分解]设 $`f` 是不恒为零的整函数，增长阶严格小于二。先把原点处的零点写成 $`z^m`。对其余每个零点 $`\rho`，取带指数修正的因子 $`(1-z/\rho)e^{z/\rho}`。同一零点按重数反复计入。Hadamard 定理说明余下的无零因子形如 $`e^{A+Bz}`。库中的陈述同时处理有限个和无限个非零零点。

{docstring hadamard_factorization_genus_one}

在避开零点处取对数导数，可将乘积换成和。修正因子的作用在这里清晰可见，每项为 $`1/(z-\rho)+1/\rho`，两个常数阶贡献相消，使远处零点的贡献更小。

{docstring hadamard_logDeriv_genus_one}

{ref "complex-bounds"}[Jensen 公式]给出圆盘内零点数的控制，而{ref "zeta-zeros"}[ζ 函数零点计数]将这些工具用于具有函数方程的特定整函数。

# Weierstrass 初等因子
%%%
tag := "weierstrass-primary-factors"
file := "weierstrass-primary-factors"
%%%

对 $`p\ge0` 定义
$$`E_p(u)=(1-u)\exp\!\left(\sum_{k=1}^p\frac{u^k}{k}\right).`

当 $`p=0` 时就是 $`1-u`。指数因子处处非零，所有 $`E_p` 都只在 $`u=1` 消失。指数中的多项式抵消了 $`\log(1-u)` 展开的前 $`p` 项。于是当 $`|u|\le1/2` 时，$`|E_p(u)-1|\le2|u|^{p+1}`。这个上界的常数与 $`p` 无关。

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.weierstrassPrimaryFactor}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.weierstrassPrimaryFactor_zero}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.weierstrassPrimaryFactor_eq_zero_iff}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.differentiable_weierstrassPrimaryFactor}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.norm_weierstrassPrimaryFactor_sub_one_le}

# 典型乘积的可变阶收敛条件
%%%
tag := "variable-degrees-in-weierstrass-products"
file := "variable-degrees-in-weierstrass-products"
%%%

给定一族非零复数 $`a_i`，允许重复。为每个点单独选取非负整数 $`p_i`，并要求对每个 $`R>0` 都有
$$`\sum_i (R/|a_i|)^{p_i+1}<\infty.`

每个满足 $`|a_i|\le R` 的指标都贡献至少一，故有界圆盘里只出现有限多个指标。特别地，每一点的重复次数都是有限的。这一条件在限制到任意指标子集后仍成立。

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.WeierstrassData}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.WeierstrassData.tendsto_norm}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.WeierstrassData.finite_fiber}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.WeierstrassData.subtype}

# 为每个零点选择修正阶数
%%%
tag := "choosing-primary-factor-degrees"
file := "choosing-primary-factor-degrees"
%%%

若 $`|a_n|\to\infty`，从 $`n=0` 开始取 $`p_n=n` 即可。固定 $`R>0`，充分大的 $`n` 满足 $`|a_n|\ge2R`，于是相应的项被 $`2^{-n-1}` 控制。

更一般地，局部有限的指标族是可数个有限集的并，给它任取一个到自然数的单射就能作同样的选择。如果已有 $`\sum_i|a_i|^{-q-1}<\infty`，则所有点都可以取固定的 $`p_i=q`。

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.weierstrassData_of_injective}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.exists_weierstrassData}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.weierstrassData_degree_index}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.weierstrassData_const}

# 可变阶乘积在紧集上的收敛
%%%
tag := "normal-convergence-of-weierstrass-products"
file := "normal-convergence-of-weierstrass-products"
%%%

令 $`P(z)=\prod_i E_{p_i}(z/a_i)`。在 $`|z|\le R` 上，仅需先取出满足 $`|a_i|<2R` 的有限个因子。其余因子满足
$$`\left|E_{p_i}(z/a_i)-1\right|\le 2(R/|a_i|)^{p_i+1}.`

在{ref "variable-degrees-in-weierstrass-products"}[可变阶收敛条件]下，右端可和。由{ref "uniform-convergence-of-function-products"}[函数项乘积的一致收敛判别]得到每个紧集上的一致收敛。

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.weierstrassProduct}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.weierstrassProduct_const}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.WeierstrassData.compact_bound}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.WeierstrassData.summable_norm_sub_one}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.WeierstrassData.multipliable}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.WeierstrassData.hasProdUniformlyOn}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.WeierstrassData.hasProdLocallyUniformlyOn}

# 可变阶乘积的整性与零点集合
%%%
tag := "zeros-of-weierstrass-products"
file := "zeros-of-weierstrass-products"
%%%

有限部分积都是整函数，它们的局部一致极限 $`P` 因而也是整函数。由 $`E_p(0)=1` 得 $`P(0)=1`。在给定点 $`z`，因子相对一的偏差绝对可和，故{ref "absolute-convergence-and-zero-factors"}[乘积的非零判别]给出
$$`P(z)=0\quad\Longleftrightarrow\quad \exists i,\ z=a_i.`

还可以沿任意指标子集及其补集把 $`P` 拆成两个整函数的乘积。

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.weierstrassProduct_zero}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.WeierstrassData.differentiable}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.WeierstrassData.eq_zero_iff}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.WeierstrassData.split}

# 按指定重数构造整函数
%%%
tag := "prescribing-zero-multiplicities"
file := "prescribing-zero-multiplicities"
%%%

固定 $`z_0`。所有满足 $`a_i=z_0` 的因子都在此处有单零点，它们只有有限多个。剩余因子的乘积在 $`z_0` 非零。因此
$$`\operatorname{ord}_{z_0}P=\#\{i:a_i=z_0\}.`

给定任意一族非零点，只要每个有界圆盘内计入重数后只有有限多个点，就能构造出恰好具有这些零点及重数的整函数，并让它在原点取值一。若还需在原点有 $`m` 重零点，再乘以 $`z^m` 即可。

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.analyticOrderAt_primaryFactor_div}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.WeierstrassData.analyticOrderAt_eq}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.WeierstrassData.analyticOrderNatAt_eq}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.exists_entire_of_locally_finite_zeros}

# 消去公共零点与整函数对数
%%%
tag := "entire-quotients-and-logarithms"
file := "entire-quotients-and-logarithms"
%%%

如果 $`f` 在 $`c` 有 $`m` 重零点，可以把它写成 $`f(z)=(z-c)^m f_0(z)`，其中 $`f_0` 在 $`c` 非零。因而两个不恒为零的整函数在每一点的零点阶数都相同时，它们的商可以延拓成无零点的整函数 $`h`。

在复平面上对 $`h'/h` 取原函数并选定积分常数，得到整函数 $`g` 使 $`h=e^g`。这一步解释了整函数分解式中指数因子的来源。

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.exists_div_pow_entire_of_differentiable}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.quotient_entire_ne_zero_of_eq_analyticOrderNatAt}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.exists_cexp_eq_of_differentiable_ne_zero}

# 整函数的非零零点按重数编号
%%%
tag := "nonzero-zeros-counted-with-multiplicity"
file := "nonzero-zeros-counted-with-multiplicity"
%%%

对不恒为零的整函数 $`f`，用数对 $`(a,j)` 记录零点，其中 $`a\ne0` 且 $`0\le j<\operatorname{ord}_a f`。这样每个零点恰出现指定的次数，有限多个零点和无限多个零点可以使用同一定义。

先除去原点处的幂因子，再在任意闭圆盘内考察余下的零点。由零点的孤立性和圆盘的紧性，圆盘中只有有限多个这样的数对，因而可以为整个指标族{ref "choosing-primary-factor-degrees"}[选择修正阶数]。

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.NonzeroZeroIndex}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.zeroLocation}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.zeroLocation_ne_zero}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.apply_zeroLocation}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.ncard_zeroLocation_fiber}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.finite_zeroLocation_in_disk}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.tendsto_norm_zeroLocation}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.exists_weierstrassData_zeroLocation}

# Weierstrass 整函数分解定理
%%%
tag := "weierstrass-factorization-theorem"
file := "weierstrass-factorization-theorem"
%%%

设 $`f` 是不恒为零的整函数，$`m=\operatorname{ord}_0 f`，非零零点按重数记作 $`a_i`。存在整函数 $`g` 和合适的非负整数 $`p_i`，使得
$$`f(z)=z^m e^{g(z)}\prod_i E_{p_i}(z/a_i).`

先用{ref "prescribing-zero-multiplicities"}[指定零点重数的乘积]构造 $`P`。消去公共零点以后，$`f/(z^mP)` 延拓为处处非零的整函数，故有{ref "entire-quotients-and-logarithms"}[整函数对数]。论证也适用于无限阶整函数。如果已给出趋向无穷的零点序列，直接取 $`p_n=n` 即可。

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.weierstrass_factorization_of_data}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.weierstrass_factorization}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.weierstrass_factorization_of_sequence}

# 不同修正阶数得到的乘积
%%%
tag := "comparing-weierstrass-products"
file := "comparing-weierstrass-products"
%%%

若两个满足收敛条件的乘积 $`P,Q` 在每个非零点给出的重数相同，则存在整函数 $`h` 使 $`P=Qe^h`。两族指标可以不同。因为两者都在原点取值一，所以 $`e^{h(0)}=1`。

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.WeierstrassData.compare}

# 可变阶乘积的对数导数
%%%
tag := "partial-fractions-for-weierstrass-products"
file := "partial-fractions-for-weierstrass-products"
%%%

在避开所有 $`a_i` 的点 $`z`，对乘积逐项取对数导数得到
$$`\frac{P'(z)}{P(z)}
=\sum_i\left(\frac1{z-a_i}+\sum_{k=1}^{p_i}\frac{z^{k-1}}{a_i^k}\right).`

括号里是一个整体，修正多项式抵消了单极点项在 $`z=0` 处展开的前几项。经修正的级数绝对收敛。对 $`f=z^m e^g P`，在 $`z\ne0` 且 $`f(z)\ne0` 处，右端再加上 $`m/z+g'(z)` 就是 $`f'/f`。

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.WeierstrassData.hasSum_logDeriv}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.logDeriv_of_weierstrass_factorization}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.weierstrass_logDeriv}

# 有限阶条件下的 Hadamard 分解
%%%
tag := "hadamard-factorization-for-finite-order"
file := "hadamard-factorization-for-finite-order"
%%%

把{ref "weierstrass-factorization-theorem"}[Weierstrass 分解]用于阶不超过 $`\rho` 的非零整函数时，还能利用增长条件。Hadamard 定理允许给所有非零零点采用同一阶数 $`p=\lfloor\rho\rfloor`，同时把指数中的整函数取为次数至多 $`p` 的多项式。

例如 $`0\le\rho<1` 时，全部初等因子可以写成 $`1-z/a_i`，其余的无零点因子是常数。

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.hadamard_factorization}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.hadamard_factorization_genus_zero}

# 整函数的阶与增长上界
%%%
tag := "entire-function-order"
file := "entire-function-order"
%%%

{index}[整函数的阶]设 $`f` 为整函数。若对每个 $`\varepsilon>0`，都有常数 $`C_\varepsilon` 使
$$`|f(z)|\le C_\varepsilon \exp\bigl(|z|^{\rho+\varepsilon}\bigr),`
则称 $`f` 的阶不超过 $`\rho`。存在这样的非负实数 $`\rho` 时，称 $`f` 为有限阶整函数，所有这类非负 $`\rho` 的下确界是它的阶。

库中的 $`\operatorname{exactOrder}` 取实数值。使用它讨论实际的增长阶时要先建立有限阶条件。对无限阶函数，可直接证明不存在有限的阶上界。

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.EntireOrderLe}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.HasFiniteOrder}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.exactOrder}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.EntireOrderLe.norm_le}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.entireOrderLe_of_eventually_exp}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.entireOrderLe_of_exp_rpow_le}

# 有限阶整函数的最小阶上界
%%%
tag := "entire-exact-order-bound"
file := "entire-exact-order-bound"
%%%

最小的阶上界依然是阶上界。给定 $`\varepsilon>0`，设下确界为 $`\rho`，先找一个小于 $`\rho+\varepsilon/2` 的已知上界，再把剩余的指数差值用在增长估计中。于是可在指数 $`\rho+\varepsilon` 处得到所需的界。

最小性和单调性合在一起，便把“增长阶不超过 $`u`”和“实际的阶小于等于 $`u`”相互转换。

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.EntireOrderLe.mono}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.EntireOrderLe.hasFiniteOrder}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.exactOrder_nonneg}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.exactOrder_le}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.entireOrderLe_exactOrder}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.entireOrderLe_iff_exactOrder_le}

# 指定指数处的有限型
%%%
tag := "finite-type-at-an-exponent"
file := "finite-type-at-an-exponent"
%%%

{index}[整函数的有限型]在 $`|z|\ge1` 上直接要求
$$`|f(z)|\le \exp(C|z|^\rho),\qquad C\ge0.`
若成立，称 $`f` 在指数 $`\rho` 处为有限型。由于 $`|z|\ge1`，提高指数不会破坏该界。两个因子在同一指数处均为有限型时，乘积只需将指数内的两个常数相加。

当 $`\rho=0` 时，此条件已经要求函数在单位圆盘外有界。一个非常数多项式虽是零阶，却不能满足这个界。

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.EntireFiniteType}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.EntireFiniteType.mono}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.EntireFiniteType.mul}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.EntireFiniteType.entireOrderLe}

# 把任意小的指数损失放进有限型估计
%%%
tag := "finite-type-and-order"
file := "finite-type-and-order"
%%%

非负的 $`\rho` 是阶上界，当且仅当对每一个 $`\varepsilon>0` 都有
$$`|f(z)|\le\exp\bigl(C_\varepsilon|z|^{\rho+\varepsilon}\bigr)\qquad(|z|\ge1).`

如果 $`u` 是严格低于实际阶的非负实数，那么给定任意 $`C\ge0`，总能找到 $`|z|\ge1` 使 $`|f(z)|>\exp(C|z|^u)`。这两条结论都没有假定函数在实际阶处是有限型。

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.EntireOrderLe.finiteType_of_lt}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.entireOrderLe_iff_finiteType_add}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.exists_exp_rpow_lt_norm_of_lt_order}

# 多项式与指数多项式的型
%%%
tag := "polynomial-exponential-growth"
file := "polynomial-exponential-growth"
%%%

对 $`P(z)=\sum_{j=0}^d a_jz^j` 和 $`|z|\ge1`，逐项估计得到 $`|P(z)|\le(\sum |a_j|)|z|^d`。由 $`\log r\le r^\varepsilon/\varepsilon` 可知每个多项式都在任意正指数处为有限型，因而阶为零。

对多项式 $`Q`，利用 $`|e^{Q(z)}|=e^{\Re Q(z)}` 可知 $`P e^Q` 的阶至多为 $`\deg Q`。若 $`\deg Q>0`，该次数处就有有限型估计。

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.polynomial_norm_le_pow}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.entireFiniteType_polynomial}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.entireOrderLe_polynomial}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.exactOrder_polynomial}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.entireFiniteType_exp_polynomial}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.entireOrderLe_polynomial_mul_exp}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.entireFiniteType_polynomial_mul_exp}

# 用大圆上的实部上界识别多项式
%%%
tag := "polynomial-criterion-on-large-circles"
file := "polynomial-criterion-on-large-circles"
%%%

设 $`g` 为整函数，在一列半径趋向无穷的圆周上满足 $`\Re g(z)\le C r^\alpha`。若 $`0\le\alpha<p+1`，那么 $`g` 是次数至多为 $`p` 的多项式。

先将圆周实部上界传入闭圆盘。随后用实部上界控制高阶导数，导数阶数 $`p+1` 大于增长指数，所以半径趋于无穷时上界趋于零。由此可知 $`g^{(p+1)}` 恒为零。

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.re_le_on_closedBall_of_sphere}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.exists_polynomial_of_iteratedDeriv_eq_zero}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.exists_polynomial_of_re_le_rpow}

# 整函数的指数何时为有限阶
%%%
tag := "finite-order-exponential-criterion"
file := "finite-order-exponential-criterion"
%%%

若 $`e^g` 的阶不超过 $`\rho`，可在 $`\rho` 与 $`\lfloor\rho\rfloor+1` 之间选取 $`\alpha`。由有限型估计有 $`\Re g(z)\le C |z|^\alpha`。实部判别给出 $`g` 是次数至多为 $`\lfloor\rho\rfloor` 的多项式。

因此对于整函数 $`g`，$`e^g` 有限阶当且仅当 $`g` 为多项式，此时 $`e^g` 的阶正好是 $`g` 的次数。特别地，$`e^z` 的阶为一，故它本身不是多项式，$`e^{e^z}` 的阶为无穷大。

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.exists_polynomial_of_exp_order}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.exactOrder_exp_polynomial}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.hasFiniteOrder_exp_iff}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.not_hasFiniteOrder_exp_exp}

# 幂代换怎样改变整函数的阶
%%%
tag := "entire-order-power-substitution"
file := "entire-order-power-substitution"
%%%

若 $`n` 是正整数，$`g(z)=f(z^n)`，则
$$`\operatorname{ord}(g)=n\operatorname{ord}(f).`

正向估计用 $`|z^n|=|z|^n`，并将指数损失除以 $`n`。反向估计对每个点 $`w` 任选 $`z` 使 $`z^n=w` 即可。这里预先假设 $`f` 是整函数，选根只用于模长估计。

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.EntireOrderLe.comp_pow}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.entireOrderLe_of_comp_pow}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.exactOrder_comp_pow}

# 从虚轴上的增长确定余弦的阶
%%%
tag := "exact-order-cosine"
file := "exact-order-cosine"
%%%

由余弦的指数表示得到 $`|\cos z|\le e^{|\Im z|}`。沿虚轴又有
$$`|\cos(ir)|=\cosh r=\tfrac12(e^r+e^{-r})\ge \tfrac12 e^r.`

若余弦的阶低于一，取 $`r=|z|`，则 $`|e^z|\le e^{|z|}\le 2|\cos(i|z|)|` 迫使指数函数的阶也低于一。故余弦的阶恰好为一。

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.norm_cos_le_exp_abs_im}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.entireFiniteType_cos}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.exp_le_two_mul_norm_cos_mul_I}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.exactOrder_cos}

# 正弦函数的阶与单零点
%%%
tag := "sine-order-simple-zeros"
file := "sine-order-simple-zeros"
%%%

余弦作实平移可得正弦。平移保持虚部不变，故 $`|\sin z|\le e^{|\Im z|}`，一阶有限型的上界随即成立。反过来，求导不增加整函数的阶，且 $`(\sin z)'=\cos z` 的阶为 $`1`，故正弦的阶也为 $`1`。

正弦在 $`k\pi` 处为零，此时余弦为 $`\pm1`。这给出了包括原点在内每个零点的解析重数。

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.norm_sin_le_exp_abs_im}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.entireFiniteType_sin}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.exactOrder_sin}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.analyticOrderAt_sin_of_zero}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.analyticOrderAt_sin}

# 按重数列出有限个零点
%%%
tag := "finite-zero-polynomial"
file := "finite-zero-polynomial"
%%%

若有限阶整函数的零点集合有限，先把原点的重数记为 $`m`，再把其余各零点按重数排成列表 $`a_1,\ldots,a_N`。构造
$$`P(z)=z^m\prod_{j=1}^N(1-z/a_j).`

列表保留重复项，这样每一个线性因子只贡献一次重数。不妨把空列表的乘积取为一，便能同时处理无零点的整函数。

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.exists_nonzero_zero_list}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.zeroPolynomial}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.eval_zeroPolynomial}

# 有限零点下的两种规范化
%%%
tag := "finite-hadamard-normalizations"
file := "finite-hadamard-normalizations"
%%%

给定去掉原点后按重数列出的全部零点，有限乘积可以直接使用因子 $`1-z/a_j`，也可以使用带有指数修正的 Weierstrass 初等因子。两种写法的差别是指数中加上一个多项式。

当已知阶上界 $`\rho<p+1` 时，两种分解的指数多项式都可取为次数至多 $`p`。

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.hadamard_factorization_of_finite_zeros}

# 有限零点时指数的次数等于阶
%%%
tag := "exact-degree-finite-zero-factorization"
file := "exact-degree-finite-zero-factorization"
%%%

在有限零点时，取没有指数修正的线性因子，将 Hadamard 分解写成 $`f=P e^Q`。若实际阶为 $`\rho`，分解给出 $`\deg Q\le\lfloor\rho\rfloor`。另一方面，由多项式与指数多项式的增长界有 $`\rho\le\deg Q`。因此
$$`\rho=\deg Q.`

这一表述直接用零点集合有限作为假设，并给出含重数的零点列表、多项式和逐点乘积等式。

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.factorization_exactOrder_of_finite_zeros}

# 用阶和型判别无穷多个零点
%%%
tag := "infinite-zeros-by-order-and-type"
file := "infinite-zeros-by-order-and-type"
%%%

若有限阶整函数只有有限个零点，指数中的多项式次数就是它的阶。因此零阶时指数因子是常数，函数本身是多项式。若阶不是整数，则必有无穷多个互异零点。

当阶是正整数时，仍可检查是否为有限型。若 $`\rho` 为实际阶且不存在常数 $`C` 使 $`|f(z)|\le e^{C|z|^\rho}` 对所有 $`|z|\ge1` 成立，那么 $`f` 也必有无穷多个互异零点。这里正阶的假设很重要，零阶多项式本身就可能无界。

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.exists_polynomial_mul_exp_of_finite_zeros}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.polynomial_of_order_zero_finite_zeros}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.infinite_zeros_of_nonintegral_order}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.finiteType_of_finite_zeros}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.infinite_zeros_of_not_finiteType}

# 用幂级数定义平方根的余弦
%%%
tag := "entire-cosine-of-square-root"
file := "entire-cosine-of-square-root"
%%%

直接从幂级数出发定义
$$`F(z)=\sum_{n=0}^{\infty}\frac{(-1)^n z^n}{(2n)!}.`

代入 $`z=w^2` 就得到 $`F(w^2)=\cos w`。两种平方根给出同一个值，因而 $`F(z)` 可以写成 $`\cos\sqrt z`。在任意有界圆盘上，各项由半径处的绝对值级数控制，故 $`F` 在复平面上处处全纯。

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.cosSquareRoot}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.hasSum_cosSquareRoot_sq}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.cosSquareRoot_sq}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.hasSum_cosSquareRoot}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.differentiable_cosSquareRoot}

# 一个阶为二分之一的整函数
%%%
tag := "cosine-square-root-half-order"
file := "cosine-square-root-half-order"
%%%

由 $`F(z^2)=\cos z` 和余弦的阶为一，先用幂代换的反向估计得到 $`F` 的阶不超过 $`1/2`，再应用精确阶的代换公式得到
$$`2\operatorname{ord}(F)=\operatorname{ord}(\cos)=1.`

因为 $`1/2` 不是整数，有限零点判别立即说明 $`F` 有无穷多个互异零点。这个推论只用到了增长阶。

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.entireOrderLe_cosSquareRoot}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.exactOrder_cosSquareRoot}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.infinite_zeros_cosSquareRoot}

# 从有限型控制闭盘零点数
%%%
tag := "finite-type-zero-count"
file := "finite-type-zero-count"
%%%

记 $`n_f(c,r)` 为闭圆盘内按重数计的零点数。设非零整函数 $`f` 在非负指数 $`\rho` 处为有限型。固定一个非零值点 $`d`，把{ref "shifted-jensen-zero-count"}[换中心计数界]的半径取为
$$`s=(1+|c-d|+|d|)r,\qquad R=2s.`

当 $`r\ge1` 时，外圆上的点都满足 $`1\le |z|\le3s`。代入有限型估计并利用分母 $`\log2`，得到 $`n_f(c,r)\le K r^\rho`。常数可以依赖于函数和固定的圆心。

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.zeroCount_le_of_exp_bound}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.EntireFiniteType.zeroCount_le}

# 有限阶整函数的零点计数指数
%%%
tag := "finite-order-zero-count"
file := "finite-order-zero-count"
%%%

若只知整函数的阶不超过 $`\rho`，对任意 $`\varepsilon>0` 都有 $`\rho+\varepsilon` 处的有限型估计。于是
$$`n_f(c,r)\ll_{f,c,\varepsilon}r^{\rho+\varepsilon}\qquad(r\ge1).`

可以直接取 $`\rho` 为实际阶。若要去掉 $`\varepsilon`，前一条估计给出了一个充分条件。

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.EntireOrderLe.zeroCount_le}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.HasFiniteOrder.zeroCount_le}

# 复数序列的收敛指数
%%%
tag := "convergence-exponent-of-a-sequence"
file := "convergence-exponent-of-a-sequence"
%%%

{index}[收敛指数]给定非零复数序列 $`a_n`。若存在 $`s>0` 使 $`\sum_n|a_n|^{-s}` 收敛，称序列有有限收敛指数，记所有可用指数的下确界为 $`\beta`。收敛首先迫使 $`|a_n|\to\infty`，所以对更大的指数可以直接比较尾项。

每个 $`s>\beta` 都给出收敛级数。临界值 $`s=\beta` 要单独判断。使用实数值的收敛指数时应先验证有限性，以免与没有任何可用指数的情形混淆。

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.HasFiniteConvergenceExponent}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.convergenceExponent}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.convergenceExponent_nonneg}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.convergenceExponent_le}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.tendsto_norm_atTop_of_summable}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.summable_norm_rpow_neg_of_le}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.summable_norm_rpow_neg_of_convergenceExponent_lt}

# 由幂增长和几何增长求收敛指数
%%%
tag := "power-geometric-exponents"
file := "power-geometric-exponents"
%%%

求收敛指数 $`\beta`，只需在分界点两侧分别证明收敛与发散。临界点本身是否收敛，不影响这个下确界。

若 $`|a_n|=(n+1)^r` 且 $`r>0`，则 $`\sum |a_n|^{-\sigma}` 是一个 $`p` 级数，收敛条件为 $`r\sigma>1`，所以 $`\beta=1/r`。若 $`|a_n|=r^n` 且 $`r>1`，则每个 $`\sigma>0` 都给出收敛的几何级数，故 $`\beta=0`。两种计算均允许各项有任意辐角。

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.convergenceExponent_eq_of_threshold}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.summable_norm_rpow_neg_iff_of_power}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.convergenceExponent_of_power}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.summable_norm_rpow_neg_of_geometric}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.convergenceExponent_of_geometric}

# 幂与对数相乘的级数判别
%%%
tag := "power-logarithm-series-test"
file := "power-logarithm-series-test"
%%%

{index}[柯西凝聚判别法]对任意实数 $`p,q`，判别式为

$$`\sum_{n\ge 2}\frac{1}{n^p(\log n)^q}<\infty
\quad\Longleftrightarrow\quad p>1\ \text{或}\ (p=1\ \text{且}\ q>1).`

当 $`p\ne 1` 时，任意固定次幂的对数都比 $`n^\varepsilon` 增长慢。临界点 $`p=1` 处，若 $`q\ge 0`，凝聚到 $`n=2^k` 后得到 $`(k\log 2)^{-q}`，恰在 $`q>1` 时收敛。若 $`q<0`，尾项至少与调和级数一样大。

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.summable_power_log_iff}

# 对数修正与无穷收敛指数
%%%
tag := "logarithmic-exponent-examples"
file := "logarithmic-exponent-examples"
%%%

从 $`m=n+2` 开始编号，避开 $`\log 1=0`。对 $`|a_n|=m^r(\log m)^s`，只要 $`r>0`，收敛指数仍是 $`1/r`。恰在临界指数处，对数项决定敛散性，条件是 $`s>r`。

若只剩 $`(\log m)^s`，任意正的逆幂级数都发散。形式化中用“不具有有限收敛指数”表示 $`\beta=+\infty`，避免对空集取实数下确界。

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.summable_norm_rpow_neg_iff_of_power_log}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.convergenceExponent_of_power_log}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.not_hasFiniteConvergenceExponent_of_log}

# 非零零点的收敛指数不超过阶
%%%
tag := "zero-exponent-versus-order"
file := "zero-exponent-versus-order"
%%%

将非零零点按重数列成序列 $`a_n`，即每个非零复数出现的次数等于该点的解析阶。每个有界圆盘内只允许有限多个下标。若原点的零点重数为 $`m`，先从 $`f` 中除掉 $`z^m`，并在原点作可去延拓。新函数的阶不增，非零零点的重数保持不变。

用半径 $`2^j` 将零点分组，配合零点计数界，便得到对所有 $`s>\rho` 都有 $`\sum_n|a_n|^{-s}<\infty`，所以 $`\beta\le\rho`。

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.EnumeratesNonzeroZeros}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.EnumeratesNonzeroZeros.summable}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.EnumeratesNonzeroZeros.finiteExponent}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.EnumeratesNonzeroZeros.exponent_le_order}

# 典型乘积的最小亏格
%%%
tag := "least-canonical-genus"
file := "least-canonical-genus"
%%%

{index}[典型乘积的亏格]对收敛指数有限的非零序列，取满足
$$`\sum_n |a_n|^{-(p+1)}<\infty`
的最小非负整数 $`p`。这就是构造典型乘积时所需的最小亏格。

因为 $`p+1` 可用，所以 $`\beta\le p+1`。若有 $`\beta<p`，则 $`p>0` 且 $`p` 本身就是可用指数，亏格还能降低一级，矛盾。因此 $`p\le\beta\le p+1`。

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.canonicalGenus}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.canonicalGenus_le}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.summable_canonicalGenus}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.canonicalGenus_le_iff}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.convergenceExponent_mem_genus_Icc}

# 收敛指数为整数时怎样选亏格
%%%
tag := "genus-at-integral-exponent"
file := "genus-at-integral-exponent"
%%%

当 $`\beta=0` 时亏格为零。若 $`\beta` 不是整数，则 $`p=\lfloor\beta\rfloor`。唯一需要检验临界级数的是 $`\beta=k+1` 为正整数的情形。

* 若 $`\sum |a_n|^{-\beta}` 收敛，已经可以取 $`p=k`。
* 若该级数发散，必须取 $`p=k+1`。

因此直接用 $`\lfloor\beta\rfloor` 虽能保证乘积收敛，却可能多加一项指数修正。

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.canonicalGenus_eq_floor_of_lt}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.canonicalGenus_eq_floor_of_nonintegral}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.canonicalGenus_eq_zero}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.canonicalGenus_at_integer}

# 同为收敛指数一的两种亏格
%%%
tag := "logarithmic-genus-example"
file := "logarithmic-genus-example"
%%%

对 $`m=n+2`，考虑 $`|a_n|=m(\log m)^s`。这些序列的收敛指数全为 $`1`，因而只需判断是否能用亏格零。所需的临界级数正是 $`\sum 1/(m(\log m)^s)`。

取 $`s=2`，临界级数收敛，亏格为 $`0`。取 $`s=0` 或 $`s=1`，临界级数发散，必须升到亏格 $`1`。

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.canonicalGenus_eq_zero_iff_of_log_weight}

# 正弦的非零零点序列
%%%
tag := "sine-zero-enumeration"
file := "sine-zero-enumeration"
%%%

依次列出 $`\pi,-\pi,2\pi,-2\pi,\ldots`。每个非零的整数倍恰好出现一次，与解析重数相符。给定半径内只出现有限项，原点留给分解式的首因子 $`z`。

将逆幂级数按奇偶下标拆开，两份都是 $`\pi^{-\sigma}\sum_{m\ge1}m^{-\sigma}`。收敛指数为 $`1`，临界级数发散，所以逐点取初等因子时最小亏格为 $`1`。

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.sineZero}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.sineZero_pair}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.sineZero_injective}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.summable_sineZero_iff}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.sineZero_enumerates}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.convergenceExponent_sineZero}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.canonicalGenus_sineZero}

# 固定亏格的典型乘积
%%%
tag := "fixed-genus-canonical-product"
file := "fixed-genus-canonical-product"
%%%

对每个零点都使用同一初等因子 $`E_p`，得到
$$`G_p(z)=\prod_n E_p(z/a_n).`

当 $`p+1` 次逆幂级数收敛时，乘积在每个圆盘内局部一致收敛，定义整函数，且 $`G_p(0)=1`。它的零点恰好是序列中的点。把初等因子的指数界相乘，可以进一步控制乘积的增长。

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.canonicalProduct}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.canonicalProduct_at_zero}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.hasProdLocallyUniformlyOn_canonicalProduct}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.differentiable_canonicalProduct}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.canonicalProduct_eq_zero_iff}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.norm_canonicalProduct_le_exp}

# 相反的初等因子怎样配对
%%%
tag := "opposite-primary-factors"
file := "opposite-primary-factors"
%%%

两个指数修正项相加时，奇次项抵消。偶次项 $`k=2j` 留下 $`2z^{2j}/(2j)=(z^2)^j/j`，于是

$$`E_p(z)E_p(-z)=E_{\lfloor p/2\rfloor}(z^2).`

对亏格 $`1`，右端退化为 $`1-z^2`。配对解释了为什么正弦乘积中的每个二次因子可以省去指数修正。

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.weierstrassPrimaryFactor_mul_neg}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.hasProd_paired_canonicalProduct}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.canonicalProduct_mul_neg}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.hasProd_quadraticFactors}

# 交替列出对称零点的典型乘积
%%%
tag := "canonical-product-opposite-pairs"
file := "canonical-product-opposite-pairs"
%%%

若 $`a_{2n+1}=-a_{2n}`，把偶下标和奇下标拆为两个收敛的典型乘积，再逐对相乘。这样整列零点对应的乘积就等于在 $`z^2` 处计算、以 $`a_{2n}^2` 为零点的低亏格乘积。

这个等式同时给出偶性。证明先对两个子列分别验证可乘性，所以在某个因子恰好为零的位置也成立。

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.canonicalProduct_of_opposite_pairs}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.canonicalProduct_even_of_opposite_pairs}

# 最小亏格典型乘积的精确阶
%%%
tag := "minimal-product-exact-order"
file := "minimal-product-exact-order"
%%%

给定非零序列和有限收敛指数 $`\beta`，由逆幂级数收敛可知每个圆盘中只有有限多个下标。取最小亏格 $`p` 构造典型乘积 $`G_p`。乘积的模界给出阶不超过 $`\beta`。反过来，乘积保留所有零点和重数，所以它的阶不能低于这些零点的收敛指数。故
$$`\operatorname{ord}(G_p)=\beta.`

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.finite_norm_le_of_convergenceExponent}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.exactOrder_canonicalProduct_minimal}

# 临界级数收敛与典型乘积的型
%%%
tag := "canonical-product-critical-type"
file := "canonical-product-critical-type"
%%%

对无限序列，若临界级数 $`\sum_n|a_n|^{-\beta}` 收敛，就必有 $`\beta>0`，因为指数为零时各项均为一。此时可直接在指数 $`\beta` 处应用乘积估计，得到
$$`|G_p(z)|\le\exp(C |z|^\beta).`

因此若最小亏格的典型乘积在实际阶处不满足有限型界，临界级数一定发散。

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.convergenceExponent_pos_of_summable}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.entireFiniteType_canonicalProduct_of_summable}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.not_summable_of_not_finiteType_canonicalProduct}

# 提高一级亏格时的指数修正
%%%
tag := "canonical-genus-one-step"
file := "canonical-genus-one-step"
%%%

设亏格 $`p` 已可用，令 $`k=p+1`。初等因子满足 $`E_{p+1}(w)=E_p(w)e^{w^k/k}`。因为 $`\sum|a_n|^{-k}` 收敛，所有新增的指数项可以绝对求和。令
$$`c_k=\frac1k\sum_n a_n^{-k},`
则 $`G_{p+1}(z)=G_p(z)e^{c_k z^k}`。式中没有除以 $`G_p`，所以在零点上同样有效。

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.genusShiftCoeff}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.weierstrassPrimaryFactor_succ}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.hasSum_genusShift}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.canonicalProduct_succ}

# 任意两种亏格之间的修正多项式
%%%
tag := "canonical-genus-correction"
file := "canonical-genus-correction"
%%%

若 $`p\le q` 且亏格 $`p` 已满足收敛条件，从 $`p` 逐级增加到 $`q`，便得
$$`G_q(z)=G_p(z)\exp\!\left(\sum_{k=p+1}^{q}c_kz^k\right).`

修正多项式的次数至多为 $`q`。当 $`q=p` 时和为空，这个公式仍成立。

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.genusShiftPolynomial}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.natDegree_genusShiftPolynomial}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.canonicalProduct_change_genus}

# 最小亏格形式的 Hadamard 分解
%%%
tag := "minimal-genus-hadamard"
file := "minimal-genus-hadamard"
%%%

设非零整函数的阶为 $`\rho<\infty`，原点重数为 $`m`。把其余的零点按重数列成序列，设收敛指数为 $`\beta`，最小亏格为 $`p`。先用同一亏格 $`q=\lfloor\rho\rfloor` 分解。由 $`p\le\beta\le\rho` 可知 $`p\le q`。将两种亏格间的修正多项式并入原来的指数，得到
$$`f(z)=z^m e^{Q(z)}G_p(z),\qquad\deg Q\le\lfloor\rho\rfloor.`

典型乘积的阶为 $`\beta`。乘积的增长上界与次数上界合起来给出精确关系 $`\rho=\max(\deg Q,\beta)`。

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.EnumeratesNonzeroZeros.minimal_factorization}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.EnumeratesNonzeroZeros.order_eq_max}

# 零点序列何时决定整函数的阶
%%%
tag := "order-realized-by-zero-exponent"
file := "order-realized-by-zero-exponent"
%%%

在最小亏格分解中，$`\deg Q` 是整数。若函数的阶 $`\rho` 不是整数，等式 $`\rho=\max(\deg Q,\beta)` 迫使 $`\beta=\rho`。

若 $`\beta<\rho`，则 $`\rho=\deg Q` 是正整数。此时乘上指数多项式提高了增长阶，同时保留了典型乘积的非零零点和全部重数。

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.EnumeratesNonzeroZeros.exponent_eq_order_of_nonintegral}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.EnumeratesNonzeroZeros.degree_eq_order_of_lt}

# 从整函数的型推出临界级数发散
%%%
tag := "hadamard-type-critical-divergence"
file := "hadamard-type-critical-divergence"
%%%

设 $`\rho>0`。若非零零点满足 $`\sum_n|a_n|^{-\rho}<\infty`，则整函数在 $`\rho` 处为有限型。事实上，$`\beta<\rho` 时可直接提高典型乘积的指数，$`\beta=\rho` 时使用临界级数收敛。原点的幂因子与指数多项式也都有相应的有限型界。

取逆否命题可知，若在实际阶处不存在有限型界，必同时有 $`\beta=\rho` 和 $`\sum_n |a_n|^{-\beta}=\infty`。

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.EnumeratesNonzeroZeros.finiteType_of_summable}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.EnumeratesNonzeroZeros.finiteType_of_lt}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.EnumeratesNonzeroZeros.of_not_finiteType}

# 由奇性确定 Hadamard 分解中的指数因子
%%%
tag := "odd-hadamard-normalization"
file := "odd-hadamard-normalization"
%%%

设 $`f` 是阶不超过 $`1` 的奇整函数，在原点有单零点。若非零零点的最小亏格乘积 $`g` 为偶函数，Hadamard 分解先给出

$$`f(z)=z e^{az+b}g(z),\qquad g(0)=1.`

在原点求导得到 $`e^b=f'(0)`。再由奇性得到 $`e^{az+b}g(z)=e^{-az+b}g(z)`。两边在原点的导数相等，含 $`g'(0)` 的项消去，剩下 $`2ae^b=0`，所以 $`a=0`。这个论证无需为常数 $`f'(0)` 选取对数分支。

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.odd_linear_exponential_factor}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.EnumeratesNonzeroZeros.odd_factorization}

# 一阶奇整函数的二次乘积
%%%
tag := "odd-entire-quadratic-product"
file := "odd-entire-quadratic-product"
%%%

设非零零点按相反数依次配对，计入重数。阶不超过 $`1` 时，最小亏格只能是 $`0` 或 $`1`。对这两种亏格，配对后都得到亏格为零的因子。若 $`f` 为奇整函数且 $`f'(0)\ne0`，则

$$`f(z)=zf'(0)\prod_{n\ge0}\left(1-\frac{z^2}{a_{2n}^2}\right).`

首因子记录原点的单零点。每一对相反零点只贡献一个二次因子。

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.EnumeratesNonzeroZeros.odd_quadratic_product}

# 由 Hadamard 分解推出正弦乘积
%%%
tag := "sine-product-by-hadamard"
file := "sine-product-by-hadamard"
%%%

正弦是奇函数，阶为 $`1`，且 $`\sin'(0)=1`。将非零零点依次排成 $`m\pi,-m\pi`，指数因子由归一化条件确定为 $`1`。因此

$$`\sin z=z\prod_{m=1}^{\infty}\left(1-\frac{z^2}{m^2\pi^2}\right).`

形式化给出配对前和配对后的两个等式。推导全程保留首因子 $`z`，原点和其他整数倍的 $`\pi` 都包含在结论内。

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.sin_eq_mul_canonicalProduct}

{docstring AnalyticNumberTheory.AnalyticTools.EntireFunctions.sin_eq_tprod_of_hadamard}

# 有限乘积的零点重数
%%%
tag := "finite-product-zero-orders"
file := "finite-product-zero-orders"
%%%

在同一点考察有限个解析函数时，乘积的零点阶数等于各因子阶数之和。若每个在该点消失的因子都有单零点，乘积的重数便等于消失因子的个数。这个计数也包含多个不同因子在同一点同时消失的情形。

{docstring analyticOrderAt_finset_prod}

{docstring analyticOrderAt_finset_prod_simple}
