import AnalyticNumberTheory.AnalyticTools.EntireFunctions.HadamardFactorization
import AnalyticNumberTheory.AnalyticTools.EntireFunctions.FiniteProductOrders
import AnalyticNumberTheory.AnalyticTools.EntireFunctions.WeierstrassData
import AnalyticNumberTheory.AnalyticTools.EntireFunctions.WeierstrassProduct
import AnalyticNumberTheory.AnalyticTools.EntireFunctions.WeierstrassMultiplicity
import AnalyticNumberTheory.AnalyticTools.EntireFunctions.EntireZeroFamily
import AnalyticNumberTheory.AnalyticTools.EntireFunctions.WeierstrassFactorization
import AnalyticNumberTheory.AnalyticTools.EntireFunctions.WeierstrassLogDerivative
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

# 有限乘积的零点重数
%%%
tag := "finite-product-zero-orders"
file := "finite-product-zero-orders"
%%%

在同一点考察有限个解析函数时，乘积的零点阶数等于各因子阶数之和。若每个在该点消失的因子都有单零点，乘积的重数便等于消失因子的个数。这个计数也包含多个不同因子在同一点同时消失的情形。

{docstring analyticOrderAt_finset_prod}

{docstring analyticOrderAt_finset_prod_simple}
