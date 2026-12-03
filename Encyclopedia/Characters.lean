import AnalyticNumberTheory.DirichletLFunctions.CoprimeCharacterFactors
import AnalyticNumberTheory.DirichletLFunctions.PrimePowerCharacterFactors
import AnalyticNumberTheory.DirichletLFunctions.PrimePowerPrimitivity
import AnalyticNumberTheory.DirichletLFunctions.RealPrimePowerCharacters
import AnalyticNumberTheory.DirichletLFunctions.PrimitiveRootRepresentatives
import AnalyticNumberTheory.DirichletLFunctions.PrimitiveRootCharacterSums
import AnalyticNumberTheory.DirichletLFunctions.PrimitiveRootIndicator
import AnalyticNumberTheory.DirichletLFunctions.RealPrimitiveConductors
import AnalyticNumberTheory.DirichletLFunctions.CoprimeGaussSums
import AnalyticNumberTheory.DirichletLFunctions.GaussSumPrimitivity
import AnalyticNumberTheory.DirichletLFunctions.GaussFrequencyReduction
import AnalyticNumberTheory.DirichletLFunctions.GaussSumCorrelations
import AnalyticNumberTheory.DirichletLFunctions.CharacterPrefixSpectrum
import AnalyticNumberTheory.DirichletLFunctions.CharacterSumLowerBound
import AnalyticNumberTheory.DirichletLFunctions.CharacterStepMean
import AnalyticNumberTheory.DirichletLFunctions.CharacterStepParity
import AnalyticNumberTheory.DirichletLFunctions.CharacterStepFourier
import AnalyticNumberTheory.DirichletLFunctions.CharacterStepMidpoint
import AnalyticNumberTheory.DirichletLFunctions.CharacterFourierHarmonics
import AnalyticNumberTheory.DirichletLFunctions.CharacterFourierInversion
import AnalyticNumberTheory.DirichletLFunctions.CharacterTrigonometricSeries
import AnalyticNumberTheory.DirichletLFunctions.CharacterFourierMeshError
import AnalyticNumberTheory.DirichletLFunctions.CharacterFourierNonuniformity
import AnalyticNumberTheory.DirichletLFunctions.TriangularCharacterSums
import AnalyticNumberTheory.DirichletLFunctions.TriangularModFour
import AnalyticNumberTheory.DirichletLFunctions.EvenTriangularBound
import AnalyticNumberTheory.DirichletLFunctions.TriangularInterpolation
import AnalyticNumberTheory.DirichletLFunctions.InducedMobius
import AnalyticNumberTheory.DirichletLFunctions.TriangularInduction
import AnalyticNumberTheory.DirichletLFunctions.EvenTriangularInduction
import AnalyticNumberTheory.DirichletLFunctions.CharacterConvolutionEnergy
import AnalyticNumberTheory.DirichletLFunctions.CenteredCharacterEnergy
import AnalyticNumberTheory.DirichletLFunctions.CenteredTriangularBounds
import AnalyticNumberTheory.DirichletLFunctions.CharacterPrefixVariance
import AnalyticNumberTheory.DirichletLFunctions.CharacterPeriods
import AnalyticNumberTheory.DirichletLFunctions.JacobiCharacters
import AnalyticNumberTheory.DirichletLFunctions.PeriodicMultiplicativeFunctions
import AnalyticNumberTheory.DirichletLFunctions.ConductorCongruences
import AnalyticNumberTheory.DirichletLFunctions.OddRealCharacters
import AnalyticNumberTheory.DirichletLFunctions.RealCharacterCounts
import AnalyticNumberTheory.DirichletLFunctions.RootCharacterConvolution
import AnalyticNumberTheory.DirichletLFunctions.CoprimeDivisorCharacter
import AnalyticNumberTheory.DirichletLFunctions.PrincipalSummatoryDensity
import AnalyticNumberTheory.DirichletLFunctions.CoprimeDivisorMean
import AnalyticNumberTheory.DirichletLFunctions.CharacterHalfIntervals
import AnalyticNumberTheory.DirichletLFunctions.LegendreFirstMoment
import AnalyticNumberTheory.DirichletLFunctions.QuadraticResidueExcess
import AnalyticNumberTheory.DirichletLFunctions.RootCharacterMean
import AnalyticNumberTheory.DirichletLFunctions.PrimitiveOrthogonality
import AnalyticNumberTheory.DirichletLFunctions.InducingOrthogonality
import AnalyticNumberTheory.DirichletLFunctions.InducingParseval
import AnalyticNumberTheory.DirichletLFunctions.InducingCorrelation
import AnalyticNumberTheory.DirichletLFunctions.CharacterSums
import AnalyticNumberTheory.DirichletLFunctions.OddCharacterSums
import AnalyticNumberTheory.DirichletLFunctions.LeastQuadraticNonresidue
import AnalyticNumberTheory.DirichletLFunctions.QuadraticResidueCounts
import AnalyticNumberTheory.DirichletLFunctions.NonresiduePrimeDivisors
import AnalyticNumberTheory.DirichletLFunctions.NonresidueCutoffs
import AnalyticNumberTheory.DirichletLFunctions.VinogradovNonresidue
import AnalyticNumberTheory.DirichletLFunctions.PolyaDerivativeTruncation
import AnalyticNumberTheory.DirichletLFunctions.CriticalLogPerron
import AnalyticNumberTheory.DirichletLFunctions.InducingCharacterRecovery
import AnalyticNumberTheory.DirichletLFunctions.IntervalPolynomialConvolution
import VersoManual

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open AnalyticNumberTheory.DirichletLFunctions

#doc (Manual) "Dirichlet 特征与区间和" =>
%%%
tag := "character-sums"
file := "character-sums"
%%%

{index}[Pólya–Vinogradov 不等式]设 $`\chi` 是模 $`q\ge 2` 的非主特征。一个完整周期的特征和为零。若只求区间 $`a<n\le b` 上的和，取绝对值后逐项相加给出长度界，而 Fourier 展开给出与区间长度无关的估计

$$`\left|\sum_{a<n\le b}\chi(n)\right|\le 4\sqrt q\log q.`

{docstring polya_vinogradov_Ioc}

这里允许 $`\chi` 由较小模数的特征诱导。排除主特征是必要的：对主特征，每个完整周期的贡献等于 $`\varphi(q)`。

# 互素模数上的 Dirichlet 特征
%%%
tag := "coprime-character-factors"
file := "coprime-character-factors"
%%%

{index}[Dirichlet 特征的局部分解]模 $`q` 的 Dirichlet 特征是在单位群 $`(\mathbb Z/q\mathbb Z)^\times` 上取值于复数单位圆的群同态，并在非单位剩余类上取零。对所有特征求和能检出同余关系
$$`\sum_{\chi\bmod q}\chi(a)\overline{\chi(b)}
=\begin{cases}\varphi(q),&a=b\in(\mathbb Z/q\mathbb Z)^\times,\\0,&\text{其余情形}.\end{cases}`

{docstring sum_chars_mul_conj_eq_general}

取互素的正整数 $`m,n`。模 $`m` 的特征 $`\chi` 和模 $`n` 的特征 $`\psi` 决定模 $`mn` 的特征，其在每个整数 $`a` 上的值为 $`\chi(a)\psi(a)`。每个模 $`mn` 的特征都由唯一的一对局部特征得到。两侧的群乘法相容。

{docstring characterProduct_int}

{docstring coprimeCharacterEquiv}

{docstring existsUnique_coprime_character_factors}

{index}[特征乘积的导子]特征的导子是它能从中诱导出来的最小正模数。设两个特征已提升到同一模数，导子分别为 $`f,g`，乘积的导子为 $`c`。一般有 $`c\mid\operatorname{lcm}(f,g)`。把乘积再乘第二个特征的逆，得 $`f\mid cg`，同理 $`g\mid cf`。所以 $`(f,g)=1` 时有 $`c=fg`。

{docstring conductor_mul_of_coprime}

特别地，模 $`mn` 的乘积特征的导子是两个局部导子的乘积。一个特征称为本原特征，当且仅当导子等于模数。因而在互素分解下，整体本原等价于每个局部因子本原。模 $`1` 的唯一特征也满足这一陈述。

{docstring conductor_characterProduct}

{docstring isPrimitive_characterProduct_iff}

# 特征的素数幂分解
%%%
tag := "prime-power-character-factors"
file := "prime-power-character-factors"
%%%

{index}[Dirichlet 特征的素数幂分解]设 $`q=\prod_{p\mid q}p^{v_p(q)}`。每个模 $`q` 的复 Dirichlet 特征 $`\chi` 唯一对应一族特征 $`\chi_p`，其中 $`\chi_p` 的模数是 $`p^{v_p(q)}`。这个对应是群同构，在任意整数 $`a` 上都有
$$`\chi(a)=\prod_{p\mid q}\chi_p(a).`
若 $`p` 同时整除 $`q` 和 $`a`，相应的局部因子为零。模 $`1` 的特征对应空族，因而在每个整数上都取值 $`1`。

{docstring primePowerCharacterEquiv}

{docstring eq_prod_primePower_character_values}

每个局部特征的导子是相应素数的幂。由{ref "coprime-character-factors"}[互素导子的乘法公式]，
$$`f(\chi)=\prod_{p\mid q} f(\chi_p).`
因此 $`\chi` 本原当且仅当每个 $`\chi_p` 都本原。例如，模 $`12` 的特征由模 $`4` 和模 $`3` 的各一个特征决定。在这两个模数上，分别都有一个主特征和一个非主本原特征，故四种组合的导子为 $`1,3,4,12`。

{docstring conductor_eq_prod_primePower_conductors}

{docstring isPrimitive_iff_primePower_components}

同一证明适用于任意有限族两两互素的正模数。若把局部特征都提升到任一公共倍数，再相乘，所得乘积的导子仍为局部导子的乘积。

{docstring localCharacterEquiv}

{docstring conductor_finset_prod_of_pairwise}

# 由单位上的同余判别导子
%%%
tag := "conductor-congruences"
file := "conductor-congruences"
%%%

{index}[特征导子的同余判据]设 $`\chi` 是模 $`q` 的特征，导子为 $`f`。在与 $`q` 互素的整数上，$`\chi(a)` 仅由 $`a\bmod d` 决定，当且仅当 $`f\mid d`。只检验与 $`1` 同余的整数就够了。这里 $`d` 可以是任意正整数。

{docstring character_eq_of_unit_modEq}

{docstring conductor_dvd_iff_one_on_congruent_units}

{docstring conductor_dvd_iff_congruent_units}

设 $`g=(q,d)`。若单位 $`u\bmod q` 满足 $`u\equiv1\pmod g`，广义中国剩余定理给出一个整数 $`a`，同时满足 $`a\equiv u\pmod q` 和 $`a\equiv1\pmod d`。检验条件给出 $`\chi(u)=1`。因此特征能降到模 $`g`，这证明了 $`f\mid g\mid d`。例如模 $`12` 中由模 $`3` 的非主特征诱导的特征，在模 $`5` 的剩余类 $`1` 中取两个不同的值。整数 $`1` 和 $`11` 都与 $`12` 互素，而两者的特征值分别为 $`1` 和 $`-1`。

{docstring factorsThrough_iff_one_on_congruent_units}

{docstring not_isPrimitive_iff_smaller_unit_modulus}

若只想判定本原性，每个素因子 $`p\mid q` 只需检验模 $`q/p` 的剩余类 $`1`。当且仅当对每个这样的 $`p` 都存在 $`a\equiv1\pmod{q/p}`、$`(a,q)=1` 且 $`\chi(a)\ne1`，特征 $`\chi` 本原。若导子是 $`q` 的真因子，从 $`q/f` 取一个素因子就会在检验中发现它。

{docstring isPrimitive_iff_exists_nontrivial_on_prime_quotients}

# 在给定模数上恢复诱导特征
%%%
tag := "recovering-a-character-at-a-fixed-level"
file := "recovering-a-character-at-a-fixed-level"
%%%

设本原特征 $`\eta` 的导子为 $`d\mid q`。将它提升到模 $`q` 后，就恢复了给定诱导对 $`(d,\eta)` 所对应的特征。因此在同一模数上，两个不同特征的诱导对不同。这个唯一性同时用于例外零点和圆法中的特征展开。

{docstring AnalyticNumberTheory.DirichletLFunctions.recover_character_of_inducing_pair}

{docstring AnalyticNumberTheory.DirichletLFunctions.inducingPair_injective}

# 本原特征的正交关系
%%%
tag := "primitive-character-orthogonality"
file := "primitive-character-orthogonality"
%%%

{index}[本原特征的正交关系]固定模数 $`q`，令 $`C_q(a,b)` 为只对本原特征求和的 $`\sum_\chi \chi(a)\overline{\chi(b)}`。若 $`a,b` 均与 $`q` 互素，把全部模 $`q` 的特征按导子分组，可得 $`\sum_{d\mid q}C_d(a,b)`。由完整的特征正交关系，这个和在 $`a\equiv b\pmod q` 时为 $`\varphi(q)`，其余为零。

{docstring primitiveCharacterCorrelation}

{docstring sum_divisors_primitiveCharacterCorrelation}

对模数作 Möbius 反演，记 $`g=(q,|b-a|)`，得到
$$` C_q(a,b)=\sum_{d\mid g}\mu(q/d)\varphi(d).`
若任一自变量与 $`q` 不互素，则原和逐项为零。由 $`|\mu|\le1` 和 $`\sum_{d\mid g}\varphi(d)=g`，总有 $`|C_q(a,b)|\le g`。当 $`g=1` 且两者皆为单位时，公式只剩 $`\mu(q)`。例如模 $`5` 的三个本原特征在 $`a=b=1` 时给出 $`3`，而在 $`(a,b)=(1,2)` 时相关和为 $`-1`。

{docstring primitiveCharacterCorrelation_eq_sum}

{docstring primitiveCharacterCorrelation_eq_zero_of_nonunit}

{docstring norm_primitiveCharacterCorrelation_le}

{docstring primitiveCharacterCorrelation_of_coprime_sub}

若再指定 $`\chi(-1)=s`，其中 $`s=\pm1`，可用 $`(1+s\chi(-1))/2` 筛选相应的奇偶性，所得相关和为 $`(C_q(a,b)+sC_q(-a,b))/2`。

{docstring primitiveCharacterCorrelation_parity}

# 原模数上本原诱导特征的正交性
%%%
tag := "inducing-character-orthogonality"
file := "inducing-character-orthogonality"
%%%

给定模 $`q` 的特征 $`\chi`，记其导子为 $`d`，诱导它的本原特征为 $`\chi^*`。对每个 $`a\in\mathbb Z/q\mathbb Z`，先把 $`a` 映到模 $`d`，再取 $`I_\chi(a)=\chi^*(a\bmod d)`。例如模 $`6` 的主特征导子为一，它的本原诱导特征在 $`2` 处取值一。

{docstring inducingValue}

{docstring inducingValue_natCast}

对每个模 $`q` 的单位 $`u`，有 $`I_\chi(ua)=\chi(u)I_\chi(a)`。若 $`\chi\ne\psi`，可取单位使 $`\chi(u)\ne\psi(u)`。乘以 $`u` 只重排一整套剩余类，所以 $`\sum_a I_\chi(a)\overline{I_\psi(a)}=0`。

{docstring inducingValue_unit_mul}

{docstring sum_inducingValue_mul_conj_of_ne}

当两特征相同时，每个模 $`d` 的单位在模 $`q` 的完整周期内出现 $`q/d` 次。于是 $`\sum_a|I_\chi(a)|^2=(q/d)\varphi(d)`。

{docstring sum_inducingValue_mul_conj_self}

# 本原诱导特征线性组合的均方
%%%
tag := "inducing-character-parseval"
file := "inducing-character-parseval"
%%%

把模 $`q` 的各个特征配上复系数 $`b_\chi`。展开平方后，由{ref "inducing-character-orthogonality"}[完整周期上的正交关系]，两个不同特征之间的交叉项为零。写 $`d_\chi` 为导子，则有

$$`\sum_{x\bmod q}\left|\sum_{\chi\bmod q} b_\chi I_\chi(x)\right|^2
=\sum_{\chi\bmod q}|b_\chi|^2\,\frac{q}{d_\chi}\varphi(d_\chi).`

{docstring sum_sq_norm_inducingValue_combination}

由于 $`\varphi(d)\le d`，右侧至多为 $`q\sum_\chi |b_\chi|^2`。只在主特征处取非零系数时达到等号，因为它的导子为一。

{docstring sum_sq_norm_inducingValue_combination_le}

# 任意整数处本原诱导特征的相关和
%%%
tag := "inducing-character-correlation"
file := "inducing-character-correlation"
%%%

固定模数 $`q`，在两个整数处取本原诱导特征的乘积，并对模 $`q` 的全部特征求和。将特征按导子 $`d\mid q` 分组，每组恰是{ref "primitive-character-orthogonality"}[本原特征的相关和]。

{docstring primitiveCharacter_int_of_isPrimitive}

{docstring inducing_correlation_eq_sum_divisors}

对于自然数 $`m,n`，一组有贡献要求导子与 $`mn` 互素。取 $`Q` 为{ref "largest-coprime-divisor"}[与 $`mn` 互素的最大因子]，保留下来的导子就是 $`Q` 的所有因子。重新用模 $`Q` 的完整正交关系，得到

$$`\sum_{\chi\bmod q}\chi^*(m)\overline{\chi^*(n)}
=\begin{cases}\varphi(Q),& m\equiv n\pmod Q,\\0,&m\not\equiv n\pmod Q.\end{cases}`

例如 $`q=12`、$`m=2,n=8` 时 $`Q=3`，而 $`2\equiv8\pmod3`，故相关和为二。这个公式也包含零自变量，此时 $`Q=1`，只有导子为一的特征有贡献。

{docstring inducing_correlation_eq}

# 用一个特征值判定素数幂模数的本原性
%%%
tag := "prime-power-primitivity"
file := "prime-power-primitivity"
%%%

{index}[本原特征的判别]设 $`p` 是素数。模 $`p` 的特征本原当且仅当它是非主特征。对于模 $`p^\alpha` 的特征 $`\chi`，当 $`\alpha\ge2` 时只需求一个值
$$`\chi\ \text{本原}\quad\Longleftrightarrow\quad\chi(1+p^{\alpha-1})\ne1.`
判据也适用于 $`p=2`。例如模 $`8` 时检查 $`\chi(5)`。配合{ref "prime-power-character-factors"}[素数幂分解]，可以逐个检查任意正模数的局部特征。

{docstring isPrimitive_prime_iff_ne_one}

{docstring isPrimitive_prime_pow_iff_one_add_ne_one}

每个真因子都整除 $`p^{\alpha-1}`，故要判定本原性，只需判断特征能否从上一级模数 $`p^{\alpha-1}` 诱导。对此还有一个更一般的群论解释。设 $`1<d\mid N` 且 $`N\mid d^2`。从模 $`N` 单位群约化到模 $`d` 单位群时，核中每个元素形如 $`1+kd`，而
$$`(1+d)^k\equiv1+kd\pmod N.`
因此这个核由 $`1+d` 生成。特征能从模 $`d` 诱导，当且仅当它在这个生成元上取值 $`1`。

{docstring isPrimitive_prime_pow_succ_iff_not_factorsThrough}

{docstring one_add_pow_mod_of_dvd_sq}

{docstring factorsThrough_iff_one_add_eq_one}

# 素数幂模数上的实本原特征
%%%
tag := "real-prime-power-characters"
file := "real-prime-power-characters"
%%%

{index}[实本原特征]设 $`p` 是素数，$`a\ge1`。模 $`p^a` 的实本原特征存在，当且仅当模数是奇素数、$`4` 或 $`8`。在奇素数 $`p` 处，唯一的实本原特征是 Legendre 符号 $`\bigl(\frac{\cdot}{p}\bigr)`。事实上，单位群是循环群，实特征在生成元上的值只能是 $`1` 或 $`-1`，而取值 $`1` 就是主特征。

{docstring exists_real_primitive_prime_power_iff}

{docstring real_primitive_prime_iff_legendre}

模 $`4` 有一个本原特征 $`\chi_4`，模 $`8` 有两个本原特征 $`\chi_8,\chi'_8`。它们在偶数上均为零，在奇数上的值如下，第一行按模 $`4` 约化。
$$`\begin{array}{c|rrrr}
n\bmod 8&1&3&5&7\\ \hline
\chi_4(n)&1&-1&1&-1\\
\chi_8(n)&1&-1&-1&1\\
\chi'_8(n)&1&1&-1&-1
\end{array}`

{docstring isPrimitive_four_iff_eq}

{docstring isPrimitive_eight_iff_eq}

其余素数幂可用{ref "prime-power-primitivity"}[本原性的单值判据]排除。若 $`p` 是奇素数且 $`a\ge 2`，则 $`1+p^{a-1}` 的 $`p` 次幂等于 $`1\pmod{p^a}`。实特征在这个单位上的值是 $`\pm1`，取 $`p` 次幂后等于 $`1`，故只能取 $`1`。若 $`a\ge4`，则 $`1+2^{a-1}\equiv(1+2^{a-2})^2\pmod{2^a}`，实特征也在该单位上取 $`1`。

{docstring not_isPrimitive_odd_prime_pow_of_isReal}

{docstring not_isPrimitive_two_pow_of_isReal}

# 哪些模数有实本原特征
%%%
tag := "real-primitive-conductors"
file := "real-primitive-conductors"
%%%

{index}[实本原特征的导子]把正整数 $`q` 写成 $`2^a m`，其中 $`m` 为奇数。模 $`q` 有实本原特征，当且仅当 $`m` 无平方因子，且 $`a` 等于 $`0,2,3` 之一。满足这两个条件时，其个数为
$$`\begin{cases}2,&a=3,\\1,&a=0\ \text{或}\ 2.\end{cases}`
例如模 $`20=4\cdot5` 有一个，模 $`40=8\cdot5` 有两个，模 $`18=2\cdot3^2` 没有。模 $`1` 也包含在此分类中，给出唯一的主特征。

{docstring exists_real_primitive_iff_prime_exponents}

{docstring realPrimitiveCharCount_of_exists}

按{ref "prime-power-character-factors"}[素数幂分解]来构造这些特征。在每个奇素数处只能选 Legendre 符号，在模 $`4` 处只能选 $`\chi_4`，在模 $`8` 处可任选 $`\chi_8,\chi'_8` 之一。将所选特征相乘就得到模 $`q` 的实本原特征。反过来，每个实本原特征唯一确定这些选择，所以总数等于各处选择数的乘积。各素数幂处的排除与计数见{ref "real-prime-power-characters"}[实本原特征的局部分类]。

{docstring realPrimitiveLocalEquiv}

{docstring realPrimitiveCharCount_eq_prod_primePowers}

{docstring realPrimitiveCharCount_prime_power}

# Dirichlet 特征的最小正周期
%%%
tag := "least-character-period"
file := "least-character-period"
%%%

{index}[特征的最小正周期]把模 $`q` 的特征 $`\chi` 看作整数上的函数，记导子为 $`f`，记 $`\operatorname{rad}(q)=\prod_{p\mid q}p`。平移 $`T` 若保持全部函数值，就也保持零点。若某个 $`p\mid q` 不整除 $`T`，由 Bézout 等式可写 $`up+vT=1`。周期性迫使 $`\chi(up)=\chi(1)`，而两边分别为 $`0` 和 $`1`。所以每个周期都被 $`\operatorname{rad}(q)` 整除。

{docstring radical_dvd_character_period}

$`(T,q)` 也是周期，模 $`q` 的单位若在模 $`(T,q)` 下同余，其特征值就相同。因此特征可降到模 $`(T,q)`，从而 $`f\mid T`。反过来，$`f\mid T` 保持诱导它的本原特征值，$`\operatorname{rad}(q)\mid T` 保持与 $`q` 互素的条件。这给出全部自然数周期，以及最小正周期
$$`T_{\min}(\chi)=\operatorname{lcm}\bigl(f,\operatorname{rad}(q)\bigr).`

{docstring factorsThrough_of_character_period}

{docstring character_period_iff}

{docstring isLeast_character_period}

例如模 $`18` 的主特征在与 $`6` 互素的整数上取 $`1`，其余取 $`0`。它的导子为 $`1`，最小正周期为 $`6`。若 $`q` 平方自由，则 $`\operatorname{rad}(q)=q`，每个模 $`q` 的特征都有最小正周期 $`q`。一般情形下，可把最小正周期按素数幂分解为各局部特征最小正周期的乘积。

{docstring isLeast_character_period_of_squarefree}

{docstring characterPeriod_eq_prod_primePower}

# 周期完全积性函数与 Dirichlet 特征
%%%
tag := "periodic-multiplicative-functions"
file := "periodic-multiplicative-functions"
%%%

{index}[周期完全积性函数]设 $`F` 是整数上不恒为零的完全积性函数，取值于复数，且有一个正周期 $`q`。它有唯一的最小正周期 $`m`，并且 $`m\mid q`。事实上，任一周期 $`T` 除以 $`m` 所得的非负余数仍是周期，最小性迫使余数为零。

{docstring AnalyticNumberTheory.AnalyticTools.exists_isLeast_nat_period}

若素数 $`p\mid m`，就有
$$`F(p)F(n+m/p)=F(pn+m)=F(pn)=F(p)F(n).`
若 $`F(p)\ne0`，约去它便得到更小的正周期 $`m/p`，所以 $`F(p)=0`。因此 $`F` 在模 $`m` 的每个非单位上取零。另一方面，若 $`n` 是单位，取模 $`m` 的逆元 $`u`，便有 $`F(n)F(u)=F(1)=1`。把 $`F` 降到剩余类上，就得到模 $`m` 的一个 Dirichlet 特征。每个剩余类都有整数代表，所以这个特征唯一。

{docstring period_div_of_mulHom_ne_zero}

{docstring mulHom_prime_eq_zero_of_least_period}

{docstring characterOfLeastNatPeriod_nat}

{docstring exists_character_of_periodic_completelyMultiplicative}

# Jacobi 符号、导子与本原特征
%%%
tag := "jacobi-character"
file := "jacobi-character"
%%%

{index}[Jacobi 符号的导子]固定正奇数 $`q`。Jacobi 符号 $`\chi_q(a)=\left(\frac{a}{q}\right)` 在模 $`q` 的单位上取 $`\pm1`，在其余剩余类上取 $`0`，因而给出一个实 Dirichlet 特征。若 $`q` 平方自由，它是互不相同的奇素数处 Legendre 特征的乘积。每个因子本原，故乘积也本原。

{docstring jacobiCharacter_int}

{docstring jacobiCharacter_isReal}

{docstring jacobiCharacter_isPrimitive_of_odd_squarefree}

把 $`q` 写成 $`r^2d`，其中 $`d` 平方自由。若 $`(a,q)=1`，则 $`\left(\frac{a}{r}\right)^2=1`，故 $`\chi_q(a)=\chi_d(a)`。将模 $`d` 的特征诱导到模 $`q` 时，其余剩余类上的值都变为零。因此 $`\chi_q` 的导子恰为 $`d`，其本原特征在每个整数 $`a` 处的值都是 $`\left(\frac{a}{d}\right)`。结合{ref "real-primitive-conductors"}[实本原特征的个数]，奇模数上所有实本原特征由平方自由分母的 Jacobi 符号给出。

{docstring conductor_jacobiCharacter_of_sq_mul}

{docstring primitiveCharacter_jacobiCharacter_int}

{docstring real_primitive_odd_iff_jacobiCharacter}

{index}[Jacobi 符号的最小周期]因为 $`d\mid\operatorname{rad}(q)`，{ref "least-character-period"}[最小正周期公式]给出 $`T_{\min}(\chi_q)=\operatorname{rad}(q)`。例如 $`45=3^2\cdot5`，故 $`\left(\frac{\cdot}{45}\right)` 的导子为 $`5`、最小正周期为 $`15`。在 $`a=3` 处，原符号为 $`0`，诱导它的本原特征取 $`\left(\frac{3}{5}\right)=-1`。

{docstring jacobiCharacter_least_period}

# 奇模数上的全部实特征
%%%
tag := "odd-real-characters"
file := "odd-real-characters"
%%%

{index}[奇模数的实特征]给定正奇数 $`q`，每个模 $`q` 的实特征都由 $`q` 的一个平方自由因子 $`d` 唯一确定。对这样的 $`d`，把 Jacobi 特征从模 $`d` 诱导到模 $`q`。在 $`(a,q)=1` 时它取 $`\left(\frac{a}{d}\right)`，其余取零。所得特征的导子正是 $`d`。

{docstring inducedJacobiCharacter_int}

{docstring oddRealCharacterEquiv}

{docstring isReal_odd_iff_existsUnique_jacobi}

特征取实值等价于它的平方为主特征。升模保持乘法，又是单射，所以一个特征与诱导它的本原特征同时取实值。在奇模数下，本原的实特征必是其导子对应的 Jacobi 特征。由此，取导子便给出上述构造的逆映射。

{docstring isReal_primitiveCharacter_iff}

{docstring real_odd_primitiveCharacter}

若 $`\omega(q)` 表示不同素因子的个数，可任选其中一部分相乘得到平方自由因子，故实特征共有 $`2^{\omega(q)}` 个。例如模 $`45` 有四个实特征，导子分别为 $`1,3,5,15`。

{docstring card_real_characters_of_odd}

# 一般模数上的实特征及其个数
%%%
tag := "real-character-counts"
file := "real-character-counts"
%%%

{index}[实特征的个数]写 $`q=2^e m`，其中 $`m` 为奇数。$`2^e` 部分始终有主特征，若 $`e\ge2`，又有模 $`4` 的本原实特征 $`\chi_4` 的提升，若 $`e\ge3`，再加上模 $`8` 的两个本原实特征 $`\chi_8,\chi'_8` 的提升。因此这部分的选择数 $`c(e)` 在 $`e=0,1` 时为 $`1`，在 $`e=2` 时为 $`2`，在 $`e\ge3` 时为 $`4`。

{docstring isReal_two_pow_iff}

{docstring realCharacterCount_two_pow}

奇数部分的实特征由{ref "odd-real-characters"}[平方自由因子]参数化。任取 $`d\mid m` 平方自由，并在 $`2^e` 部分选一个实特征 $`\theta`。在与 $`m` 互素的整数 $`a` 处，乘积特征为 $`\theta(a)\left(\frac{a}{d}\right)`，其余取零。每个模 $`q` 的实特征都由唯一的这样一对给出。

{docstring realCharacterEquiv_twoPow_odd}

{docstring realCharacterEquiv_twoPow_odd_int}

全部实特征的个数为 $`c(e)2^{\omega(m)}`。例如模 $`40=8\cdot5` 有 $`4\cdot2=8` 个实特征，其中有两个本原。也可以把 $`q` 的各个因子上的实本原特征数相加，得到相同的总数。

{docstring realCharacterCount_eq_oddPart}

{docstring realCharacterCount_eq_sum_divisors}

# Gauss 和的互素分解与本原性判据
%%%
tag := "gauss-factorization"
file := "gauss-factorization"
%%%

{index}[Gauss 和的乘法公式]写 $`e(t)=\exp(2\pi i t)`。模 $`q` 的特征 $`\chi` 在整数频率 $`a` 处的 Gauss 和为
$$`G_q(\chi,a)=\sum_{t\bmod q}\chi(t)e(at/q).`
若 $`(m,n)=1`，令 $`\chi,\psi` 分别是模 $`m,n` 的特征。把模 $`mn` 的剩余类写成 $`t=nx+my`，其中 $`x,y` 分别遍历模 $`m,n` 的剩余类。这个参数遍历每个剩余类恰好一次，指数因子分解为 $`e(ax/m)e(ay/n)`。于是
$$`G_{mn}(\chi\psi,a)=\chi(n)\psi(m)\,G_m(\chi,a)G_n(\psi,a).`
两个交叉特征值的模长都是 $`1`。模长因此直接相乘，频率 $`a` 可以是任意整数。

{docstring fourierSum_coprime_rescaled}

{docstring gaussSum_characterProduct}

{docstring norm_gaussSum_characterProduct}

{index}[Gauss 和判别本原特征]对任意模 $`q` 的特征，有限 Fourier 变换的 Parseval 恒等式给出
$$`\sum_{a\bmod q}|G_q(\chi,a)|^2=q\varphi(q).`
在可逆频率上总有 $`G_q(\chi,a)=\overline{\chi(a)}G_q(\chi,1)`。把这个等式要求到所有频率，等价于所有不可逆频率处的 Gauss 和都为零。此时恰有 $`\varphi(q)` 个单位频率，每个频率的模长相同，故 $`|G_q(\chi,1)|=\sqrt q`。上述三个条件都等价于 $`\chi` 本原。

{docstring sum_sq_norm_gaussSum}

{docstring norm_gaussSum_one_eq_sqrt_iff}

{docstring gaussSum_twist_iff_isPrimitive}

{docstring isPrimitive_iff_gaussSum_vanishes_on_nonunits}

# 任意频率处的 Gauss 和
%%%
tag := "gauss-frequency-reduction"
file := "gauss-frequency-reduction"
%%%

{index}[Gauss 和的非零频率]设 $`f` 是模 $`q` 的特征 $`\chi` 的导子。在频率 $`a` 处，写 $`g=(a,q)`、$`d=q/g`、$`b=a/g`。加性因子 $`e(at/q)=e(bt/d)` 只取决于 $`t\bmod d`。每个模 $`d` 的单位有 $`\varphi(q)/\varphi(d)` 个模 $`q` 的单位原像。若 $`f\nmid d`，这些原像上的特征值相消。若 $`f\mid d`，设 $`\psi` 为降到模 $`d` 的特征，则
$$`G_q(\chi,a)=\frac{\varphi(q)}{\varphi(d)}\,G_d(\psi,b).`

{docstring sum_units_comp_reduction}

{docstring sum_character_units_comp_reduction}

{docstring gaussSum_scaled_frequency}

由于 $`(b,d)=1`，右侧可再写成 $`\varphi(q)\overline{\psi(b)}G_d(\psi,1)/\varphi(d)`。把频率一的和化到本原特征，就能读出精确的模长。若 $`f\mid d`、$`d/f` 平方自由且 $`(d/f,f)=1`，则
$$`|G_q(\chi,a)|=\frac{\varphi(q)}{\varphi(d)}\sqrt f.`
其余情形等于零。例如，取模 $`12` 的主特征，此时 $`f=1`。在频率 $`1` 处有 $`d=12`，故和为零。在频率 $`6` 处有 $`d=2`，四个单位上的指数因子都是 $`-1`，故和为 $`-4`。在频率 $`0` 处有 $`d=1`，四项都等于 $`1`，故和为 $`4`。

{docstring gaussSum_scaled_frequency_of_coprime}

{docstring norm_gaussSum_frequency}

{docstring gaussSum_frequency_ne_zero_iff}

# 不同频率的 Gauss 和在特征族上的相关
%%%
tag := "gauss-sum-correlations"
file := "gauss-sum-correlations"
%%%

固定模数 $`q\ge1`，令 $`G(\chi,r)=\sum_{u\bmod q}\chi(u)e^{2\pi i ru/q}`。将两个频率处的 Gauss 和相乘，对第二项取复共轭，再对模 $`q` 的所有特征求和，得到

$$`\sum_{\chi\bmod q}G(\chi,r)\overline{G(\chi,h)}
     =\varphi(q)c_q(r-h).`

这里 $`c_q(t)` 是单位剩余类上的指数和。将左侧展开后，特征正交性消去两个不同单位的交叉项。每个对角项留下 $`\varphi(q)` 倍的指数因子，其频率为 $`r-h`。同样的证明可用于单位群上的任意两个复值权函数。

{docstring character_unit_transform_inner}

{docstring sum_gaussSum_mul_conj}

对整数频率，把 Ramanujan 和写成 $`\sum_{d\mid(q,r-h)}d\,\mu(q/d)` 就得到纯算术公式。在对角线 $`r=h` 上，$`c_q(0)=\varphi(q)`，故总平方模始终是 $`\varphi(q)^2`，包括频率与模数不互素的情形。

{docstring sum_gaussSum_mul_conj_eq_divisors}

{docstring sum_norm_gaussSum_sq}

# 不完全特征和的 Fourier 系数
%%%
tag := "character-prefix-spectrum"
file := "character-prefix-spectrum"
%%%

设 $`\chi` 是模 $`q\ge2` 的本原特征，$`P(a)=\sum_{0\le n<a}\chi(n)`。特征的离散 Fourier 变换是负频率处的 Gauss 和。将它代入{ref "cyclic-prefix-fourier"}[周期部分和的差分公式]，对于可逆频率 $`k` 得到

$$`|\widehat P(k)|\,|1-e^{2\pi i k/q}|=\sqrt q.`

{docstring dft_character_eq_gaussSum}

{docstring norm_dft_characterPrefix_mul_chord}

在 $`k=1,-1` 处，两条弦的长度都等于 $`2\sin(\pi/q)<2\pi/q`。所以这两个系数的模都严格大于 $`q\sqrt q/(2\pi)`。

{docstring first_frequency_lt_norm_dft_characterPrefix}

# 不完全特征和的最大值下界
%%%
tag := "character-sum-lower-bound"
file := "character-sum-lower-bound"
%%%

对模 $`q\ge3` 的每个本原特征 $`\chi`，在第一周期内一定有整数 $`1\le N<q` 使

$$`\left|\sum_{n=1}^{N}\chi(n)\right|>\frac{\sqrt q}{\pi\sqrt2}.`

对{ref "character-prefix-spectrum"}[部分和的 Fourier 系数]用有限 Parseval 恒等式 $`\sum_k|\widehat P(k)|^2=q\sum_a|P(a)|^2`。只保留 $`1,-1` 这两个不同频率，就得到左侧严格大于 $`2(q\sqrt q/(2\pi))^2`。如果每个 $`|P(a)|` 都不超过 $`\sqrt q/(\pi\sqrt2)`，右侧就至多为这个数，故至少一个部分和必须越过下界。

{docstring exists_large_characterPrefix}

{docstring exists_large_initial_character_sum}

# 特征部分和的周期阶梯函数
%%%
tag := "character-step-mean"
file := "character-step-mean"
%%%

在 $`0\le y<1` 令 $`F_\chi(y)=\sum_{1\le n\le qy}\chi(n)`，再按周期一延拓。在第 $`a` 个网格点 $`a/q`，函数取已经计入 $`\chi(a)` 的值，并将这个值保持到下一个网格点之前。

{docstring characterSummatoryStep}

{docstring characterSummatoryStep_periodic}

{docstring characterSummatoryStep_on_cell}

记 $`A(\chi)=\int_0^1 F_\chi(y)\,dy`。按{ref "periodic-step-mean"}[阶梯函数的网格积分]，它等于 $`q` 个网格值的算术平均。对非主特征，整周期和为零。应用{ref "cumulative-first-moment"}[部分和与一次矩的恒等式]得到

$$`A(\chi)=-\frac1q\sum_{a=0}^{q-1}a\chi(a).`

{docstring characterPrefixMean}

{docstring characterPrefixMean_eq_grid}

{docstring characterPrefixMean_eq_neg_first_moment}

# 特征奇偶性与部分和的平均值
%%%
tag := "character-step-parity"
file := "character-step-parity"
%%%

设 $`\chi` 是模 $`q` 的非主偶特征。在一次矩 $`\sum a\chi(a)` 中同时用 $`q-a` 替换 $`a`，所得的和等于原来的一次矩取负，因为 $`\sum\chi(a)=0`。所以一次矩为零，{ref "character-step-mean"}[阶梯函数的平均值] $`A(\chi)` 也为零。

{docstring characterResidueMoment_eq_zero_of_even}

{docstring characterPrefixMean_eq_zero_of_even}

若 $`\chi` 是奇的本原特征，则 $`\chi^{-1}=\overline{\chi}`。把奇特征在一处的 $`L` 值公式用于 $`\chi^{-1}`，得到

$$`A(\chi)=\frac{\tau(\chi)}{\pi i}\,L(1,\chi^{-1}).`

例如模 $`4` 的非主特征在一个周期中的阶梯高度依次为 $`0,1,1,0`，因而 $`A(\chi)=1/2`。

{docstring characterPrefixMean_eq_gauss_mul_LFunction_of_odd}

# 部分和阶梯函数的 Fourier 系数
%%%
tag := "character-step-fourier"
file := "character-step-fourier"
%%%

令 $`F_\chi` 为{ref "character-step-mean"}[特征部分和的周期阶梯函数]，将第 $`n` 个系数记作 $`\int_0^1 F_\chi(y)e^{-2\pi iny}\,dy`。零频率就是平均值 $`A(\chi)`。

{docstring fourierCoeffOn_characterSummatoryStep_zero}

若 $`\chi` 非主，区间右端项也计入时，网格高度等于{ref "cyclic-prefix-fourier"}[周期部分和]向前平移一格的值。因此网格积分中的指数因子与部分和的差分因子相消，得到

$$`\widehat{F_\chi}(n)=\frac{G(\chi,-n)}{2\pi i n}\qquad(n\in\mathbb Z,\ n\ne0).`

这里整数 $`n` 可以是模数的倍数。若 $`\chi` 本原，分子又可写成 $`\overline{\chi(-n)}\tau(\chi)`。

{docstring characterSum_Icc_eq_cyclicPrefix_next}

{docstring fourierCoeffOn_characterSummatoryStep}

{docstring fourierCoeffOn_characterSummatoryStep_of_primitive}

# 特征部分和在网格点的半权
%%%
tag := "character-step-midpoint"
file := "character-step-midpoint"
%%%

令 $`S_\chi(y)` 为以 $`q y` 为截点的右连续周期部分和，$`S_\chi^*(y)` 为左右极限的平均。对于非主特征，在首个周期外也有

$$`S_\chi(y)=A(\chi)-\sum_{a\bmod q}\chi(a)\psi(y-a_0/q),`

其中 $`a_0` 是最小非负代表元，$`A(\chi)` 是{ref "character-step-mean"}[部分和的积分平均]。

{docstring characterSummatoryMidpoint}

{docstring characterSummatoryStep_eq_sawtooth}

若 $`qy=m\in\mathbb Z`，特征和在该点的跳量为 $`\chi(m)`，故 $`S_\chi^*(y)=S_\chi(y)-\chi(m)/2`。在非网格点两者相等。特别地，当 $`m` 与 $`q` 不互素时，网格点的半权修正本身也等于零。

{docstring characterSummatoryMidpoint_eq_step_sub_half}

# 傅里叶截断与 Gauss 和
%%%
tag := "character-fourier-harmonics"
file := "character-fourier-harmonics"
%%%

写 $`e(t)=\exp(2\pi i t)`。对整数 $`k`，把 $`e(k(y-a_0/q))` 按模 $`q` 的特征值加权求和，依赖 $`y` 的部分可以提出，剩下的正是 $`G(\chi,-k)`。这个有限恒等式也适用于非本原特征。

{docstring sum_character_translated_phase}

正弦给出正负两个频率之差，余弦给出两者之和。对平移后的正弦求加权和，第 $`n` 次谐波便等于

$$`\frac{G(\chi,-n)e(ny)-G(\chi,n)e(-ny)}{2\pi i n}.`

{docstring sine_harmonic_eq_phases}

{docstring cosine_harmonic_eq_phases}

{docstring sum_character_sine_harmonic}

把 $`1\le n\le H` 的谐波加到常数项 $`A(\chi)` 上，记结果为 $`T_H(\chi,y)`。若 $`\chi` 非主，这个有限和等于用{ref "cyclic-prefix-sine-series"}[平移正弦多项式]逼近特征部分和所得到的表达式。

{docstring characterFourierPartialSum}

{docstring characterFourierPartialSum_eq_sineApprox}

# 特征部分和的逐点 Fourier 反演
%%%
tag := "character-fourier-inversion"
file := "character-fourier-inversion"
%%%

对每个非主特征，{ref "character-fourier-harmonics"}[对称 Gauss 多项式]恰好是用积分定义的傅里叶系数在 $`-H\le n\le H` 上的截断。让 $`H` 沿自然数趋于无穷，便得到

$$`\lim_{H\to\infty}T_H(\chi,y)=\tfrac12\bigl(S_\chi(y-0)+S_\chi(y+0)\bigr).`

这个等式对所有实数 $`y` 成立。若 $`qy=m` 为整数，其值为包括末项的部分和减去 $`\chi(m)/2`；其余各点取通常的阶梯函数值。

{docstring characterFourierPartialSum_eq_coefficients}

{docstring tendsto_characterFourierPartialSum}

有限截断的误差由 $`\sum_a6/(1+H\|y-a_0/q\|)` 控制，其中 $`\|t\|` 是 $`t` 到最近整数的距离。这个写法保留了靠近跳点时误差对位置的依赖。

{docstring norm_characterFourierPartialSum_sub_midpoint_le}

# 本原特征的正弦与余弦展开
%%%
tag := "character-trigonometric-series"
file := "character-trigonometric-series"
%%%

设 $`\tau(\chi)=G(\chi,1)`。若 $`\chi` 为偶的本原非主特征，正负两个频率的 Gauss 和相同，{ref "character-fourier-inversion"}[对称傅里叶展开]因而只含正弦项，且常数项为零。

$$`S_\chi^*(y)=\frac{\tau(\chi)}{\pi}\lim_{H\to\infty}\sum_{n=1}^{H}\frac{\overline{\chi(n)}}n\sin(2\pi ny).`

{docstring characterFourierPartialSum_even}

{docstring tendsto_characterSineSeries_of_even}

若 $`\chi` 为奇的本原特征，正负频率的 Gauss 和互为相反数。配对给出余弦项，其常数项则由{ref "character-step-parity"}[积分平均与一次 L 值]给出。

$$`S_\chi^*(y)=\frac{\tau(\chi)}{\pi i}\left(L(1,\chi^{-1})-\lim_{H\to\infty}\sum_{n=1}^{H}\frac{\overline{\chi(n)}}n\cos(2\pi ny)\right).`

这两个极限均按自然频率顺序求和，在网格点也取左右极限的平均。

{docstring characterFourierPartialSum_odd}

{docstring tendsto_characterCosineSeries_of_odd}

# 整数截点的特征和误差界
%%%
tag := "character-fourier-mesh-error"
file := "character-fourier-mesh-error"
%%%

对每个模 $`q` 的非主特征，由左右极限定义的阶梯函数中值等于{ref "cyclic-prefix-mesh-error"}[周期部分和的中值]。取任意整数 $`k` 为截点，最后一项 $`\chi(k)` 的权重为一半。

{docstring characterSummatoryMidpoint_eq_cyclicPrefix}

{docstring characterSummatoryMidpoint_on_grid}

记 $`T_H` 为{ref "character-fourier-harmonics"}[成对频率的有限 Gauss 展开]。由 $`|\chi(a)|\le1`，对所有 $`H\ge1` 和整数 $`k` 有

$$`\left|T_H(\chi,k/q)-\left(S_\chi(k/q)-\tfrac12\chi(k)\right)\right|\le\frac{12qH_{q-1}}{H}\le\frac{12q(1+\log q)}{H}.`

例如两个截点相差 $`q` 时，半权部分和和截断多项式各自取同一个值。

{docstring norm_characterFourierPartialSum_sub_midpoint_on_grid_le}

{docstring norm_characterFourierPartialSum_sub_halfWeighted_le_log}

# 跳点附近的一致收敛问题
%%%
tag := "character-fourier-nonuniformity"
file := "character-fourier-nonuniformity"
%%%

因为 $`\chi(1)=1`，特征部分和的第一个正网格点 $`y=1/q` 一定是跳点。此处的对称值是 $`1/2`，而整个开区间 $`1/q<y<2/q` 上的值都是一。

{docstring not_continuousAt_characterSummatoryMidpoint}

每个傅里叶截断都是连续的三角多项式，连续函数的一致极限仍然连续。因此它们在全体实数上逐点收敛，却无法在全体实数上一致收敛。{ref "character-fourier-mesh-error"}[整数截点上的统一误差界]利用了网格处的精确消去。

{docstring not_tendstoUniformly_characterFourierPartialSum}

# 三角权特征和的线性项
%%%
tag := "triangular-character-sums"
file := "triangular-character-sums"
%%%

设 $`W_\chi(N)=\sum_{n=1}^{N}(N-n)\chi(n)`。对非主特征，每个自然数截点的部分和都等于{ref "cyclic-prefix-fourier"}[周期部分和]在相应剩余类的值。把这些部分和再加一次，就得到三角权和。

{docstring triangularCharacterSum}

{docstring characterSum_Icc_eq_cyclicPrefix_nat}

{docstring triangularCharacterSum_eq_sum_cyclicPrefix}

设 $`A(\chi)` 是{ref "character-step-mean"}[特征部分和阶梯函数的平均值]。任意完整的一段 $`q` 个截点贡献 $`qA(\chi)`。因此

$$`W_\chi(N+q)=W_\chi(N)+qA(\chi),\qquad W_\chi(kq)=kqA(\chi).`

减去线性项 $`N A(\chi)` 后所得序列以 $`q` 为周期。对偶的非主特征，平均值为零，原来的三角权和已经是周期序列。

{docstring triangularCharacterSum_add_level}

{docstring triangularCharacterSum_sub_mean_periodic}

{docstring triangularCharacterSum_periodic_of_even}

{docstring triangularCharacterSum_mul_level}

# 模四奇特征的三角权和
%%%
tag := "triangular-character-mod-four"
file := "triangular-character-mod-four"
%%%

模四的本原奇特征 $`\chi_4` 在剩余类 $`0,1,2,3` 上的值依次是 $`0,1,0,-1`，所以一个周期内的部分和依次是 $`0,1,1,0`。其平均值为 $`1/2`。

{docstring characterPrefixMean_chiFour}

{ref "triangular-character-sums"}[完整周期的增量公式]随即给出 $`W_{\chi_4}(4k)=2k`。即使把模数固定为四，这些三角权和的绝对值也趋于无穷。对奇特征作全范围估计时，这个例子说明了保留线性主项的必要性。

{docstring triangularCharacterSum_chiFour_four_mul}

{docstring tendsto_norm_triangularCharacterSum_chiFour}

# 本原偶特征的三角权平方根界
%%%
tag := "even-triangular-character-bound"
file := "even-triangular-character-bound"
%%%

若 $`\chi` 为模 $`q` 的本原偶非主特征，则在 $`0\le N\le q` 上，

$$`\left|\sum_{n=1}^N(N-n)\chi(n)\right|\le\tfrac12 N\sqrt q.`

在区间 $`0,\ldots,N-1` 中按{ref "triangular-differences"}[有序点对的差]计数，便得到三角权和的两倍。因为这些点的剩余类互异，而本原特征的每个 Gauss 和的模都至多为 $`\sqrt q`，可直接应用{ref "finite-difference-spectrum"}[差集的傅里叶估计]。

{docstring norm_triangularCharacterSum_le_of_le_level}

偶特征的三角权和{ref "triangular-character-sums"}[以模数为周期]。把 $`N` 化到首个周期内，便得到适用于所有自然数截点的界 $`|W_\chi(N)|\le\tfrac12\sqrt q\min(q,N)`。

{docstring norm_triangularCharacterSum_le_sqrt_mul_min}

# 三角权和在实截点的插值
%%%
tag := "triangular-character-interpolation"
file := "triangular-character-interpolation"
%%%

设 $`W_\chi(x)=\sum_{n\le x}(x-n)\chi(n)`。从整数 $`N` 移到 $`N+1` 时，这个和的增量正好是到 $`N` 为止的普通特征和。

{docstring triangularCharacterSumReal}

{docstring triangularCharacterSum_succ}

{docstring triangularCharacterSumReal_natCast}

若 $`x=N+t`，其中 $`N=\lfloor x\rfloor` 且 $`0\le t<1`，则 $`W_\chi(x)=(1-t)W_\chi(N)+tW_\chi(N+1)`。两个权重非负，和为一。因此整数处的界 $`C\min(B,N)` 可原样延拓为所有非负实数处的界 $`C\min(B,x)`。

{docstring triangularCharacterSumReal_eq_interpolation}

{docstring norm_triangularCharacterSumReal_le_of_nat}

# 由导子恢复特征的 Möbius 公式
%%%
tag := "character-conductor-mobius"
file := "character-conductor-mobius"
%%%

设 $`\chi` 的模数为 $`q`，导子为 $`d`，诱导它的本原特征为 $`\chi^*`。令 $`r=q/d`。共同整除 $`n` 与 $`r` 的除数的 Möbius 权之和，是 $`(n,r)=1` 的指示函数，故

$$`\chi(n)=\chi^*(n)\sum_{\substack{k\mid r\\k\mid n}}\mu(k).`

这同一个逐点公式用于化简非本原 Gauss 和、普通区间特征和与三角权特征和。

{docstring moebius_common_divisor_sum}

{docstring character_eq_primitive_mul_moebius}

# 三角权和的导子降阶
%%%
tag := "triangular-character-induction"
file := "triangular-character-induction"
%%%

设 $`d` 为 $`\chi` 的导子，$`r=q/d`，$`\chi^*` 为相应的本原特征。用{ref "character-conductor-mobius"}[Möbius 公式]把互素条件展开，再在每一项中令 $`n=km`，便有

$$`W_\chi(x)=\sum_{k\mid r}\mu(k)\chi^*(k)\,k\,W_{\chi^*}(x/k).`

因子 $`k` 来自权重 $`x-km=k(x/k-m)`，内层截止点是实数 $`x/k`。这个有限恒等式对每个实数 $`x` 成立。

{docstring triangularCharacterSumReal_eq_primitive_divisors}

# 一般偶特征在实截点的三角权界
%%%
tag := "even-triangular-induction"
file := "even-triangular-induction"
%%%

设 $`\chi` 为模 $`q` 的偶非主特征。若它本原，{ref "triangular-character-interpolation"}[实截点的插值公式]把整数处的估计延拓为

$$`|W_\chi(x)|\le\tfrac12\sqrt q\min(q,x)\qquad(x\ge0).`

{docstring norm_triangularCharacterSumReal_primitive_even_le}

对非本原特征，把{ref "triangular-character-induction"}[导子降阶公式]中的每一项用本原界控制。若导子为 $`d`，则 $`\sum_{k\mid q/d}|\mu(k)|\le2\sqrt{q/d}`。与 $`\sqrt d` 合并，再利用偶特征三角权和的周期性，可得对所有偶非主特征成立的界

$$`|W_\chi(x)|\le\sqrt q\min(q,x)\qquad(x\ge0).`

{docstring norm_triangularCharacterSumReal_even_le}

# 本原特征卷积的平方和
%%%
tag := "primitive-character-convolution-energy"
file := "primitive-character-convolution-energy"
%%%

设 $`\chi` 是模 $`q` 的本原特征，$`G` 为任意复值剩余类数组。本原 Gauss 和在单位频率上的模为 $`\sqrt q`，在非单位频率上为零。由{ref "cyclic-convolution"}[加法卷积定理]和 Parseval 恒等式，

$$`\sum_{a\bmod q}|(\chi*G)(a)|^2=\sum_{(k,q)=1}|\widehat G(k)|^2\le q\sum_{a\bmod q}|G(a)|^2.`

{docstring sq_norm_dft_character_le_level}

{docstring sum_sq_norm_characterConvolution_eq_units}

{docstring sum_sq_norm_characterConvolution_le}

若 $`q` 为素数，非单位频率只有零。当 $`G` 的和为零时，其零频率系数也为零，此时上述上界恰好取等号。

{docstring sum_sq_norm_characterConvolution_of_prime}

# 中心化不完全特征和的平方和
%%%
tag := "centered-character-energy"
file := "centered-character-energy"
%%%

把 $`S_\chi(a)=\sum_{n=1}^{a_0}\chi(n)` 看作剩余类数组，记 $`A(\chi)` 为所有网格高度的平均。对非主特征，$`S_\chi(a)-A(\chi)=-(\chi*B_q)(a)`，其中 $`B_q` 是{ref "residue-sawtooth"}[离散锯齿函数]。

{docstring centeredCharacterPrefix_eq_neg_convolution}

若 $`\chi` 本原，{ref "primitive-character-convolution-energy"}[卷积的平方和界]与 $`|B_q(a)|\le1/2` 给出

$$`\sum_{a\bmod q}|S_\chi(a)-A(\chi)|^2\le q^2/4.`

例如，任选正数 $`V`，偏离均值至少 $`V` 的剩余类数由这个平方和除以 $`V^2` 控制。

{docstring sum_sq_norm_centeredCharacterPrefix_le}

# 减去线性项后的三角权和
%%%
tag := "centered-triangular-bounds"
file := "centered-triangular-bounds"
%%%

设 $`\chi` 为模 $`q` 的本原非主特征，令 $`r=N\bmod q`。三角权和减去 $`N A(\chi)` 后，以 $`q` 为周期。在前 $`r` 项上应用{ref "residue-prefix-energy"}[短部分和的平方和估计]与{ref "centered-character-energy"}[中心化特征和界]，得到

$$`|W_\chi(N)-N A(\chi)|\le \tfrac q2\sqrt r.`

在每个完整周期的末端 $`r=0`，这个误差恰好消失。

{docstring norm_triangularCharacterSum_sub_mean_le}

对相邻整数之间的实截点插值，可得 $`|W_\chi(x)-xA(\chi)|\le q\sqrt q/2`。这对两种奇偶性都成立。特别地，对奇特征，线性主项为 $`x\tau(\chi)L(1,\chi^{-1})/(\pi i)`，余项由一个与 $`x` 无关的常数控制。

{docstring norm_triangularCharacterSumReal_sub_mean_le}

{docstring norm_triangularCharacterSumReal_sub_odd_main_le}

# 素数模不完全特征和的精确方差
%%%
tag := "character-prefix-variance"
file := "character-prefix-variance"
%%%

当 $`\chi` 非主时，$`\sum_a\chi(a)=0`，所以把离散锯齿函数加上一个常数不会改变与 $`\chi` 的卷积。用{ref "residue-sawtooth-variance"}[精确中心化的锯齿数组]代替原数组，便可改进一个周期的平方和界。

{docstring centeredCharacterPrefix_eq_neg_centeredConvolution}

对于任意本原非主特征，$`\sum_{a\bmod q}|S_\chi(a)-A(\chi)|^2\le(q^2-1)/12`。若模数是素数 $`p`，每个非主特征都是本原特征，且零均值锯齿数组的全部傅里叶能量都在非零频率上。因此有精确等式

$$`\sum_{a\bmod p}|S_\chi(a)-A(\chi)|^2=\frac{p^2-1}{12}.`

例如模 $`5` 的二次特征的部分和在一周期内依次为 $`0,1,0,-1,0`，平均为零，平方和等于二。

{docstring sum_sq_norm_centeredCharacterPrefix_le_variance}

{docstring sum_sq_norm_centeredCharacterPrefix_of_prime}

# 奇模本原特征的 Pólya–Vinogradov 界
%%%
tag := "odd-primitive-character-sums"
file := "odd-primitive-character-sums"
%%%

设 $`q=2m+1\ge 3`，$`\chi` 是模 $`q` 的本原特征。对任意自然数 $`M,N`，都有

$$`\left|\sum_{M<n\le M+N}\chi(n)\right|<\sqrt q\,\log q.`

Fourier 展开中，非零频率 $`a` 的贡献由 $`1/\sin(\pi a/q)` 控制。本原 Gauss 和的模等于 $`\sqrt q`，因而问题归结为估计这些倒数之和。

{docstring norm_char_sum_mul_sqrt_le_cosecants}

把 $`a` 与 $`q-a` 配对，在半区间用 $`\sin(\pi a/q)\ge 2a/q`，得到上界 $`qH_m`。再用{ref "harmonic-midpoint-bound"}[调和和的严格对数界] $`H_m<\log(2m+1)`，就得到系数为一的严格不等式。这个证明对任意区间起点都成立。

{docstring sum_inv_sin_pi_div_le_harmonic}

{docstring sum_inv_sin_pi_div_lt_of_odd}

{docstring polya_vinogradov_primitive_odd}

# 素数模数的原根及其最小正代表
%%%
tag := "primitive-root-representatives"
file := "primitive-root-representatives"
%%%

若 $`g` 的乘法阶是 $`p-1`，则它的幂遍历模素数 $`p` 的所有非零剩余类，称 $`g` 为模 $`p` 的原根。有限域的乘法群是循环群，因此原根存在。

{docstring exists_primitiveRoot_prime_field}

把域里的每个原根换成 $`1,\ldots,p-1` 中的唯一代表，任意权函数的有限和都保持相等。原根的正代表共有 $`\varphi(p-1)` 个。

{docstring primitiveRootReps}

{docstring sum_primitiveRoots_eq_sum_reps}

{docstring card_primitiveRootReps}

记 $`g(p)` 为这些代表的最小值。例如模 $`7` 的原根为 $`3,5`，所以 $`g(7)=3`。定义也涵盖 $`p=2`，其单位群只有一个元素，故 $`g(2)=1`。

{docstring leastPrimitiveRoot}

{docstring leastPrimitiveRoot_spec}

{docstring not_isPrimitiveRoot_of_lt_leastPrimitiveRoot}

# 特征在全部原根上的和
%%%
tag := "primitive-root-character-sums"
file := "primitive-root-character-sums"
%%%

取模素数 $`p` 的一个原根 $`g`。由于每个单位都是 $`g` 的幂，$`\chi(g)` 唯一确定整个特征。在群同态 $`\chi\mapsto\chi(g)` 下，特征的阶保持不变，因而 $`d=\operatorname{ord}(\chi)` 整除 $`p-1`。

{docstring orderOf_character_at_primitiveRoot}

{docstring orderOf_character_dvd_prime_sub_one}

所有原根可写为 $`g^k`，其中 $`k` 遍历模 $`p-1` 的单位。于是 $`\sum\chi(g^k)` 是本原 $`d` 次单位根 $`\chi(g)` 的{ref "primitive-root-power-sums"}[单位指数幂和]，得到

$$`\sum_{a\bmod p,\ a\ {\rm primitive}}\chi(a)
     =\varphi(p-1)\frac{\mu(d)}{\varphi(d)}.`

主特征对应 $`d=1`，此时右边就是{ref "primitive-root-representatives"}[原根总数]。若 $`d` 含有平方素因子，该特征在全部原根上的和为零。

{docstring sum_character_primitiveRootReps}

# 原根的特征指示公式
%%%
tag := "primitive-root-character-indicator"
file := "primitive-root-character-indicator"
%%%

设 $`m=p-1`。对模 $`p` 的特征按其在单位群上的阶分组，定义

$$`T_p(a)=\sum_{d\mid m}\frac{\mu(d)}{\varphi(d)}
       \sum_{\operatorname{ord}(\chi)=d}\chi(a).`

在原根上，$`T_p(a)=m/\varphi(m)`。其余剩余类都满足 $`T_p(a)=0`。证明用{ref "primitive-root-character-sums"}[各个特征在原根上的和]计算系数，再用特征正交性还原指示函数。内层的阶是特征在乘法群中的阶。

{docstring primitiveRoot_character_indicator}

{docstring sum_characters_group_by_order}

{docstring primitiveRoot_indicator_by_character_order}

设 $`g(p)` 是最小正原根。将上式从 $`1` 加到 $`g(p)-1`，各点的指示函数都是零，于是得到区间特征和的恒等式

$$`\sum_{d\mid p-1}\frac{\mu(d)}{\varphi(d)}
       \sum_{\operatorname{ord}(\chi)=d}\sum_{1\le n<g(p)}\chi(n)=0.`

{docstring sum_character_orders_below_leastPrimitiveRoot}

# 最小二次非剩余
%%%
tag := "least-quadratic-nonresidue"
file := "least-quadratic-nonresidue"
%%%

{index}[最小二次非剩余]设 $`p` 是奇素数，记 $`N_p` 为模 $`p` 的最小正二次非剩余。模 $`p` 的平方映射在非零元上是二对一的，因而第一周期内一定有非剩余。取自然数代表中的最小值，得到 $`2\le N_p<p`。

{docstring leastQuadraticNonresidue}

{docstring leastQuadraticNonresidue_spec}

{docstring two_le_leastQuadraticNonresidue}

每个小于 $`N_p` 的非负整数都是模 $`p` 的平方。若 $`N_p=ab` 是两个更小正整数的积，$`a,b` 都是平方，乘积也是平方。因此 $`N_p` 本身必为素数。例如模 $`7` 的非零平方为 $`1,2,4`，所以 $`N_7=3`。

{docstring isSquare_of_lt_leastQuadraticNonresidue}

{docstring leastQuadraticNonresidue_prime}

在 $`1\le n<N_p` 上，Legendre 特征恒等于一，区间和恰为 $`N_p-1`。对这个和使用{ref "odd-primitive-character-sums"}[奇模本原特征和界]，得到

$$`N_p<\sqrt p\log p+1.`

{docstring legendreCharacter_eq_one_of_lt_leastQuadraticNonresidue}

{docstring leastQuadraticNonresidue_lt_sqrt_mul_log_add_one}

# 截至任意高度的二次剩余计数
%%%
tag := "quadratic-residue-counts"
file := "quadratic-residue-counts"
%%%

设 $`p` 是奇素数。记 $`R_p(X),S_p(X)` 分别为 $`1\le n\le X` 内 Legendre 符号等于 $`1,-1` 的整数个数。区间中还有 $`\lfloor X/p\rfloor` 个 $`p` 的倍数，其符号等于零。于是

$$`R_p(X)+S_p(X)=X-\lfloor X/p\rfloor,\qquad
R_p(X)-S_p(X)=\sum_{n\le X}\left(\frac np\right).`

{docstring legendreCount}

{docstring legendreCount_add_nonresidues_add_multiples}

{docstring sum_legendreCharacter_eq_count_sub}

对右边的特征和应用{ref "odd-primitive-character-sums"}[奇模 Pólya–Vinogradov 界]。两个计数与 $`(X-\lfloor X/p\rfloor)/2` 的距离都严格小于 $`\sqrt p\log p/2`。在第一个周期中取 $`X<p`，中心便是 $`X/2`。例如 $`p=7,X=10` 时，五个整数的符号为正，四个为负，余下的 $`7` 的符号为零。

{docstring abs_legendreCount_sub_lt}

{docstring legendreCount_discrepancy}

{docstring legendreCount_discrepancy_of_lt}

# 二次非剩余的素因子
%%%
tag := "nonresidue-prime-divisors"
file := "nonresidue-prime-divisors"
%%%

若一个整数的每个素因子都是模 $`p` 的平方，它们的乘积也是平方。因此每个二次非剩余 $`n` 都至少有一个素因子 $`r` 同样是非剩余。这个结论保留了素因子本身的二次特征。

{docstring exists_nonsquare_prime_dvd}

设 $`Y<N_p`，其中 $`N_p` 是{ref "least-quadratic-nonresidue"}[最小二次非剩余]。当 $`n\le X` 时，上述素因子一定满足 $`Y<r\le X`。在 $`1,\ldots,X` 中，素数 $`r` 共有 $`\lfloor X/r\rfloor` 个倍数。如果一个整数被多个素数计入，把各组的大小直接相加给出上界。记 $`S_p(X)` 为{ref "quadratic-residue-counts"}[非剩余计数]，就有

$$`S_p(X)\le \sum_{Y<r\le X\atop r\ {\rm prime}}\lfloor X/r\rfloor
             \le X\sum_{Y<r\le X\atop r\ {\rm prime}}\frac1r.`

{docstring nonresidues_subset_roughNumbersUpTo}

{docstring legendreCount_nonresidues_le_sum_div}

{docstring legendreCount_nonresidues_le_prime_harmonic}

# 用素数倒数和判定非剩余出现的位置
%%%
tag := "nonresidue-cutoffs"
file := "nonresidue-cutoffs"
%%%

设 $`X<p`，记 $`H(Y,X)=\sum_{Y<r\le X,\ r\ {\rm prime}}1/r`。若

$$`\sqrt p\log p\le X\bigl(1-2H(Y,X)\bigr),`

则 $`N_p\le Y`。事实上，{ref "quadratic-residue-counts"}[特征和给出的下界]要求非剩余个数严格大于 $`(X-\sqrt p\log p)/2`。若 $`Y<N_p`，{ref "nonresidue-prime-divisors"}[素因子计数]又说明它至多为 $`XH(Y,X)`。题设使这两个区间互不相交。

{docstring leastQuadraticNonresidue_le_of_prime_harmonic}

这个判据也可以直接用两个实截点检验。设 $`2\le y\le x`、$`\lfloor x\rfloor<p`，并取 $`L\ge\log y`。在{ref "prime-harmonic-intervals"}[素数倒数和的切线估计]中取 $`a=\sqrt e`。若

$$`\log y-\frac{\log x}{\sqrt e}\ge 4B+1,\qquad
\sqrt p\,\log p\,L\le 2\lfloor x\rfloor,`

则 $`H(y,x)\le 1/2-1/L`，从而 $`N_p\le\lfloor y\rfloor`。这里 $`B` 是同一 Mertens 余项界中的常数。

{docstring leastQuadraticNonresidue_le_of_log_cutoffs}

# Vinogradov 的最小二次非剩余界
%%%
tag := "vinogradov-nonresidue"
file := "vinogradov-nonresidue"
%%%

{index}[Vinogradov 最小二次非剩余界]对充分大的奇素数 $`p`，最小正二次非剩余满足

$$`N_p<p^{1/(2\sqrt e)}(\log p)^2.`

令 $`L=\log p`、$`x=\sqrt p\,L^2`、$`y=e^{-1}p^{1/(2\sqrt e)}L^2`。这组选取使 $`\log x/\log y` 趋于 $`\sqrt e`。更精确地，

$$`\log y-\frac{\log x}{\sqrt e}
    = 2(1-1/\sqrt e)\log L-1.`

右边趋于正无穷，因而最终超过{ref "nonresidue-cutoffs"}[有限截点判据]中的常数 $`4B+1`。另一方面，$`x<p` 最终成立，且 $`\sqrt p\,\log p\,L=x\le2\lfloor x\rfloor`。判据给出 $`N_p\le\lfloor y\rfloor`，这就得到所述的严格上界。

{docstring eventually_leastQuadraticNonresidue_lt_vinogradov}

对任意固定 $`\varepsilon>0`，充分大时有 $`(\log p)^2\le p^\varepsilon`，于是也可将上界写成 $`p^{1/(2\sqrt e)+\varepsilon}`。

{docstring eventually_leastQuadraticNonresidue_lt_rpow}

# 从特征和到 L 函数的截断误差
%%%
tag := "polya-character-truncation"
file := "polya-truncation"
%%%

设 $`P_M(s,\chi)=\sum_{n\le M}\chi(n)n^{-s}`。当 $`\chi` 非主、$`\sigma=\Re s>0` 时，这些多项式收敛到 $`L(s,\chi)`。对从 $`M+1` 开始的特征和作 Abel 求和，得到

$$`|L(s,\chi)-P_M(s,\chi)|
 \le 4\sqrt q\log q\,\frac{|s|}{\sigma}(M+1)^{-\sigma}.`

{docstring tendsto_dirichletPoly_LFunction}

{docstring norm_LFunction_sub_polynomial_polya}

这个余项也适用于 $`M=0`。在临界线上，只要 $`M+1\ge q|s|`，它就至多为 $`8\sqrt{|s|}\log q`。

{docstring norm_LFunction_sub_polynomial_critical}

对有限和求导会给每个系数添上 $`-\log n`。为估计导数余项，在以 $`s` 为中心、半径 $`(4+\log(M+1))^{-1}` 的圆上使用上面的截断界。圆上 $`(M+1)^{-\Re z}` 至多为中心值的 $`e` 倍，因此 Cauchy 估计只多付出一个对数因子。{ref "critical-pointwise-character-means"}[固定高度的特征均方]将这个误差与有限多项式的均方合并。

{docstring norm_deriv_LFunction_sub_polynomial_critical}

# 既约剩余类上的特征除数和
%%%
tag := "coprime-character-divisor-sum"
file := "coprime-character-divisor-sum"
%%%

设 $`\chi` 为模 $`q` 的 Dirichlet 特征。在所有与 $`q` 互素的正整数上，考察

$$`D_\chi(x)=\sum_{\substack{n\le x\\(n,q)=1}}\ \sum_{d\mid n}\chi(d).`

若 $`\chi_0` 是模 $`q` 的主特征，则每个系数等于 Dirichlet 卷积 $`(\chi*\chi_0)(n)`。当某个素数同时整除 $`n` 和 $`q` 时，每个分解 $`n=dm` 中至少有一个特征因子为零。

{docstring coprimeCharacterDivisorSum}

{docstring character_convolution_principal}

{docstring coprimeCharacterDivisorSum_eq_convolution}

按 $`d\le\sqrt x` 或 $`m\le\sqrt x` 拆开乘积条件 $`dm\le x`，第二项可只保留 $`d>\sqrt x` 的特征尾和。这样既避免重复计数，也保留了非主特征的抵消。

{docstring coprimeCharacterDivisorSum_hyperbola}

# 主特征在实截点的密度误差
%%%
tag := "principal-summatory-density"
file := "principal-summatory-density"
%%%

主特征 $`\chi_0(n)` 是与模数 $`q` 互素的整数的指示函数，其密度为 $`\delta_q=\varphi(q)/q\le1`。对实数 $`t\ge0`，计数实际截至 $`\lfloor t\rfloor`。把主项中的整数截点替换成 $`t` 至多增加一的误差，从而

$$`\left|\sum_{n\le t}\chi_0(n)-\delta_q t\right|\le2\sqrt q+1.`

{docstring norm_principal_density_le_one}

{docstring norm_partialSum_principal_sub_density_le}

# 互素条件下特征除数和的平均值
%%%
tag := "coprime-character-divisor-mean"
file := "coprime-character-divisor-mean"
%%%

设 $`\chi\ne\chi_0`。对{ref "coprime-character-divisor-sum"}[既约剩余类上的特征除数和]，每单位长度的平均为

$$`\lim_{x\to\infty}\frac{D_\chi(x)}x=\frac{\varphi(q)}q L(1,\chi).`

这里分母是所有正整数的截点 $`x`。主项中的密度来自{ref "principal-summatory-density"}[主特征的部分和]，一次 L 值来自条件收敛的调和特征级数。

{docstring tendsto_coprimeCharacterDivisorSum_div}

{ref "convolution-linear-mean-remainder"}[双曲线法的余项估计]还给出有效常数。对每个 $`x\ge1`，

$$`\left|D_\chi(x)-\frac{\varphi(q)}q L(1,\chi)x\right|\le(1+2\sqrt q+12\sqrt q\log q)\sqrt x.`

{docstring norm_coprimeCharacterDivisorSum_sub_main_le}

# 平方根权的特征卷积
%%%
tag := "square-root-character-convolution"
file := "square-root-character-convolution"
%%%

{index}[特征卷积]设 $`a_\chi(n)=\sum_{d\mid n}\chi(d)`，考察带有实截点的和 $`A_\chi(x)=\sum_{1\le n\le x}a_\chi(n)/\sqrt n`。把 $`n` 写成 $`dm`，权重相应分解为 $`\chi(d)/\sqrt d` 和 $`1/\sqrt m`。

{docstring rootWeightedZetaMul}

{docstring zetaMul_mul_reciprocalRoot}

记 $`U=\sqrt x`，$`W(y)=\sum_{1\le n\le y}1/\sqrt n`，$`T(y)=\sum_{1\le n\le y}\chi(n)/\sqrt n`。先取 $`d\le U` 的点，再取 $`m\le U` 且 $`d>U` 的点，双曲线下的每个正整点恰好出现一次。因此

$$`A_\chi(x)=\sum_{d\le U}\frac{\chi(d)}{\sqrt d}W(x/d)+\sum_{m\le U}\frac{T(x/m)-T(U)}{\sqrt m}.`

{docstring rootWeightedZetaMul_hyperbola}

若 $`\chi^2=1`，系数 $`a_\chi(n)` 都是非负实数，且每个平方处都有 $`a_\chi(k^2)\ge1`。仅保留平方项就得到 $`\Re A_\chi(x)\ge\sum_{k\le\sqrt x}1/k\ge\log\sqrt x`，所以 $`A_\chi(x)` 的实部趋于正无穷。

{docstring log_sqrt_le_rootWeightedZetaMul}

{docstring tendsto_rootWeightedZetaMul_re}

# 特征卷积的主项与正性
%%%
tag := "square-root-character-mean"
file := "square-root-character-mean"
%%%

沿用{ref "square-root-character-convolution"}[平方根权卷积]的记号。若 $`\chi` 是模 $`q\ge2` 的非主特征，则对每个 $`x\ge1` 有

$$`\left|A_\chi(x)-2\sqrt x\,L(1,\chi)\right|\le 1+4\sqrt q\log q\,(|C|+4),\qquad C=\lim_{y\to\infty}\bigl(W(y)-2\sqrt y\bigr).`

{docstring norm_rootWeightedZetaMul_sub_main_le}

为什么误差能有界？写 $`U=\sqrt x`。在双曲线分拆的第一项中取 $`W(x/d)=2\sqrt{x/d}+C+E(x/d)`，其中 $`|E(y)|\le1/\sqrt y`。误差乘以 $`1/\sqrt d` 后，每项至多 $`1/\sqrt x`，一共至多有 $`U` 项。常数项是 $`C\,T(U)`，由特征和的抵消控制。

{docstring norm_partialSum_reciprocalRoot_sub_le}

{docstring norm_partialSum_char_root_le}

主项含有 $`\sum_{d\le U}\chi(d)/d`。将它补到 $`L(1,\chi)` 时的余项为 $`O_q(1/U)`。同时，第二个双曲线和中的 $`T(x/m)-T(U)` 一致地为 $`O_q(1/\sqrt U)`，与 $`W(U)\le2\sqrt U` 配合，也只产生有界误差。

{docstring norm_LFunction_one_sub_harmonic_le}

{docstring norm_partialSum_char_root_sub_le}

{docstring rootWeightedZetaMul_sub_main_isBigO}

对实非主特征，平方项给出的下界 $`\log\sqrt x` 趋于无穷。如果主项的实部系数非正，整个和的实部就会有上界。于是 $`\Re L(1,\chi)>0`。

{docstring re_LFunction_one_pos_of_rootWeighted}

# 倍增法与半周期特征和
%%%
tag := "character-half-period"
file := "character-half-period"
%%%

{index}[半周期特征和]把模 $`q` 的剩余类写成 $`0\le a<q`，记 $`T=\sum_a a\chi(a)`，$`H=\sum_{0\le 2a<q}\chi(a)`。$`T` 中使用最小非负代表元，因此将 $`a` 换成 $`2a\bmod q` 时必须保留越过模数的一项。

{docstring characterResidueMoment}

{docstring characterLowerHalfSum_eq_range}

当 $`2` 在模 $`q` 下可逆且 $`\sum_a\chi(a)=0` 时，倍增置换全部剩余类。在上半区间 $`2a\ge q` 内，新的代表元等于 $`2a-q`。这个区间上的特征和是 $`-H`，所以

$$`T=\chi(2)(2T+qH).`

{docstring characterResidueMoment_double}

若 $`\chi(2)^2=1`，两边乘以 $`\chi(2)` 后可解出 $`qH=(\chi(2)-2)T`。这个恒等式在任意交换环中成立，因而可以直接用于整数值的二次特征。

{docstring characterLowerHalfSum_mul_modulus}

# Legendre 一次矩的符号与奇偶性
%%%
tag := "legendre-first-moment"
file := "legendre-first-moment"
%%%

取奇素数 $`p\equiv3\pmod4`，记 $`T_p=\sum_{n=1}^{p-1}n\bigl(\frac np\bigr)`。这是一个负奇数。符号来自{ref "legendre-special-values"}[二次特征在一处的精确值]与{ref "square-root-character-mean"}[实特征的正性]，奇偶性则可直接在有限和上看出。

{docstring legendreFirstMoment}

{docstring legendreFirstMoment_eq_sum}

由于 $`L(1,\chi_p)=-\pi T_p/(p\sqrt p)>0`，必有 $`T_p<0`。

{docstring legendreFirstMoment_neg}

每个非零剩余类的 Legendre 符号为 $`1` 或 $`-1`，在模二下都等于 $`1`。所以 $`T_p\equiv1+2+\cdots+(p-1)=p(p-1)/2\pmod2`。当 $`p\equiv3\pmod4` 时，右端是奇数。例如 $`p=7` 时，正号出现在 $`1,2,4`，故 $`T_7=1+2-3+4-5-6=-7`。

{docstring legendreFirstMoment_odd}

# 半区间中二次剩余较多
%%%
tag := "quadratic-residue-excess"
file := "quadratic-residue-excess"
%%%

{index}[二次剩余的偏差]取奇素数 $`p`，记 $`H_p=\sum_{1\le a\le(p-1)/2}\bigl(\frac ap\bigr)`。它等于区间 $`1\le a<p/2` 内的二次剩余数减去非剩余数。整个约化剩余系中两者各占一半，半区间中则可能不同。

{docstring quadraticResidueExcess_eq_sum}

{docstring quadraticResidueExcess_eq_card_sub}

由{ref "character-half-period"}[倍增恒等式]，$`pH_p=(\chi_p(2)-2)T_p`。若 $`p\equiv3\pmod4`，{ref "legendre-first-moment"}[一次矩] $`T_p` 为负数，而 $`\chi_p(2)-2` 只能是 $`-1` 或 $`-3`，故 $`H_p>0`。对 $`p=7`，下半区间的 $`1,2` 是二次剩余，$`3` 是非剩余，因此 $`H_7=1`。

{docstring quadraticResidueExcess_mul_prime}

{docstring quadraticResidueExcess_pos}

{docstring card_nonresidues_lt_card_residues_lower_half}

用 $`H_p` 消去 $`T_p`，便得到只使用下半区间的特殊值公式

$$`L(1,\chi_p)=\frac{\pi H_p}{\sqrt p\,(2-\chi_p(2))}.`

{docstring legendre_LFunction_one_eq_excess}

# 两条有限特征多项式的乘积
%%%
tag := "products-of-two-short-character-polynomials"
file := "products-of-two-short-character-polynomials"
%%%

将长度为 $`U,V` 的两个特征多项式相乘，乘法性把 $`\chi(m)\chi(n)` 化为 $`\chi(mn)`。按 $`k=mn` 重排后，乘积成为长度 $`UV` 的单个特征多项式，第 $`k` 项的系数只对 $`m\le U,n\le V` 的有序因子对求和。公式对所有复数 $`s` 成立。

{docstring AnalyticNumberTheory.DirichletLFunctions.intervalCharacterPolynomial_product}

# 非主特征的临界线 Perron 反演
%%%
tag := "critical-character-perron-inversion"
file := "critical-perron-inversion"
%%%

设 $`\chi` 是模 $`q\ge2` 的非主特征。{ref "polya-character-truncation"}[Pólya–Vinogradov 余项]在空截断处就给出 $`|L(s,\chi)|\le16\sqrt q\log q\,|s|`，条件为 $`\Re s\ge1/4`。在半径 $`1/4` 的圆上使用 Cauchy 估计，得到 $`\Re s\ge1/2` 时 $`L` 和 $`L'` 的统一线性增长界。

{docstring norm_LFunction_deriv_halfPlane_linear}

令 $`s=1/2+it`。{ref "critical-pointwise-character-means"}[特征均方的绝对可积性]也控制其中每个非主特征。结合{ref "log-perron-contour-shift"}[对数 Perron 移线公式]，对每个 $`x>0` 有

$$`\sum_{n\le x}\chi(n)(\log n)^j\log(x/n)=\frac1{2\pi}
\int_{\mathbb R}(-1)^j L^{(j)}(s,\chi)\frac{x^s}{s^2}\,dt\qquad(j=0,1).`

求导时 $`n^{-s}` 的导数带一个负号，因此正的 $`\log n` 权对应 $`-L'`。两式包括非原始特征，也包括 $`x<1` 时的空和。

{docstring integrable_nonprincipal_critical_logPerron}

{docstring nonprincipal_critical_logPerron_inversion}
