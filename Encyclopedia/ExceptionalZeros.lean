import AnalyticNumberTheory.DirichletLFunctions.EffectiveRealZero
import AnalyticNumberTheory.DirichletLFunctions.RealZeroRepulsion
import AnalyticNumberTheory.DirichletLFunctions.TrigonometricLogDerivatives
import AnalyticNumberTheory.DirichletLFunctions.StechkinIndividualZeros
import AnalyticNumberTheory.DirichletLFunctions.ComplexZeroInequality
import AnalyticNumberTheory.DirichletLFunctions.ExplicitComplexZeroFree
import AnalyticNumberTheory.DirichletLFunctions.StechkinConductorTransfer
import AnalyticNumberTheory.DirichletLFunctions.StechkinLogDerivative
import AnalyticNumberTheory.DirichletLFunctions.ArchimedeanRealPart
import AnalyticNumberTheory.DirichletLFunctions.StechkinZeroSum
import AnalyticNumberTheory.DirichletLFunctions.ExceptionalConductorSpacing
import AnalyticNumberTheory.DirichletLFunctions.FamilyZeroRepulsion
import AnalyticNumberTheory.DirichletLFunctions.RealAxisZeroPoles
import AnalyticNumberTheory.DirichletLFunctions.ExplicitExceptionalRealZero
import AnalyticNumberTheory.DirichletLFunctions.LowRealCharacterZeros
import AnalyticNumberTheory.DirichletLFunctions.ShiftedPrincipalPole
import AnalyticNumberTheory.DirichletLFunctions.RealCharacterZeroHeight
import AnalyticNumberTheory.DirichletLFunctions.ExplicitLogarithmicZeroFree
import AnalyticNumberTheory.DirichletLFunctions.ExceptionalConductorLowerBound
import AnalyticNumberTheory.DirichletLFunctions.RealZeroValueBound
import AnalyticNumberTheory.AnalyticTools.LogarithmicConductorInversion
import AnalyticNumberTheory.DirichletLFunctions.ArithmeticConductorGap
import AnalyticNumberTheory.DirichletLFunctions.QuadraticValueConstants
import AnalyticNumberTheory.DirichletLFunctions.CharacterLandauDisks
import AnalyticNumberTheory.DirichletLFunctions.DiskZeroCriterion
import AnalyticNumberTheory.DirichletLFunctions.VinogradovKorobovZeroFree
import AnalyticNumberTheory.DirichletLFunctions.HybridZeroFreeRegion
import AnalyticNumberTheory.DirichletLFunctions.ConductorVinogradovRegion
import AnalyticNumberTheory.DirichletLFunctions.GrowthProfileDisks
import AnalyticNumberTheory.DirichletLFunctions.GrowthZeroFreeAtHeight
import AnalyticNumberTheory.DirichletLFunctions.PrimitiveGrowthZeroFreeRegion
import AnalyticNumberTheory.DirichletLFunctions.ExceptionalZeroWindow
import AnalyticNumberTheory.DirichletLFunctions.ExceptionalHadamardConstant
import AnalyticNumberTheory.DirichletLFunctions.FamilyHadamardConstants
import AnalyticNumberTheory.DirichletLFunctions.GoldfeldSignPoint
import AnalyticNumberTheory.DirichletLFunctions.FourCharacterRiesz
import AnalyticNumberTheory.DirichletLFunctions.GoldfeldContour
import AnalyticNumberTheory.DirichletLFunctions.GoldfeldLineBounds
import AnalyticNumberTheory.DirichletLFunctions.GoldfeldResidueLowerBound
import AnalyticNumberTheory.DirichletLFunctions.GoldfeldArithmeticCutoff
import AnalyticNumberTheory.DirichletLFunctions.GoldfeldResidueFamily
import AnalyticNumberTheory.DirichletLFunctions.GoldfeldSiegel
import AnalyticNumberTheory.DirichletLFunctions.LogPowerConductorGap
import VersoManual

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open AnalyticNumberTheory.DirichletLFunctions

#doc (Manual) "例外实零点与 Deuring–Heilbronn 排斥" =>
%%%
tag := "real-zero-repulsion"
file := "real-zero-repulsion"
%%%

{index}[Deuring–Heilbronn 现象]若一个实原特征的 L 函数有非常接近一的实零点，另一个实原特征的实零点便受到限制。设两个不同的非主实原特征的导子分别为 $`q_1,q_2`，其 L 函数分别有实零点 $`\alpha,\beta`，且 $`\beta\ge3/4`。令 $`L=\log(q_1q_2+2)`。库中证明存在绝对正常数 $`C,K`，使

$$`1-\beta\ \ge\ \frac{1}{KL}\log\frac{1}{C(1-\alpha)L^5}.`

当 $`C(1-\alpha)L^5<1` 时，右端为正。固定两个导子，$`\alpha` 越接近一，另一零点与一的距离下界越大。

{docstring real_zero_repulsion_logarithmic}

证明对含有四个 L 因子的 Dirichlet 级数利用系数的非负性，并把 $`L(1,\chi)` 的大小与 $`1-\alpha` 联系起来。

{docstring norm_LFunction_one_le_real_zero_gap}

# 例外导子的幂次间隔
%%%
tag := "exceptional-conductor-power-gaps"
file := "exceptional-conductor-power-gaps"
%%%

若两个不同的实原特征分别有实零点 $`\beta_1,\beta_2`，则 $`\min(\beta_1,\beta_2)<1-b/\log(q_1q_2)`，其中 $`b>0` 为绝对常数。这个双特征不等式还限制了例外导子出现的频率。设 $`q_1<q_2`，且
$$`1-\beta_j\le \frac b{(k+1)\log q_j}\qquad(j=1,2).`
若 $`q_2\le q_1^k`，便有 $`\log(q_1q_2)\le(k+1)\log q_1`，与前面的严格不等式矛盾。因此 $`q_2>q_1^k`。取 $`k=2`，即可得到连续例外导子的平方间隔。

{docstring AnalyticNumberTheory.DirichletLFunctions.landau_two_characters_log_product}

{docstring AnalyticNumberTheory.DirichletLFunctions.exceptional_conductors_power_gap}

# Stechkin 差分与选定零点
%%%
tag := "stechkin-selected-zeros"
file := "stechkin-selected-zeros"
%%%

给定原始特征，设 $`D_\chi=\xi'_\chi/\xi_\chi`，其中 $`\xi_\chi` 含导子幂和伽马因子。固定 $`s=\sigma+it`，在同一高度取 Stechkin 移位点 $`s_1`。从非平凡零点中选取有限多项，每个零点 $`\rho` 可选 $`w_\rho` 次，至多取其重数。则
$$`\sum_\rho w_\rho\!\left(\Re\frac1{s-\rho}-4\right)\le\Re D_\chi(s)-\frac1{\sqrt5}\Re D_\chi(s_1).`
证明把所有未选的零点与其关于临界线的反射配对。成对的差分非负，移位点与临界带相距至少二分之一，因而每个选中的零点只需扣除一个绝对常数。

{docstring AnalyticNumberTheory.DirichletLFunctions.stechkinPoint}

{docstring AnalyticNumberTheory.DirichletLFunctions.stechkin_selected_zeros_le}

# 完成函数对数导数的首项
%%%
tag := "archimedean-conductor-logarithm"
file := "archimedean-conductor-logarithm"
%%%

在固定竖带 $`1\le\sigma\le B` 内，完成函数和普通函数的对数导数之差满足
$$`\Re\left(\frac{\xi_\chi'}{\xi_\chi}(s)-\frac{L'}L(s,\chi)\right)=\frac12\log(q(|t|+2))+O_B(1).`
将 $`\psi(z)=\Gamma'(z)/\Gamma(z)` 的大高度估计与低高度紧集上的连续性合并，余项便能覆盖 $`t=0`。另一方面，每个闭半平面 $`\sigma\ge a>1` 上的普通对数导数均有与特征无关的常数界。

{docstring AnalyticNumberTheory.AnalyticTools.Gamma.abs_re_digamma_sub_log_one_add_height}

{docstring AnalyticNumberTheory.DirichletLFunctions.norm_logDeriv_LFunction_closed_halfPlane}

{docstring AnalyticNumberTheory.DirichletLFunctions.abs_re_completion_sub_half_log_height}

# 保留指定零点的显式导子系数
%%%
tag := "stechkin-primitive-logarithmic-derivative"
file := "stechkin-primitive-logarithmic-derivative"
%%%

记 $`\alpha=(1-1/\sqrt5)/2=(5-\sqrt5)/10`。对任意原始非主特征、任意 $`\sigma>1` 和有限组选定的非平凡零点，设 $`m=\sum_\rho w_\rho` 为所选总重数。则
$$`-\Re\frac{L'}L(s,\chi)\le\alpha\log(q(|t|+2))-\sum_\rho w_\rho\Re\frac1{s-\rho}+4m+C,`
其中 $`C` 是绝对常数。移位后的实部超过 $`3/2`，普通对数导数在那里一致有界。两个完成函数的导子首项相减，留下系数 $`\alpha`。取空集即得到不挑选零点时的界。

{docstring AnalyticNumberTheory.DirichletLFunctions.stechkinLogCoefficient}

{docstring AnalyticNumberTheory.DirichletLFunctions.stechkin_neg_re_logDeriv_primitive}

{docstring AnalyticNumberTheory.DirichletLFunctions.stechkin_neg_re_logDeriv_primitive_no_zeros}

# 一般特征的 Stechkin 导子界
%%%
tag := "stechkin-logarithmic-derivative-at-any-level"
file := "stechkin-logarithmic-derivative-at-any-level"
%%%

设非主特征 $`\chi` 的模数为 $`q`，导子为 $`f`。开临界带中的零点位置和重数都与诱导它的原特征相同，故 Stechkin 估计中的指定零点可以逐个传递。对于 $`\sigma>1`，
$$`-\Re\frac{L'}L(s,\chi)\le\alpha\log(f(|t|+2))-\sum_\rho w_\rho\Re\frac1{s-\rho}+4\sum_\rho w_\rho+2\log\log(q+2)+O(1).`
模数只在双对数误差中出现，主项保留实际导子。

{docstring AnalyticNumberTheory.DirichletLFunctions.criticalStripZerosL_eq_primitiveCharacter}

{docstring AnalyticNumberTheory.DirichletLFunctions.stechkin_neg_re_logDeriv_conductor}

# 非负三角多项式与对数导数
%%%
tag := "trigonometric-logarithmic-derivatives"
file := "trigonometric-logarithmic-derivatives"
%%%

如果 $`P(\theta)=\sum_k a_k\cos(k\theta)` 在单位圆上非负，给欧拉乘积的每一个素数幂项乘以这个权，就得到
$$`\sum_k a_k\left(-\Re\frac{L'}L(\sigma+ikt,\chi^k)\right)\ge0\qquad(\sigma>1).`
常数项对应同一模数下的主特征。取 $`P(\theta)=(1+\sqrt2\cos\theta)^2`，由二倍角公式得到权 $`2,\,2\sqrt2,\,1`。

{docstring AnalyticNumberTheory.DirichletLFunctions.trigonometric_neg_logDeriv_nonneg}

{docstring AnalyticNumberTheory.DirichletLFunctions.two_sqrt_eight_one_neg_logDeriv_nonneg}

# 在零点的高度保留一项
%%%
tag := "individual-zero-poles"
file := "individual-zero-poles"
%%%

设非主特征在 $`\rho=\beta+i\gamma` 处有一个非平凡零点。在 $`s=\sigma+i\gamma`，两点之差是实数，因此从对数导数的上界中恰可扣去 $`1/(\sigma-\beta)`。每个零点的解析重数至少为一，所以这个步骤对重零点同样有效。省略所选零点后，同一个绝对常数给出整个位于 $`\sigma>1` 的半平面的上界。

{docstring AnalyticNumberTheory.DirichletLFunctions.one_le_order_LFunction_zero}

{docstring AnalyticNumberTheory.DirichletLFunctions.stechkin_logDeriv_zero_or_single}

# 非实特征零点的极点不等式
%%%
tag := "complex-character-pole-inequality"
file := "complex-character-pole-inequality"
%%%

设 $`\chi^2\ne1`，$`L(\beta+i\gamma,\chi)=0` 且 $`0<\beta<1`。令 $`a=2\sqrt2`、$`\alpha=(1-1/\sqrt5)/2`、$`Y=q(|\gamma|+2)`。在 $`1<\sigma\le2` 上有
$$`\frac a{\sigma-\beta}\le\frac2{\sigma-1}+(a+1)\alpha\log Y+O(1+\log\log(q+2)).`
三角多项式中的两个非平凡频率分别给出 $`\chi` 和 $`\chi^2`。后者也是非主特征，故两者的导子对数都可乘以 $`\alpha`。隐常数与模数和高度无关。

{docstring AnalyticNumberTheory.DirichletLFunctions.complex_character_zero_pole_inequality}

# 非实特征的显式无零区域
%%%
tag := "explicit-nonreal-character-zero-free-region"
file := "explicit-nonreal-character-zero-free-region"
%%%

令 $`Y=q(|t|+2)`。存在绝对阈值 $`Y_0`，使任一非实特征 $`\chi\bmod q` 在 $`Y\ge Y_0` 时满足
$$`L(\sigma+it,\chi)\ne0\qquad\left(\sigma\ge1-\frac{67}{1000\log Y}\right).`
这里 $`67/1000>1/15`，边界也包含在内。阈值同时适用于原特征和诱导特征，既可由增大模数达到，也可由增大高度达到。

在一个假定的零点高度，取测试横坐标 $`1+(7/20)/\log Y`。对充分大的 $`Y`，极点不等式中的双对数误差至多为 $`(\log Y)/1000`。除以 $`\log Y` 后，矛盾来自具体的不等式
$$`\frac{2\sqrt2}{7/20+67/1000}>\frac2{7/20}+(2\sqrt2+1)\alpha+\frac1{1000}.`

{docstring AnalyticNumberTheory.DirichletLFunctions.loglog_level_le_analytic_conductor}

{docstring AnalyticNumberTheory.DirichletLFunctions.stechkinLogCoefficient_le}

{docstring AnalyticNumberTheory.DirichletLFunctions.complex_character_explicit_zero_free}

# 同时保留两个零点的极点
%%%
tag := "real-axis-poles-of-two-zeros"
file := "real-axis-poles-of-two-zeros"
%%%

在实点 $`\sigma>1` 估计对数导数时，零点 $`\rho=\beta+i\gamma` 贡献的极点实部为
$$`P_\sigma(\rho)=\frac{\sigma-\beta}{(\sigma-\beta)^2+\gamma^2}.`
给定同模数的两个非主实特征，各从中选取一个零点。若它们来自同一特征，可以选取两个不同的位置，也可以选取一个重数至少为二的零点两次。两项之和至多是 $`1/(\sigma-1)+k\alpha\log q+O(1+\log\log(q+2))`，其中 $`1<\sigma\le2`。同一特征有 $`k=1`，不同特征有 $`k=3`。后一种情形利用 $`\chi,\psi,\chi\psi` 都是非主特征。

{docstring AnalyticNumberTheory.DirichletLFunctions.realAxisZeroPole}

{docstring AnalyticNumberTheory.DirichletLFunctions.realAxisZeroPole_eq}

{docstring AnalyticNumberTheory.DirichletLFunctions.real_character_pair_pole_inequality}

# 固定模数下例外实零点的显式区间
%%%
tag := "explicit-fixed-level-exceptional-real-zero"
file := "explicit-fixed-level-exceptional-real-zero"
%%%

固定充分大的模数 $`q`。考察模 $`q` 的全部实特征，把各自的实零点按重数计入。在区间
$$`1-\frac{23}{250\log q}\le\beta<1`
中，合计至多有一个零点。若它存在，它来自唯一的非主实特征，且重数为一。这里 $`23/250>1/11`。

取 $`\sigma=1+1/\log q`。如果区间内有两个零点，每个极点至少贡献 $`(\log q)/(1+23/250)`。即使采用两个不同特征给出的系数 $`3\alpha`，仍有 $`2/(1+23/250)>1+3\alpha+1/1000`，从而得到矛盾。

{docstring AnalyticNumberTheory.DirichletLFunctions.eventually_loglog_level_le_log}

{docstring AnalyticNumberTheory.DirichletLFunctions.principal_LFunction_real_nonzero}

{docstring AnalyticNumberTheory.DirichletLFunctions.fixed_level_explicit_exceptional_real_zero}

# 实特征的低高度无零矩形
%%%
tag := "explicit-low-real-character-rectangle"
file := "explicit-low-real-character-rectangle"
%%%

对充分大的 $`q`，把实轴上的例外区间扩展为矩形
$$`1-\frac{23}{250\log q}\le\Re s<1,\qquad |\Im s|\le\frac{3}{5\log q}.`
所有模 $`q` 的实特征在这个矩形中合计至多有一个零点。它只能是实轴上的单零点。若有非实零点，共轭对称性会给出第二个零点。两者在实测试点处的极点贡献相等，已经超过同一特征的对数导数上界。主特征的有限欧拉因子在右半平面不为零，故在任何固定高度区间，它还与所有其他模数的主特征共享一条无零带。

{docstring AnalyticNumberTheory.DirichletLFunctions.principal_LFunction_bounded_height_zero_free}

{docstring AnalyticNumberTheory.DirichletLFunctions.real_character_low_rectangle_zero_is_real}

{docstring AnalyticNumberTheory.DirichletLFunctions.fixed_level_low_rectangle_unique}

# 实特征的二倍高度极点
%%%
tag := "twice-shifted-principal-pole"
file := "twice-shifted-principal-pole"
%%%

实特征满足 $`\chi^2=\chi_0`。因此在零点 $`\beta+i\gamma` 的高度应用三角多项式时，二倍频率会碰到主特征。令 $`L=\log(q(|\gamma|+2))`、$`a=2\sqrt2`。对任意 $`\varepsilon>0`，在 $`L` 足够大时有
$$`\frac a{\sigma-\beta}\le\frac2{\sigma-1}+a\alpha L+\frac{\sigma-1}{(\sigma-1)^2+4\gamma^2}+\varepsilon L\qquad(1<\sigma\le2).`
保留极点的实部，可以同时处理接近实轴的零点和远离实轴的零点。

{docstring AnalyticNumberTheory.DirichletLFunctions.real_character_shifted_pole_inequality}

# 靠近一线的零点高度
%%%
tag := "scaled-height-of-near-one-real-character-zeros"
file := "scaled-height-of-near-one-real-character-zeros"
%%%

在 $`\sigma=1+7/(20L)` 处测试。若 $`|\gamma|L\ge3/5`，二倍高度的主特征极点至多贡献 $`L/4`。代回极点不等式，便排除了 $`\beta\ge1-67/(1000L)` 的零点。因此，实非主特征在这条带内的零点必须满足 $`|\gamma|L<3/5`。

{docstring AnalyticNumberTheory.DirichletLFunctions.real_character_near_one_zero_height}

# 全体狄利克雷特征的显式无零区域
%%%
tag := "uniform-explicit-dirichlet-zero-free-region"
file := "uniform-explicit-dirichlet-zero-free-region"
%%%

设 $`Y=q(|t|+2)`。存在绝对阈值，使 $`Y` 超过该阈值后，任何特征在
$$`\sigma\ge1-\frac{67}{1000\log Y}`
中的零点都只能是非主实特征的实单零点，主特征在一处的极点除外。常数满足 $`67/1000>1/15`，边界也在定理范围内。

固定一个充分大的模数，合并模该数的全部特征时，整条带内合计至多有一个零点。证明先用二倍高度估计把实特征的候选零点压入低高度矩形，再应用该矩形内的唯一性。

{docstring AnalyticNumberTheory.DirichletLFunctions.dirichlet_explicit_zero_free_region}

{docstring AnalyticNumberTheory.DirichletLFunctions.fixed_level_explicit_strip_unique}

# 例外导子的有效下界
%%%
tag := "effective-lower-bound-for-exceptional-conductors"
file := "effective-lower-bound-for-exceptional-conductors"
%%%

设 $`f` 为非主实特征的原始导子。如果 $`\beta>0` 是实零点，把特征升模所增加的 Euler 因子在 $`\beta` 处均非零。因此零点与一的距离至少为 $`1/(12960\sqrt f\log^3(f+2))`。

现在固定 $`A>0`，只保留满足 $`1-\beta\le A/\log X` 的零点。只要 $`\log X\ge3`，它们的导子就满足
$$`f\ \ge\ \frac{(\log X)^2}{\max(1,349920A)^2(\log\log X)^6}.`
当 $`f<(\log X)^2` 时，估计 $`\log(f+2)\le3\log\log X` 给出分母中的六次幂。

{docstring AnalyticNumberTheory.DirichletLFunctions.effective_real_zero_conductor_gap}

{docstring AnalyticNumberTheory.DirichletLFunctions.exceptional_conductor_effective_lower_bound}

# 由一点处的函数值估计实零点
%%%
tag := "explicit-real-zero-value-comparison"
file := "explicit-real-zero-value-comparison"
%%%

对于任一非主特征，若 $`L(\beta,\chi)=0` 且 $`\beta` 为实数，则
$$`|L(1,\chi)|\le 72\log^2(q+2)(1-\beta).`
当 $`1-\beta\le1/(4\log(q+2))` 时，在 $`[\beta,1]` 上积分导数界即可。距离更远时，直接使用 $`|L(1,\chi)|\le2\log(q+2)`。代入任意已知的函数值下界，即可得到同一个模数下的零点间隔。

{docstring AnalyticNumberTheory.DirichletLFunctions.norm_LFunction_one_le_real_zero_gap_explicit}

{docstring AnalyticNumberTheory.DirichletLFunctions.real_zero_gap_of_value_lower_bound}

# 从零点间隔反推导子大小
%%%
tag := "inverting-a-logarithmic-conductor-bound"
file := "inverting-a-logarithmic-conductor-bound"
%%%

设 $`k` 为非负整数。若 $`1-\beta` 同时不小于 $`1/(C\sqrt f\log^k(f+2))` 且不大于 $`A/\log X`，在 $`\log X\ge3` 时有
$$`f\ge\frac{(\log X)^2}{\max(1,3^k C A)^2(\log\log X)^{2k}}.`
在 $`f<(\log X)^2` 的情形，$`\log(f+2)\le3\log\log X` 给出取平方前的估计。这个实数不等式可直接用于不同来源的零点间隔。

{docstring AnalyticNumberTheory.AnalyticTools.conductor_lower_bound_of_logarithmic_gap}

# 实零点与一的算术间隔
%%%
tag := "quadratic-zero-gap-by-primitive-conductor"
file := "quadratic-zero-gap-by-primitive-conductor"
%%%

奇偶两类原始实特征的算术公式给出共同下界 $`L(1,\chi)\ge1/(8\sqrt f)`，其中 $`f` 为导子。在实轴上应用导数估计，任一正实零点满足
$$`1-\beta\ge\frac1{576\sqrt f\,\log^2(f+2)}.`
升模增加的 Euler 因子在正实轴上非零，故这个间隔也适用于由该原始特征诱导的特征。

若 $`1-\beta\le A/\log X` 且 $`\log X\ge3`，便得 $`f\ge(\log X)^2/(\max(1,5184A)^2(\log\log X)^4)`。

{docstring AnalyticNumberTheory.DirichletLFunctions.real_primitive_value_lower_bound_sqrt}

{docstring AnalyticNumberTheory.DirichletLFunctions.real_primitive_arithmetic_zero_gap}

{docstring AnalyticNumberTheory.DirichletLFunctions.real_zero_arithmetic_conductor_gap}

{docstring AnalyticNumberTheory.DirichletLFunctions.exceptional_conductor_arithmetic_lower_bound}

# 二次特征零点间隔中的 π 常数
%%%
tag := "pi-bound-for-quadratic-zero-gaps"
file := "pi-bound-for-quadratic-zero-gaps"
%%%

奇偶两种取值公式共同给出 $`L(1,\chi)\ge\pi/(12\sqrt f)`，其中 $`\chi` 为导子 $`f` 的非主原始实特征。若它诱导出的任一实特征有正实零点 $`\beta`，则
$$`1-\beta\ge \frac{\pi}{864\sqrt f\,\log^2(f+2)}.`
因而当 $`1-\beta\le A/\log X` 且 $`\log X\ge3` 时，有
$$`f\ge\frac{(\log X)^2}{\max(1,7776A/\pi)^2(\log\log X)^4}.`

{docstring AnalyticNumberTheory.DirichletLFunctions.real_primitive_value_pi_lower_bound}

{docstring AnalyticNumberTheory.DirichletLFunctions.real_zero_conductor_pi_gap}

{docstring AnalyticNumberTheory.DirichletLFunctions.exceptional_conductor_pi_lower_bound}

# 由圆盘上的增长控制一个零点
%%%
tag := "landau-disks-for-dirichlet-characters"
file := "landau-disks-for-dirichlet-characters"
%%%

设 $`\beta+it` 是 $`L(s,\chi)` 的零点。在 $`1+h+it` 和 $`1+h+2it` 附近分别估计 $`L(s,\chi)` 和 $`L(s,\chi^2)`。用圆心处的函数值归一化，设两个半径 $`R` 的圆周上函数的模均不超过 $`M`。Landau 引理与三角多项式 $`3+4\cos v+\cos(2v)` 的非负性给出
$$`\frac{4}{1+h-\beta}\le \frac3h+3C+\frac{20}{R}\log M.`
这里 $`C` 控制实轴上 $`-\zeta'/\zeta` 的正则部分，所计零点须满足 $`1+h-\beta\le R/2`。

{docstring AnalyticNumberTheory.DirichletLFunctions.LFunctionDiskBound}

{docstring AnalyticNumberTheory.DirichletLFunctions.LFunction_disk_bound_of_harmonic_strip}

{docstring AnalyticNumberTheory.DirichletLFunctions.LFunction_disk_bound_of_strip_norm}

{docstring AnalyticNumberTheory.DirichletLFunctions.LFunction_local_zero_inequality}

# 用两个圆盘判定无零宽度
%%%
tag := "zero-free-width-from-two-disks"
file := "zero-free-width-from-two-disks"
%%%

若 $`t\ne0`、$`0<h\le R/4`，且 $`3Ch` 与 $`20h\log M/R` 各不超过 $`1/10`，则直线 $`\Re s=1-h/10` 到 $`\Re s=1` 之间在高度 $`t` 没有零点，左端点也包括在内。若有零点，圆盘不等式的左边乘以 $`h` 至少为 $`40/11`，而右边至多为 $`3+1/5`。

{docstring AnalyticNumberTheory.DirichletLFunctions.LFunction_zero_free_of_disk_bounds}

# 高处一致的 Vinogradov–Korobov 无零区
%%%
tag := "high-dirichlet-vinogradov-korobov-region"
file := "high-dirichlet-vinogradov-korobov-region"
%%%

存在绝对常数 $`d>0` 与 $`T_0\ge10`，使每个模 $`q` 的狄利克雷特征在 $`|t|\ge T_0` 时都满足
$$`L(\sigma+it,\chi)\ne0\quad\text{若}\quad \sigma\ge1-\frac{d}{\log q+(\log |t|)^{2/3}(\log\log |t|)^{1/3}}.`
原始特征和诱导特征共用起始高度。固定模数后，高度项比经典无零区的 $`\log |t|` 增长得慢。

{docstring AnalyticNumberTheory.DirichletLFunctions.dirichlet_vinogradovKorobov_high_zero_free}

# 适用于所有高度的混合无零区
%%%
tag := "dirichlet-vinogradov-korobov-zero-free-region"
file := "dirichlet-vinogradov-korobov-zero-free-region"
%%%

把高度参数记为 $`T=|t|+10`，则 $`D_q(T)=\log q+(\log T)^{2/3}(\log\log T)^{1/3}` 处处为正。存在绝对常数 $`c>0`，使得 $`\sigma\ge1-c/D_q(T)` 中的零点只能来自非主实特征，并且落在实轴上。对每个这样的特征，实区间内至多一个零点，其解析重数为一。主特征在 $`s=1` 处的极点单独排除。

{docstring AnalyticNumberTheory.DirichletLFunctions.dirichletVinogradovDenom_pos}

{docstring AnalyticNumberTheory.DirichletLFunctions.vinogradovKorobovDenom_mono_on_ten}

{docstring AnalyticNumberTheory.DirichletLFunctions.dirichlet_vinogradovKorobov_zero_free_region}

# 按原始导子表述的混合无零区
%%%
tag := "conductor-vinogradov-korobov-zero-free-region"
file := "conductor-vinogradov-korobov-zero-free-region"
%%%

设模 $`q` 的特征由导子 $`f` 的原始特征诱导。可在混合分母中使用 $`\log f`，因此同一个原始特征无论提升到多大的模数，都有同样的边界
$$`\sigma\ge 1-\frac{c}{\log f+(\log (|t|+10))^{2/3}(\log\log (|t|+10))^{1/3}}.`
把宽度限制在 $`1/2` 以内后，增删欧拉因子保留零点及解析重数。区域内唯一可能的例外仍是一个简单实零点。

{docstring AnalyticNumberTheory.DirichletLFunctions.conductor_vinogradovKorobov_zero_free_region}

# 由原始特征的增长控制两个圆周
%%%
tag := "landau-disks-from-primitive-growth"
file := "landau-disks-from-primitive-growth"
%%%

记 $`F=\varphi(q,2T+1)`、$`w=\theta(q,2T+1)`、$`D=F/w+\log(2q)`。当 $`T\ge4` 且 $`F` 足够大时，取半径 $`w/4` 和圆心实部 $`1+1/(6400D)`。在 $`T\le|y|\le2T` 的每个圆上，用圆心值归一化后的函数满足
$$`\log\left|L(z,\chi)/L(1+1/(6400D)+iy,\chi)\right|\le8(F+w\log(2q)).`
即便 $`\chi^2` 的导子小于 $`\chi` 的导子，同一个界仍可用于二倍高度。

{docstring AnalyticNumberTheory.DirichletLFunctions.LFunction_disks_of_primitive_strip_growth}

# 一般增长条件下的高处无零宽度
%%%
tag := "high-zero-free-region-from-primitive-growth"
file := "high-zero-free-region-from-primitive-growth"
%%%

对每组满足增长条件的 $`\varphi,\theta`，存在对全部模数一致的起始高度 $`T_0`。当 $`|t|\ge T_0` 时，令 $`D=\varphi(q,2|t|+1)/\theta(q,2|t|+1)+\log(2q)`，则 $`\sigma\ge1-1/(64000D)` 蕴含 $`L(\sigma+it,\chi)\ne0`。这里给出一个可用的绝对分子，增长估计中的隐含常数进入 $`T_0`。

{docstring AnalyticNumberTheory.DirichletLFunctions.high_zero_free_of_primitive_strip_growth}

# 从一般增长估计推出全高度无零区
%%%
tag := "zero-free-region-from-primitive-strip-growth"
file := "zero-free-region-from-primitive-strip-growth"
%%%

若原始特征满足变宽竖带中的增长条件，则对所有模 $`q` 的特征都存在同一个 $`c>0`，使
$$`\sigma\ge1-c\left(\frac{\varphi(q,2|t|+1)}{\theta(q,2|t|+1)}+\log(2q)\right)^{-1}`
内的零点只能是非主实特征的简单实零点，对每个特征至多有一个。低高度的证明只用到分母至少为 $`\log(2q)`，因而同一拼接定理也适用于其他高处无零区。

{docstring AnalyticNumberTheory.DirichletLFunctions.zero_free_region_of_high_ordinate_bound}

{docstring AnalyticNumberTheory.DirichletLFunctions.zero_free_region_of_primitive_strip_growth}

# 近一圆盘中的简单实零点
%%%
tag := "simple-real-zero-in-the-near-one-window"
file := "simple-real-zero-in-the-near-one-window"
%%%

存在绝对常数 $`0<a\le1/2`，使得半径 $`a/\log(3q)` 的近一窗口至多含一个零点。若窗口非空，特征一定是非主实特征，该点在实轴上且重数为一。对实零点而言，圆盘条件恰好给出左端点也包含在内的实区间。

{docstring AnalyticNumberTheory.DirichletLFunctions.one_sub_re_le_of_nearOneZeroWindow}

{docstring AnalyticNumberTheory.DirichletLFunctions.real_zero_mem_nearOneZeroWindow}

{docstring AnalyticNumberTheory.DirichletLFunctions.exceptional_zero_window_classification}

# Hadamard 常数中的例外零点项
%%%
tag := "exceptional-term-of-the-hadamard-constant"
file := "exceptional-term-of-the-hadamard-constant"
%%%

设 $`\chi` 是模 $`q\ge3` 的原始特征。若 $`[1-a/\log(3q),1)` 中没有实零点，则 $`|B(\chi)|\ll\log^2 q`。若有零点 $`\beta`，则它是唯一的简单实零点，并且
$$`\left|B(\chi)+\frac1{1-\beta}\right|\ll\log^2 q.`
两个界控制整个复常数。负号来自 $`\xi'/\xi(1,\chi)=-\overline{\xi'/\xi(0,\chi)}`。

{docstring AnalyticNumberTheory.DirichletLFunctions.hadamard_constant_exceptional_dichotomy}

# 一族原始特征的 Hadamard 常数
%%%
tag := "hadamard-constants-in-primitive-families"
file := "hadamard-constants-in-primitive-families"
%%%

对非实原始特征，一致地有 $`|B(\chi)|\ll\log^2 q`。在所有 $`3\le q\le Q` 的原始特征中，可选出至多一个例外指标，使其余特征都满足 $`|B(\chi)|\le C\log^2 q+K\log(Q+2)`。证明用 Landau–Page 定理控制每个非例外特征的 $`1/(1-\beta)` 项。

{docstring AnalyticNumberTheory.DirichletLFunctions.norm_hadamard_constant_nonreal}

{docstring AnalyticNumberTheory.DirichletLFunctions.hadamard_constant_page_family}

# Goldfeld 乘积的公共取值点
%%%
tag := "common-sign-point-for-goldfeld-products"
file := "common-sign-point-for-goldfeld-products"
%%%

给定 $`\varepsilon>0`，存在一个原始非主实特征 $`\chi` 和 $`1-\varepsilon<\beta<1`、$`\beta>0`，使与每个其他原始非主实特征 $`\psi` 组成的乘积都满足 $`F(\beta)\le0`。若有足够靠近一的实零点，就取它作为 $`\beta`。另一个情形下，非主实特征的函数值在所选区间保持正号，负号由 $`\zeta(\beta)` 提供。

{docstring AnalyticNumberTheory.DirichletLFunctions.LFunction_pos_of_nonvanishing_to_one}

{docstring AnalyticNumberTheory.DirichletLFunctions.fourCharacterLProduct_nonpos_of_nonvanishing}

{docstring AnalyticNumberTheory.DirichletLFunctions.goldfeld_common_sign_point}

# Goldfeld 乘积的四次 Riesz 均值
%%%
tag := "goldfeld-quartic-riesz-mean"
file := "goldfeld-quartic-riesz-mean"
%%%

设 $`F(s)=\sum a_n n^{-s}` 为四函数乘积，$`\beta\ge0`、$`x\ge1`。它在右侧积分线上的精确公式为
$$`\frac{1}{2\pi i}\int_{2-i\infty}^{2+i\infty}\frac{F(\beta+w)x^w}{w(w+1)(w+2)(w+3)(w+4)}\,dw=\frac{1}{24}\sum_{n\le x}\frac{a_n}{n^\beta}(1-n/x)^4.`
右端至少为 $`(1-1/x)^4/24`。在这个下界中，$`\chi,\psi` 的原模数可以不互素。

{docstring AnalyticNumberTheory.DirichletLFunctions.goldfeld_quartic_riesz_mean}

# Goldfeld 积分的两个留数
%%%
tag := "two-residues-of-the-goldfeld-integral"
file := "two-residues-of-the-goldfeld-integral"
%%%

令 $`F=\zeta L(\chi)L(\psi)L(\chi\psi)`，三个特征均为非主特征，令 $`\lambda=L(1,\chi)L(1,\psi)L(1,\chi\psi)`、$`p=1-\beta`。将四次 Riesz 积分从 $`\Re w=2` 移到 $`\Re w=-\beta`。原点贡献 $`F(\beta)/24`，而 $`w=p` 贡献 $`\lambda x^p/[p(p+1)(p+2)(p+3)(p+4)]`。两项都保留了精确的归一化常数。

{docstring AnalyticNumberTheory.DirichletLFunctions.fourCharacterResidue}

{docstring AnalyticNumberTheory.DirichletLFunctions.goldfeldQuarticIntegrand}

{docstring AnalyticNumberTheory.DirichletLFunctions.goldfeld_quartic_contour_identity}

# Goldfeld 移线积分的误差
%%%
tag := "error-on-goldfeld-shifted-contour"
file := "error-on-goldfeld-shifted-contour"
%%%

当 $`1/2\le\beta<1`、$`x>0` 时，左侧直线 $`\Re w=-\beta` 上的四次积分绝对收敛。除以 $`2\pi i` 后，其绝对值至多为
$$`C_\varepsilon\frac{(mn)^{1+\varepsilon}}{(1-\beta)x^\beta}.`
分母中的 $`1-\beta` 来自最靠近积分线的 Riesz 核极点。对 $`x\ge1`，大高度的水平边界还满足整条线段上一致的二次衰减，因而可以应用留数公式。

{docstring AnalyticNumberTheory.DirichletLFunctions.goldfeld_quartic_strip_tail}

{docstring AnalyticNumberTheory.DirichletLFunctions.goldfeld_quartic_left_error}

# 由截断幂次推出 Goldfeld 留数下界
%%%
tag := "goldfeld-residue-from-large-cutoff-power"
file := "goldfeld-residue-from-large-cutoff-power"
%%%

设 $`\chi,\psi` 为实特征，$`\chi,\psi,\chi\psi` 均非主，$`F(\beta)\le0`，且 $`1/2\le\beta<1`、$`x\ge2`。归一化四次均值的首项至少为 $`1/384`。若 $`x^\beta\ge A_\varepsilon(mn)^{1+\varepsilon}/(1-\beta)`，移线误差至多为首项下界的一半，于是
$$`\frac{\lambda x^{1-\beta}}{1-\beta}\ge\frac1{32}.`
这里仅需三个实特征在 $`s=1` 处的函数值为正。

{docstring AnalyticNumberTheory.DirichletLFunctions.fourCharacterResidue_real}

{docstring AnalyticNumberTheory.DirichletLFunctions.goldfeld_residue_inequality}

{docstring AnalyticNumberTheory.DirichletLFunctions.goldfeld_residue_lower_of_large_power}

# 由算术下界选取 Goldfeld 积分的截断点
%%%
tag := "arithmetic-cutoff-for-goldfeld-residues"
file := "arithmetic-cutoff-for-goldfeld-residues"
%%%

设 $`\chi,\psi` 分别模 $`m,n`，并设 $`\chi,\psi,\chi\psi` 均是非主实特征。将三者在一处的数值下界相乘，得到 $`mn\lambda\ge(\pi/(12\sqrt2))^3`。因此当 $`1/2\le\beta<1` 且 $`F(\beta)\le0` 时，只要 $`x\ge2` 且 $`x\ge A_\varepsilon(mn)^{2+\varepsilon}`，便有
$$`\frac{\lambda x^{1-\beta}}{1-\beta}\ge\frac1{32}.`
此处截断点的下界与 $`\beta` 无关。

{docstring AnalyticNumberTheory.DirichletLFunctions.fourCharacterResidue_arithmetic_lower}

{docstring AnalyticNumberTheory.DirichletLFunctions.goldfeld_residue_lower_at_arithmetic_cutoff}

# 固定一个实特征时的乘积留数下界
%%%
tag := "goldfeld-residues-with-one-fixed-character"
file := "goldfeld-residues-with-one-fixed-character"
%%%

固定 $`\chi` 与 $`1/2\le\beta<1`。对于模 $`n` 的非主实特征 $`\psi`，若 $`\chi\psi` 非主且 $`F(\beta)\le0`，则 $`\lambda n^{4(1-\beta)}\ge B_{\chi,\beta}>0`。证明在{ref "goldfeld-residue-from-large-cutoff-power"}[移线所得的留数下界]中取 $`x=(Dn^2)^2`，其中 $`D` 仅依赖于固定的数据。

{docstring AnalyticNumberTheory.DirichletLFunctions.goldfeld_family_residue_lower}

# Siegel 定理的 Goldfeld 证明
%%%
tag := "siegel-theorem-via-goldfeld"
file := "siegel-theorem-via-goldfeld"
%%%

给定 $`\varepsilon>0`，存在 $`c_\varepsilon>0`，使每个模 $`n` 的非主原实特征都满足 $`L(1,\psi)\ge c_\varepsilon n^{-\varepsilon}`。取{ref "common-sign-point-for-goldfeld-products"}[共同符号点]使 $`4(1-\beta)\le\varepsilon/2`，再用 $`L(1,\chi\psi)\ll\log(mn)` 从留数中分离出 $`L(1,\psi)`。最后把固定特征自身的正函数值计入常数。共同符号点的选择使这个证明所得的常数没有给出有效数值。

{docstring AnalyticNumberTheory.DirichletLFunctions.siegel_lower_bound_via_goldfeld}

# 对数模数范围内的实零点间距
%%%
tag := "explicit-real-zero-gap-for-logarithmic-moduli"
file := "explicit-real-zero-gap-for-logarithmic-moduli"
%%%

设 $`L\ge1`、$`\varepsilon>0`，实非主特征的模数满足 $`q\le L^{2-\varepsilon}`。把{ref "quadratic-zero-gap-by-primitive-conductor"}[实零点的算术间距]中的导子和对数因子用 $`L` 控制，得到

$$`(1-\beta)L\ge \frac{\pi}{864(2+24/\varepsilon)^2}\,L^{\varepsilon/3}.`

取 $`L=\log x` 后，这个数值系数直接给出例外项 $`x^\beta` 的上界。

{docstring AnalyticNumberTheory.DirichletLFunctions.logPowerConductorGapConstant}

{docstring AnalyticNumberTheory.DirichletLFunctions.logPowerConductorGapConstant_pos}

{docstring AnalyticNumberTheory.DirichletLFunctions.sqrt_mul_log_sq_le_logPower}

{docstring AnalyticNumberTheory.DirichletLFunctions.logPowerConductorGap_le_real_zero_distance}

{docstring AnalyticNumberTheory.DirichletLFunctions.rpow_real_zero_le_logPower}

# 对其他原特征的复零点
%%%
tag := "complex-zero-repulsion"
file := "complex-zeros"
%%%

设 $`\chi` 是导子为 $`q_1` 的实原非主特征，$`L(\alpha,\chi)=0` 且 $`\alpha` 为实数。对任意不同的原非主特征 $`\psi`，其导子为 $`q_2`，取它的任意复零点 $`\rho=\beta+it` 并令 $`L=\log(q_1q_2(|t|+2))`。存在一个绝对常数 $`C>0` 使

$$`1-\beta\ \ge\ \min\!\left\{\frac1{32},\frac{\log(1/(C(1-\alpha)L))}{CL}\right\}.`

这里 $`\psi` 可以是复特征。证明对四个对数导数取高阶导数，用局部零点展开得到幂和，再以 Fejér 加权的幂和估计检测零点。所得下界同时记录了两个导子和目标零点的高度。

{docstring deuring_heilbronn_distinct_primitive}

对同一个实特征，异常实零点还排斥它的其他零点以及黎曼 ζ 函数的零点。对于非原始特征，可以先传到诱导它的原特征。统一定理按目标特征的导子给出临界带中的排斥界，并且允许给整个特征族选用同一个参数 $`L`。

{docstring deuring_heilbronn_family}

# 带数值常数的实零点间隔
%%%
tag := "effective-real-zero-gap"
file := "effective-gap"
%%%

设 $`\chi` 是模 $`q\ge2` 的非主实特征。取 $`a(n)=\sum_{d\mid n}\chi(d)`。这些系数非负，每个正平方处至少为一。用 $`e^{-n/X}` 加权后，平方项给出显式下界。将同一和重排为 Lambert 级数，再用 Pólya–Vinogradov 不等式控制去掉极点后的递减核，可得

$$`L(1,\chi)\ge\frac{1}{180\sqrt q\,\log(q+2)}.`

{docstring quadratic_LFunction_one_lower_bound}

在一附近，Cauchy 导数估计给出 $`|L'(\sigma,\chi)|\le72\log^2(q+2)`。由均值估计，每个实零点 $`\beta` 均满足

$$`1-\beta\ge\frac{1}{12960\sqrt q\,\log^3(q+2)}.`

常数对原特征和诱导特征均适用，也覆盖 Page 定理所允许的例外特征。

{docstring real_zero_effective_gap}
