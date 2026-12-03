import AnalyticNumberTheory.PrimeDistribution.PageProgressions
import AnalyticNumberTheory.PrimeDistribution.PageExceptionalExplicitFormula
import AnalyticNumberTheory.PrimeDistribution.PrincipalCharacterMainTerm
import AnalyticNumberTheory.PrimeDistribution.SiegelWalfisz
import AnalyticNumberTheory.PrimeDistribution.ProgressionDiscrepancies
import AnalyticNumberTheory.PrimeDistribution.MertensProgressions
import AnalyticNumberTheory.PrimeDistribution.CharacterMertens
import AnalyticNumberTheory.PrimeDistribution.PrimeCharacterSeries
import AnalyticNumberTheory.PrimeDistribution.TwistedMidpointPerron
import AnalyticNumberTheory.PrimeDistribution.CharacterTrivialZeroSeries
import AnalyticNumberTheory.PrimeDistribution.CharacterPerronResidues
import AnalyticNumberTheory.PrimeDistribution.CharacterRectangleZeros
import AnalyticNumberTheory.PrimeDistribution.CharacterPerronRectangle
import AnalyticNumberTheory.PrimeDistribution.SharpCharacterHeight
import AnalyticNumberTheory.PrimeDistribution.SharpCharacterContour
import AnalyticNumberTheory.PrimeDistribution.CharacterPerronEdgeBounds
import AnalyticNumberTheory.PrimeDistribution.CharacterPerronHeights
import AnalyticNumberTheory.PrimeDistribution.CharacterPerronEdgeLimits
import AnalyticNumberTheory.PrimeDistribution.SharpCharacterExplicitFormula
import AnalyticNumberTheory.PrimeDistribution.MidpointConductorReduction
import AnalyticNumberTheory.PrimeDistribution.MidpointProgressions
import AnalyticNumberTheory.PrimeDistribution.InducedCharacterExplicitFormula
import AnalyticNumberTheory.PrimeDistribution.ProgressionExplicitFormula
import AnalyticNumberTheory.PrimeDistribution.PrimePowerCutoffDistance
import AnalyticNumberTheory.PrimeDistribution.TwistedPerronCutoffDistance
import AnalyticNumberTheory.PrimeDistribution.CharacterPerronCutoff
import AnalyticNumberTheory.PrimeDistribution.VariableCharacterPerronContour
import AnalyticNumberTheory.PrimeDistribution.CharacterTrivialZeroTail
import AnalyticNumberTheory.PrimeDistribution.UniformCharacterRectangleHeights
import AnalyticNumberTheory.PrimeDistribution.FiniteCharacterPerronEdges
import AnalyticNumberTheory.PrimeDistribution.PrimitiveExplicitFormulaError
import AnalyticNumberTheory.PrimeDistribution.SharpCharacterUnitInterval
import AnalyticNumberTheory.PrimeDistribution.GoodHeightPrimitiveExplicitFormula
import AnalyticNumberTheory.PrimeDistribution.UniformPrimitiveExplicitFormula
import AnalyticNumberTheory.PrimeDistribution.NonprincipalSharpExplicitFormula
import AnalyticNumberTheory.PrimeDistribution.ExplicitFormulaErrorScale
import AnalyticNumberTheory.PrimeDistribution.UniformCharacterExplicitFormula
import AnalyticNumberTheory.PrimeDistribution.UniformProgressionExplicitFormula
import AnalyticNumberTheory.PrimeDistribution.LogPowerPageRange
import AnalyticNumberTheory.PrimeDistribution.EffectiveLogPowerCharacterSums
import AnalyticNumberTheory.PrimeDistribution.EffectiveLogPowerProgressions
import AnalyticNumberTheory.PrimeDistribution.ProgressionLogWeightRemoval
import AnalyticNumberTheory.PrimeDistribution.EffectiveLogPowerPrimeCounts
import AnalyticNumberTheory.PrimeDistribution.CharacterAverageErrors
import AnalyticNumberTheory.PrimeDistribution.ProgressionExceptionalZero
import AnalyticNumberTheory.PrimeDistribution.ExceptionalProgressionMainTerms
import AnalyticNumberTheory.PrimeDistribution.PageProgressionMainEstimate
import AnalyticNumberTheory.PrimeDistribution.ExceptionalProgressionDensity
import AnalyticNumberTheory.PrimeDistribution.PageExceptionalPrimeCounts
import AnalyticNumberTheory.PrimeDistribution.PageModulusWindow
import AnalyticNumberTheory.PrimeDistribution.PageConductorSize
import AnalyticNumberTheory.PrimeDistribution.LargeModulusChebyshev
import AnalyticNumberTheory.PrimeDistribution.PageWindowExceptionalPower
import AnalyticNumberTheory.PrimeDistribution.PageWindowProgressions
import AnalyticNumberTheory.PrimeDistribution.PageWindowPrimeCounts
import AnalyticNumberTheory.PrimeDistribution.SiegelWalfiszEndpoints
import AnalyticNumberTheory.PrimeDistribution.StrictProgressionEndpoints
import AnalyticNumberTheory.PrimeDistribution.CharacterReciprocalOrdinates
import AnalyticNumberTheory.PrimeDistribution.CharacterSumsUnderGRH
import AnalyticNumberTheory.PrimeDistribution.CenteredCharacterSumsUnderGRH
import AnalyticNumberTheory.PrimeDistribution.RelativeProgressionPrimeCounts
import VersoManual

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open AnalyticNumberTheory.PrimeDistribution

#doc (Manual) "等差数列中的素数与 Siegel–Walfisz 定理" =>
%%%
tag := "primes-in-progressions"
file := "primes-in-progressions"
%%%

{index}[Siegel–Walfisz 定理]用 $`\psi(x;q,a)` 记简化剩余类 $`a\bmod q` 中的 von Mangoldt 加权和。对每个固定的实数 $`A\ge0`，存在正常数 $`C,c`，使得对所有 $`x\ge2`、$`1\le q\le(\log x)^A` 和 $`(a,q)=1`，都有

$$`\left|\psi(x;q,a)-\frac{x}{\varphi(q)}\right|\le Cx\exp(-c\sqrt{\log x}).`

{docstring siegelWalfisz}

用 Dirichlet 特征的正交关系展开剩余类指示函数后，主特征给出{ref "prime-counting"}[素数定理]的主项，非主特征则需要消去估计。令 $`T=\exp(\sqrt{\log x})`。普通无零区域控制虚部非零的零点，Siegel 对可能实零点的界控制靠近实轴的情形。两者合并后，矩形的左边可以取在 $`1-d/\sqrt{\log x}`，并在其中一致地控制 $`L'/L`。常数允许依赖于 $`A`。

{docstring siegelWalfisz_logDeriv_rectangle}

在{ref "perron-inversion"}[截断 Perron 公式]中，采用半整数截点 $`x=N+1/2`。邻近整数的贡献可按距离分组求和，得到对所有特征一致的误差。把积分移到无零矩形左边，因子 $`x^s` 的模就获得 $`\exp(-c\sqrt{\log x})` 的节省。由于特征和只依赖于 $`\lfloor x\rfloor`，最后可把估计传回实数截点。

{docstring perron_twist_halfInteger_error_le}

这一模数范围足以处理{ref "goldbach"}[三元 Goldbach 问题]的主弧：主弧分母的截点可以选为对数的固定次幂。

# 单个特征的零点纵坐标倒数和
%%%
tag := "reciprocal-ordinates-for-one-character"
file := "reciprocal-ordinates-for-one-character"
%%%

给每个零点 $`\rho` 赋予其重数 $`m(\rho)`。从无条件零点计数界分段求和，得到非主特征的 $`\sum_{|\Im\rho|\le T}m(\rho)/(1+|\Im\rho|)\ll\log(q(T+3))(1+\log(T+1))`。分母加一使实零点也能直接计入。

{docstring AnalyticNumberTheory.PrimeDistribution.sum_characterZeroMultiplicity_div_one_add_abs_im}

# 广义黎曼猜想下的非主特征和
%%%
tag := "twisted-prime-sums-under-grh"
file := "twisted-prime-sums-under-grh"
%%%

假设广义黎曼猜想。正则化显式公式中的因子 $`x^{\Re\rho}` 等于 $`\sqrt{x}`。在高度 $`T=\sqrt{x}` 截断，并应用纵坐标倒数和，得到 $`|\psi(x,\chi)|\ll\sqrt{x}(1+\log(qx))^2`。这一界对本原和非本原的非主特征都成立。

{docstring AnalyticNumberTheory.PrimeDistribution.norm_characterPerronZeroSum_of_grh}

{docstring AnalyticNumberTheory.PrimeDistribution.nonprincipal_psi_character_of_grh}

# 广义黎曼猜想下的中心化特征系数
%%%
tag := "centered-character-coefficients-under-grh"
file := "centered-character-coefficients-under-grh"
%%%

对主特征，误差由普通的 $`\psi(x)-x` 与模数素因子上的素数幂贡献组成。若 $`q\le x`，后者为 $`O(\sqrt{x})`。结合非主特征界，对所有特征同时得到 $`|\psi(x,\chi)-\mathbf{1}_{\chi=1}x|\ll\sqrt{x}\log^2x`。

{docstring AnalyticNumberTheory.PrimeDistribution.principal_psi_character_of_rh}

{docstring AnalyticNumberTheory.PrimeDistribution.centered_psi_character_of_grh}

# 用普通素数计数中心化的 Siegel–Walfisz 界
%%%
tag := "siegel-walfisz-relative-to-the-prime-count"
file := "siegel-walfisz-relative-to-the-prime-count"
%%%

取固定的 $`b\ge0` 和实数 $`a`。对 $`q\le(\log x)^b` 的既约剩余类，$`|\pi(x;q,r)-\pi(x)/\varphi(q)|\ll_{a,b}x/(\log x)^a`。这是把同一 Siegel–Walfisz 估计同时用于模 $`q` 和模一所得的结果。

{docstring AnalyticNumberTheory.PrimeDistribution.piAP_mod_one}

{docstring AnalyticNumberTheory.PrimeDistribution.siegelWalfisz_piAP_sub_primePi}

# 固定同余类的素数计数偏差
%%%
tag := "fixed-prime-class-discrepancy"
file := "fixed-prime-class-discrepancy"
%%%

{index}[同余类中的素数]固定 $`q\ge1` 和 $`(a,q)=1`。对实权 $`W`，比较同余类中的素数与全体素数的平均贡献，令

$$`D_W(x)=\sum_{\substack{p\le x\\p\equiv a\pmod q}}W(p)-\frac1{\varphi(q)}\sum_{p\le x}W(p).`

{docstring primeClassSum}

{docstring partialSum_centeredPrimeCoeff}

取 $`W(p)=1` 得到计数函数 $`\pi` 的偏差，取 $`W(p)=\log p` 得到 Chebyshev 函数 $`\theta` 的偏差。Siegel–Walfisz 定理给出每一类的主项与误差；将模 $`q` 和模 $`1` 的估计相减，主项正好相消。由于 $`q` 已经固定，最终 $`q\le\log x`，指数衰减可以吸收 $`(\log x)^2`。两种权重均满足 $`D_W(x)=O_{q,a}(x/\log^2x)`。

{docstring centeredPrimeCoeff_count_isBigO}

{docstring centeredPrimeCoeff_log_isBigO}

# 算术级数中的 Mertens 公式
%%%
tag := "mertens-progressions"
file := "mertens-progressions"
%%%

{index}[Mertens 公式]固定 $`q\ge1` 和 $`(a,q)=1`。同余类 $`p\equiv a\pmod q` 中的素数满足

$$`\sum_{\substack{p\le x\\p\equiv a\pmod q}}\frac{\log p}{p}=\frac{\log x}{\varphi(q)}+O_{q,a}(1),`

$$`\sum_{\substack{p\le x\\p\equiv a\pmod q}}\frac1p=\frac{\log\log x}{\varphi(q)}+A(q,a)+O_{q,a}\!\left(\frac1{\log x}\right).`

{docstring mertens_first_progression}

{docstring mertens_second_progression}

证明先取{ref "fixed-prime-class-discrepancy"}[计数偏差]，以消去全体素数的主项，再施以{ref "reciprocal-mean"}[倒数加权的 Abel 求和]。偏差的加权和收敛到常数，尾项为 $`O_{q,a}(1/\log x)`。把全体素数的 Mertens 公式加回来，就得到上述两式。

{docstring partialSum_centeredPrimeCoeff_div}

这里的 $`A(q,a)` 等于倒数素数和减去 $`\log\log x/\varphi(q)` 后的极限。这样的定义同时给出常数的唯一性。

{docstring progressionMertensConstant}

{docstring tendsto_primeClassSum_sub_log_log}

# 素数上的非主特征与 Mertens 常数
%%%
tag := "character-prime-mertens"
file := "character-prime-mertens"
%%%

设 $`\chi` 为模 $`q` 的非主 Dirichlet 特征。把带权素数和按剩余类拆开后，各简化剩余类中相同的主项乘上 $`\sum_{a\bmod q}\chi(a)=0`。不与 $`q` 互素的类上，特征本身等于零。

{docstring weightedPrimeCharacterSum_eq_sum_classes}

{docstring weightedPrimeCharacterSum_sub_isBigO}

应用{ref "mertens-progressions"}[各剩余类的 Mertens 公式]，得到 $`\sum_{p\le x}\chi(p)\log p/p=O_{q,\chi}(1)`。倒数权重还能给出极限。记 $`A(q,a)` 为类 $`a` 的 Mertens 常数，则有

$$`\sum_{p\le x}\frac{\chi(p)}p=\sum_{a\bmod q}\chi(a)A(q,a)+O_{q,\chi}\!\left(\frac1{\log x}\right).`

左侧按素数从小到大取部分和。对模 $`4` 的非主特征，它给出两类素数倒数和之差的极限 $`A(4,1)-A(4,3)`。

{docstring weightedPrimeCharacterSum_log_div_isBigO_one}

{docstring characterPrimeMertensConstant}

{docstring weightedPrimeCharacterSum_inv_sub_isBigO}

{docstring tendsto_weightedPrimeCharacterSum_inv}

# 特征的素数级数在边界上的收敛
%%%
tag := "prime-character-series"
file := "prime-character-series"
%%%

固定非主特征 $`\chi\bmod q`，并按素数从小到大取部分和。在直线 $`\Re s=1` 的每一点，以下两个级数都收敛：

$$`\sum_p\frac{\chi(p)}{p^s},\qquad \sum_p\frac{\chi(p)\log p}{p^s}.`

在每个简化剩余类中，素数计数和素数对数加权和减去全体素数的相应平均后，都有 $`O_q(x/\log^2x)` 的误差。非主特征消去各类共有的部分，使{ref "ordinary-abel-boundary"}[边界收敛准则]可以同时用于两组系数。

{docstring dirichletPartialSum_primeCharacterCoeff}

{docstring dirichletConvergesAt_primeCharacterCoeff_of_centered}

{docstring dirichletConvergesAt_primeCharacterCoeff}

{docstring dirichletConvergesAt_primeCharacterCoeff_log}

在 $`s=1`，第一个级数等于{ref "character-prime-mertens"}[特征的素数 Mertens 常数]。在整条实射线 $`\sigma\ge1` 上，它还一致收敛。带 $`\log p` 的部分和有一个与截点、$`\sigma` 均无关的界。这来自{ref "dirichlet-closed-sector"}[闭扇形尾和估计]在实射线上取到的因子一。

{docstring dirichletSum_primeCharacterCoeff_one}

{docstring tendstoUniformlyOn_primeCharacterSum_realRay}

{docstring exists_bound_primeCharacterSum_log_realRay}

# Page 定理与例外导子
%%%
tag := "page-prime-progressions"
file := "page-exceptional-conductor"
%%%

固定模数上限 $`Q\ge2`。Page 定理允许在所有导子不超过 $`Q` 的原特征中标出至多一个例外实特征。对其余非主特征，包括由这些原特征诱导的特征，同一个常数给出随 $`Q` 和虚部高度变化的无零区域。

{docstring page_zeroFree_region_primitiveCharacter}

若例外特征的导子为 $`d`，所有满足 $`q\le Q` 且 $`d\nmid q` 的模数都可使用同一组部分和估计。若无例外，定理取 $`d=0`，从而覆盖所有正模数。对简化剩余类用特征正交关系求和，便得到相应的 $`\psi(k;q,r)` 估计。式中的 $`Y` 控制无零区域适用的尺度，允许 $`1\le k\le N` 共用一次选择。

{docstring page_psiChar_partial}

{docstring page_psiAP}

# 扭曲 Chebyshev 和在跳点处的 Perron 反演
%%%
tag := "symmetric-perron-inversion-for-character-sums"
file := "symmetric-perron-inversion-for-character-sums"
%%%

对任意特征 $`\chi`、$`x>0` 及 $`c>1`，沿 $`\Re s=c` 对称截断 $`-(L'/L)(s,\chi)x^s/s` 的积分，极限是 $`\psi_0(x,\chi)`。在整数 $`N` 处，这个极限等于 $`\psi(N,\chi)-\chi(N)\Lambda(N)/2`，因此整数为素数幂时也适用。固定 $`x,c,\chi` 后，截断积分与极限的距离为 $`O_{x,c,\chi}(1/T)`。

{docstring AnalyticNumberTheory.PrimeDistribution.midpointPsiChar}

{docstring AnalyticNumberTheory.PrimeDistribution.midpointPsiChar_eq_psiChar_of_not_primePower}

{docstring AnalyticNumberTheory.PrimeDistribution.midpointPsiChar_nat}

{docstring AnalyticNumberTheory.PrimeDistribution.characterPerronIntegrand}

{docstring AnalyticNumberTheory.PrimeDistribution.characterPerron_right_line_eq}

{docstring AnalyticNumberTheory.PrimeDistribution.norm_characterPerron_sub_midpointPsiChar_le}

{docstring AnalyticNumberTheory.PrimeDistribution.tendsto_characterPerron_midpoint}

# 特征平凡零点对显式公式的贡献
%%%
tag := "elementary-series-of-trivial-character-zeros"
file := "elementary-series-of-trivial-character-zeros"
%%%

对于 $`x>1`，负整数零点 $`-m` 对 $`-(L'/L)(s,\chi)x^s/s` 的留数为 $`x^{-m}/m`。偶特征的负零点在 $`-2,-4,\ldots`，留数和为 $`-\tfrac12\log(1-x^{-2})`。奇特征的负零点在 $`-1,-3,\ldots`，留数和为 $`\tfrac12\log((x+1)/(x-1))`。两个和都严格为正。例如奇特征在 $`x=2` 时给出 $`\tfrac12\log 3`。原点的贡献在{ref "character-perron-residue-at-the-origin"}[原点留数]中单独计算。

{docstring AnalyticNumberTheory.PrimeDistribution.characterTrivialZeroIndex}

{docstring AnalyticNumberTheory.PrimeDistribution.analyticOrderAt_neg_characterTrivialZeroIndex}

{docstring AnalyticNumberTheory.PrimeDistribution.characterTrivialZeroTerm}

{docstring AnalyticNumberTheory.PrimeDistribution.characterTrivialZeroTerm_of_even}

{docstring AnalyticNumberTheory.PrimeDistribution.characterTrivialZeroTerm_of_odd}

{docstring AnalyticNumberTheory.PrimeDistribution.characterTrivialZeroTerm_pos}

{docstring AnalyticNumberTheory.PrimeDistribution.hasSum_characterTrivialZeroTerm}

{docstring AnalyticNumberTheory.PrimeDistribution.hasSum_neg_cpow_characterTrivialZero_div}

# 扭曲 Perron 积分在原点及其他零点的留数
%%%
tag := "character-perron-residue-at-the-origin"
file := "character-perron-residue-at-the-origin"
%%%

在原点扣除二阶项 $`-(1-\kappa)/s^2` 后，Perron 被积函数的留数为 $`-b_\chi-(1-\kappa)\log x`。二阶项沿包围零点的矩形积分为零。在每个非零零点 $`\rho`，留数为 $`-m_\rho x^\rho/\rho`，其中 $`m_\rho` 是原 $`L` 函数的解析重数。

{docstring AnalyticNumberTheory.PrimeDistribution.regularizedCharacterPerron}

{docstring AnalyticNumberTheory.PrimeDistribution.rectangleBoundary_characterPerron_doublePole}

{docstring AnalyticNumberTheory.PrimeDistribution.characterPerron_principalPart_origin}

{docstring AnalyticNumberTheory.PrimeDistribution.characterPerron_principalPart_nonzero}

# 特征 Perron 矩形里的全部非零零点
%%%
tag := "nonzero-character-zeros-in-a-perron-rectangle"
file := "nonzero-character-zeros-in-a-perron-rectangle"
%%%

把左边取在 $`-2N-\tfrac12`，右边取在 $`2`。对两种奇偶性的原特征，左边都避开了平凡零点，而矩形恰好包含前 $`N` 个严格为负的平凡零点。若 $`\pm T` 避开非平凡零点的纵坐标，其余非零零点就是临界带内满足 $`|\Im\rho|\le T` 的零点，加权求和时保留解析重数。

{docstring AnalyticNumberTheory.PrimeDistribution.characterPerronLeftEdge}

{docstring AnalyticNumberTheory.PrimeDistribution.characterRectangleZeros}

{docstring AnalyticNumberTheory.PrimeDistribution.mem_characterRectangleZeros_iff}

{docstring AnalyticNumberTheory.PrimeDistribution.characterRectangleZeros_mem_interior}

{docstring AnalyticNumberTheory.PrimeDistribution.sum_characterRectangleZeros}

# 原特征的有限矩形留数恒等式
%%%
tag := "finite-character-perron-residue-identity"
file := "finite-character-perron-residue-identity"
%%%

定义 $`Z_\chi(x,T)=\sum_{|\Im\rho|\le T}m_\rho x^\rho/\rho`，其中只取临界带内的零点。从 Perron 被积函数扣除原点的二阶项后，完整矩形积分除以 $`2\pi i` 就等于原点留数减去 $`Z_\chi(x,T)`，再加上矩形内各负整数零点的留数。这里的深度 $`N`、高度 $`T` 与算术端点 $`x` 可以独立选取。

{docstring AnalyticNumberTheory.PrimeDistribution.sharpCharacterZeroSum}

{docstring AnalyticNumberTheory.PrimeDistribution.rectangleBoundary_characterPerron}

# 对称零点和随截断高度的变化
%%%
tag := "unit-variation-in-sharp-character-zero-sums"
file := "unit-variation-in-sharp-character-zero-sums"
%%%

若 $`x\ge1` 且 $`0<T\le U\le T+1`，则非主特征满足
$$`|Z_\chi(x,U)-Z_\chi(x,T)|\ll \frac{x\log(q(T+2))}{T}.`
新加入的零点满足 $`|\rho|\ge T`，其总重数由单位高度带的零点计数控制。因此每个 $`[n,n+1]` 中选一个高度所得到的极限，可以延伸到全部实高度。

{docstring AnalyticNumberTheory.PrimeDistribution.norm_sharpCharacterZeroSum_sub_height}

{docstring AnalyticNumberTheory.PrimeDistribution.tendsto_sharpCharacterZeroSum_of_unit_heights}

# 普通对数导数的完整 Perron 围道
%%%
tag := "ordinary-logarithmic-character-perron-contour"
file := "ordinary-logarithmic-character-perron-contour"
%%%

函数 $`(1-\kappa)/s^2` 沿整个矩形的积分为零，这使有限留数公式直接适用于 $`-(L'/L)(s,\chi)x^s/s`。从该公式解出 $`Z_\chi(x,T)`，便可把右侧的对称 Perron 积分与上、下、左三条边的误差逐项估计。

{docstring AnalyticNumberTheory.PrimeDistribution.rectangleBoundary_ordinary_characterPerron}

{docstring AnalyticNumberTheory.PrimeDistribution.characterPerronHorizontal}

{docstring AnalyticNumberTheory.PrimeDistribution.characterPerronLeftIntegral}

{docstring AnalyticNumberTheory.PrimeDistribution.sharpCharacterZeroSum_eq_contour}

# 扭曲 Perron 积分三条辅助边的估计
%%%
tag := "three-auxiliary-character-perron-edges"
file := "three-auxiliary-character-perron-edges"
%%%

固定 $`x>1`。若 $`M` 控制水平线段上的 $`|L'/L|`，则该段积分的绝对值至多为 $`Mx^2/(|t|\log x)`。这里对 $`x^\sigma` 直接积分，界与线段的宽度无关。在左边 $`\Re s=-2N-\tfrac12` 上，同样的对数导数上界给出 $`2TMx^{-N}`，适用于 $`N\ge1`。

{docstring AnalyticNumberTheory.PrimeDistribution.integral_horizontal_rpow_le}

{docstring AnalyticNumberTheory.PrimeDistribution.norm_characterPerronHorizontal_le}

{docstring AnalyticNumberTheory.PrimeDistribution.norm_characterPerronLeftIntegral_le}

# 为扭曲围道同时选择上下边的高度
%%%
tag := "simultaneous-heights-for-character-rectangles"
file := "simultaneous-heights-for-character-rectangles"
%%%

可以在每个 $`[n,n+1]` 内选取 $`t_n`，使位于 $`\pm t_n` 的两条水平边都避开临界带零点。固定原特征，让左边取 $`-2n-\tfrac12`，则两条水平边上的 $`L'/L` 为 $`O(\log^2 n)`，左边上为 $`O(\log n)`。

{docstring AnalyticNumberTheory.PrimeDistribution.exists_characterPerron_rectangle_heights}

# 扩张矩形中三个辅助积分的极限
%%%
tag := "vanishing-character-perron-edge-integrals"
file := "vanishing-character-perron-edge-integrals"
%%%

对于 $`x>1`，同一列高度 $`t_n\in[n,n+1]` 可使上下两边和左边的积分同时趋于零。水平边用 $`(\log n)^2/n\to0`，左边用 $`n^2/x^n\to0`。因此极限中只保留右边直线的 Perron 反演和矩形内的留数。

{docstring AnalyticNumberTheory.PrimeDistribution.exists_tendsto_characterPerron_edges}

# 原 Dirichlet 特征的精确中值显式公式
%%%
tag := "exact-midpoint-explicit-formula-for-primitive-characters"
file := "exact-midpoint-explicit-formula-for-primitive-characters"
%%%

设 $`\chi` 为模 $`q\ge2` 的原特征。对任意实数 $`x>1`，
$$`\psi_0(x,\chi)= -\lim_{T\to\infty} Z_\chi(x,T)-b_\chi-(1-\kappa)\log x+E_\chi(x).`
其中 $`b_\chi` 是{ref "constant-term-of-a-primitive-logarithmic-derivative"}[对数导数在原点的 Laurent 常数]。{ref "elementary-series-of-trivial-character-zeros"}[平凡零点项] $`E_\chi(x)` 对偶特征为 $`-\tfrac12\log(1-x^{-2})`，对奇特征为 $`\tfrac12\log((x+1)/(x-1))`。零点按纵坐标的绝对值对称截断。在素数幂端点，$`\psi_0` 对最后一项取半权。

{docstring AnalyticNumberTheory.PrimeDistribution.tendsto_sharpCharacterZeroSum}

{docstring AnalyticNumberTheory.PrimeDistribution.tendsto_explicit_formula_midpointPsiChar}

# 诱导特征在素数幂端点的导子修正
%%%
tag := "midpoint-character-sums-and-conductor-reduction"
file := "midpoint-character-sums-and-conductor-reduction"
%%%

由模 $`q` 的特征换成诱导它的原特征时，须减去属于 $`p\mid q` 的素数幂贡献。截点恰好是这样的素数幂时，它也只占一半。例如取模 $`4` 的主特征及 $`x=8`，应从通常的中值 Chebyshev 函数减去 $`(1+1+\tfrac12)\log 2`。对 $`q,x\ge1`，修正项的模至多为 $`(\log q/\log 2)\log x`。

{docstring AnalyticNumberTheory.PrimeDistribution.midpointPsiChar_eq_weighted_sum}

{docstring AnalyticNumberTheory.PrimeDistribution.omittedMidpointPrimePowers}

{docstring AnalyticNumberTheory.PrimeDistribution.midpointPsiChar_eq_primitive_sub}

{docstring AnalyticNumberTheory.PrimeDistribution.midpointPsiChar_one_eq_midpointPsi_sub}

{docstring AnalyticNumberTheory.PrimeDistribution.norm_omittedMidpointPrimePowers_le}

# 算术级数的半权端点与特征正交性
%%%
tag := "midpoint-weights-in-residue-classes"
file := "midpoint-weights-in-residue-classes"
%%%

把剩余类中所有 $`n\le x` 的 von Mangoldt 权重相加，在 $`n=x` 时取半权，记为 $`\psi_0(x;q,a)`。对既约剩余类，特征正交性把它写成扭曲中值和的有限平均。在整数截点 $`N` 处，若 $`N\equiv a\pmod q`，包含端点的和与中值和之差为 $`\Lambda(N)/2`，其余情形差为零。

{docstring AnalyticNumberTheory.PrimeDistribution.midpointPsiAP}

{docstring AnalyticNumberTheory.PrimeDistribution.midpointPsiAP_eq_psiAP_of_not_primePower}

{docstring AnalyticNumberTheory.PrimeDistribution.midpointPsiAP_nat}

{docstring AnalyticNumberTheory.PrimeDistribution.midpointPsiAP_eq_inv_totient_mul_sum}

# 任意 Dirichlet 特征的精确显式公式
%%%
tag := "exact-explicit-formula-at-arbitrary-character-level"
file := "exact-explicit-formula-at-arbitrary-character-level"
%%%

主特征的主项是 $`x`，其余项来自 Riemann ζ 函数的零点和被删去的 Euler 素数。对非主特征，使用{ref "exact-midpoint-explicit-formula-for-primitive-characters"}[诱导原特征的显式公式]，再减去{ref "midpoint-character-sums-and-conductor-reduction"}[有限素数幂修正]。两种情形都允许任意实数截点 $`x>1`，也允许截断高度连续趋于无穷。

{docstring AnalyticNumberTheory.PrimeDistribution.characterExplicitApproximation}

{docstring AnalyticNumberTheory.PrimeDistribution.tendsto_characterExplicitApproximation}

# 既约剩余类中的精确素数显式公式
%%%
tag := "exact-prime-progression-explicit-formula"
file := "exact-prime-progression-explicit-formula"
%%%

设 $`(a,q)=1`。将每个特征的显式公式乘以 $`\overline{\chi(a)}/\varphi(q)` 后相加，主特征给出 $`x/\varphi(q)`，各原特征的零点采用同一个对称截断高度。取极限即得 $`\psi_0(x;q,a)`。例如在 $`x=9`，模 $`4` 的 $`1` 类恢复包含端点的和时须补上 $`\tfrac12\log 3`，而 $`3` 类无须补项。

{docstring AnalyticNumberTheory.PrimeDistribution.progressionExplicitApproximation}

{docstring AnalyticNumberTheory.PrimeDistribution.tendsto_explicit_formula_midpointPsiAP}

{docstring AnalyticNumberTheory.PrimeDistribution.tendsto_explicit_formula_psiAP_of_not_primePower}

{docstring AnalyticNumberTheory.PrimeDistribution.tendsto_explicit_formula_psiAP_nat}

# 到最近不同素数幂的距离
%%%
tag := "nearest-distinct-prime-power"
file := "nearest-distinct-prime-power"
%%%

对 $`x\ge2`，记 $`\langle x\rangle` 为 $`x` 到所有与它不同的素数幂的最短距离。这个距离为正，且由某个素数幂达到。只须检查 $`n\le2x`，因为 $`x=2` 时可取 4，其他情形可取 2，两者都给出至多 $`x` 的距离。

{docstring AnalyticNumberTheory.PrimeDistribution.primePowerCutoffDistance}

{docstring AnalyticNumberTheory.PrimeDistribution.primePowerCutoffDistance_pos}

{docstring AnalyticNumberTheory.PrimeDistribution.primePowerCutoffDistance_le}

{docstring AnalyticNumberTheory.PrimeDistribution.exists_primePower_at_cutoffDistance}

# 扭曲 von Mangoldt 和的有限高度误差
%%%
tag := "twisted-perron-error-with-a-prime-power-gap"
file := "twisted-perron-error-with-a-prime-power-gap"
%%%

特征满足 $`|\chi(n)|\le1`，而 $`\Lambda(n)` 只在素数幂上非零。把{ref "perron-error-by-coefficient-spacing"}[系数间距估计]用于 $`\chi(n)\Lambda(n)`，得到与模数和特征无关的常数。参数 $`d` 只须控制与 $`x` 不同且距离小于 1 的素数幂。

{docstring AnalyticNumberTheory.PrimeDistribution.norm_twisted_perron_sub_midpoint_le_of_primePower_gap}

# 任意实截点和整数截点的统一估计
%%%
tag := "uniform-perron-error-for-character-sums"
file := "uniform-perron-error-for-character-sums"
%%%

对 $`x\ge2`、$`T>0`，取{ref "logarithmic-perron-abscissa"}[对数纵线]。截断积分与扭曲中值和之差的模至多为
$$`600\left(\frac{x\log^2 x}{T}+\log x\min\!\left(1,\frac{x}{T\langle x\rangle}\right)\right).`
这里 $`\langle x\rangle` 是{ref "nearest-distinct-prime-power"}[到最近不同素数幂的距离]。在整数截点 $`N\ge2`，没有其他整数与它相距不到 1，故可直接取上界 $`1200 N\log^2 N/T`，素数幂端点同样适用。

{docstring AnalyticNumberTheory.PrimeDistribution.norm_twisted_perron_sub_midpoint_le}

{docstring AnalyticNumberTheory.PrimeDistribution.norm_twisted_perron_sub_midpoint_nat_le}

# 可移动右纵线的特征留数公式
%%%
tag := "sharp-character-contour-on-any-right-line"
file := "sharp-character-contour-on-any-right-line"
%%%

在同一好高度与同一负半整数左边界上，右边界可取绝对收敛域内任意 $`c>1`。{ref "vertical-subdivision-of-contours"}[矩形分割]说明两条右边界之间没有新增留数。这样既可用固定直线证明极限，也可取 $`c=1+1/\log x` 控制有限高度的误差。

{docstring AnalyticNumberTheory.PrimeDistribution.characterPerronHorizontalTo}

{docstring AnalyticNumberTheory.PrimeDistribution.sharpCharacterZeroSum_eq_contour_at_abscissa}

# 严格负平凡零点的截断余项
%%%
tag := "trivial-character-zero-remainder"
file := "trivial-character-zero-remainder"
%%%

保留前 $`N` 个严格负的平凡零点后，被略去的初等项为正项级数的尾和。对 $`x\ge2`，该余项介于 0 与 $`2x^{-N}` 之间。这个不等式同时适用于奇、偶特征，并可直接放入复留数公式。

{docstring AnalyticNumberTheory.PrimeDistribution.characterTrivialZeroTerm_sub_partial_bounds}

{docstring AnalyticNumberTheory.PrimeDistribution.norm_characterTrivialZeroTerm_sub_residues_le}

# 对导子与高度一致的好矩形
%%%
tag := "good-rectangles-uniform-in-conductor-and-height"
file := "good-rectangles-uniform-in-conductor-and-height"
%%%

每个 $`[n,n+1]` 内都可选一个对所有截点 $`x` 同时有效的高度。记 $`L=\log(q(n+3))`。上下两条横边的对数导数为 $`O(L^2)`，负半整数竖边上为 $`O(L)`。这两个常数均为绝对常数，允许 $`q` 大于 $`n`。

{docstring AnalyticNumberTheory.PrimeDistribution.exists_uniform_characterPerron_rectangle_heights}

# 有限高度的三条辅助边
%%%
tag := "finite-height-bounds-on-three-auxiliary-edges"
file := "finite-height-bounds-on-three-auxiliary-edges"
%%%

取左边界 $`-2n-1/2` 与{ref "logarithmic-perron-abscissa"}[对数右纵线]。在{ref "good-rectangles-uniform-in-conductor-and-height"}[好高度]，三条辅助边各自的模都至多为 $`K(x/n)\log^2(q(n+3))`。左边界尽管高度随 $`n` 增长，但 $`x^{-n}` 足以吸收这一增长。

{docstring AnalyticNumberTheory.PrimeDistribution.nat_succ_mul_inv_pow_le}

{docstring AnalyticNumberTheory.PrimeDistribution.exists_uniform_characterPerron_edge_bounds}

# 原特征零点近似的误差分解
%%%
tag := "error-in-the-primitive-zero-approximation"
file := "error-in-the-primitive-zero-approximation"
%%%

有限高度的近似包含对称截断的非平凡零点和、原点留数及全部{ref "elementary-series-of-trivial-character-zeros"}[平凡零点初等项]。在好高度，近似与 $`\psi_0(x,\chi)` 的差由三部分控制，即右边界上的 Perron 误差、严格负平凡零点的尾和，以及三条辅助边的积分。

{docstring AnalyticNumberTheory.PrimeDistribution.primitiveCharacterExplicitApproximation}

{docstring AnalyticNumberTheory.PrimeDistribution.norm_primitiveCharacterExplicitApproximation_sub_midpoint_le_edges}

# 同一单位区间内的两个截断高度
%%%
tag := "two-truncations-in-one-unit-interval"
file := "two-truncations-in-one-unit-interval"
%%%

若 $`T,U\in[a,a+1]` 且 $`a>0`，在两个高度间移动时，只会增减这一单位窗中的零点。按重数计数给出 $`O((x/a)\log(q(a+3)))` 的变化量。两高度的先后顺序任意。

{docstring AnalyticNumberTheory.PrimeDistribution.norm_sharpCharacterZeroSum_sub_in_unit_interval}

# 各单位区间中好高度的锐截断公式
%%%
tag := "sharp-character-formula-on-good-heights"
file := "sharp-character-formula-on-good-heights"
%%%

固定模数与原特征后，可在每个单位高度区间选定一个高度，对所有 $`x\ge2` 同时使用。有限误差包含 $`(x/n)(\log^2 x+\log^2(q(n+3)))`，以及截点接近素数幂时的局部项。该局部项由{ref "nearest-distinct-prime-power"}[到最近不同素数幂的距离]控制。

{docstring AnalyticNumberTheory.PrimeDistribution.exists_good_height_primitive_explicit_formula_bound}

# 任意有限高度上的原特征显式公式
%%%
tag := "uniform-sharp-explicit-formula-for-primitive-characters"
file := "uniform-sharp-explicit-formula-for-primitive-characters"
%%%

设 $`\chi` 是模 $`q\ge2` 的原特征，$`x,T\ge2`。以 $`P_\chi(x,T)` 表示{ref "error-in-the-primitive-zero-approximation"}[截断的原特征显式公式]，令 $`d=\langle x\rangle` 为到最近不同素数幂的距离。则有绝对常数 $`C` 使
$$`|P_\chi(x,T)-\psi_0(x,\chi)|\le C\left[\frac{x}{T}\bigl(\log^2 x+\log^2(q(T+3))\bigr)+\log x\min\!\left(1,\frac{x}{Td}\right)\right].`
截断包含 $`|\operatorname{Im}\rho|=T` 的零点。由{ref "two-truncations-in-one-unit-interval"}[单位区间中的高度变化界]，此式也覆盖 $`T` 恰为零点纵坐标的情形。

{docstring AnalyticNumberTheory.PrimeDistribution.uniform_primitive_character_explicit_formula}

# 诱导特征的有限高度公式及整数端点
%%%
tag := "uniform-explicit-formula-for-induced-characters"
file := "uniform-explicit-formula-for-induced-characters"
%%%

对非主特征，{ref "midpoint-character-sums-and-conductor-reduction"}[被删去的 Euler 素数幂]在零点近似和算术中值和中完全抵消。因此{ref "uniform-sharp-explicit-formula-for-primitive-characters"}[误差上界]中的模数可取诱导原特征的导子。在整数 $`N` 处，先补上 $`\chi(N)\Lambda(N)/2` 就得到包含端点的和。此时 $`\langle N\rangle\ge1`，误差可界为 $`O((N/T)(\log^2 N+\log^2(\operatorname{cond}(\chi)(T+3))))`。

{docstring AnalyticNumberTheory.PrimeDistribution.nonprincipal_explicit_error_eq_primitive}

{docstring AnalyticNumberTheory.PrimeDistribution.uniform_nonprincipal_character_explicit_formula}

{docstring AnalyticNumberTheory.PrimeDistribution.one_le_primePowerCutoffDistance_nat}

{docstring AnalyticNumberTheory.PrimeDistribution.uniform_nonprincipal_character_explicit_formula_nat}

# 按导子和截点度量截断误差
%%%
tag := "error-scale-for-a-character-conductor"
file := "error-scale-for-a-character-conductor"
%%%

对模数 $`q`，把{ref "sharp-zeta-formula-at-every-height"}[ζ 公式]中的 $`\log^2(T+3)` 换成 $`\log^2(q(T+3))` 就得到此处的误差尺度。它随正整数 $`q` 单调增加，因而能把不同导子的估计放在同一个模数下比较。整数端点到其他素数幂的距离至少为一，局部误差可吸收到含 $`1/T` 的项中。

{docstring AnalyticNumberTheory.PrimeDistribution.explicitFormulaErrorScale}

{docstring AnalyticNumberTheory.PrimeDistribution.explicitFormulaErrorScale_nonneg}

{docstring AnalyticNumberTheory.PrimeDistribution.explicitFormulaErrorScale_mono_modulus}

{docstring AnalyticNumberTheory.PrimeDistribution.explicitFormulaErrorScale_nat_le}

# 统一的狄利克雷特征有限高度公式
%%%
tag := "sharp-explicit-formula-for-every-character"
file := "sharp-explicit-formula-for-every-character"
%%%

对主特征，算术和与零点近似中扣除的 Euler 素数幂相同，两者之差恰等于普通 ζ 公式的误差。结合{ref "uniform-explicit-formula-for-induced-characters"}[非主特征的导子约化]，所有特征都满足同一个绝对常数下的估计。在整数 $`N` 处加上 $`\chi(N)\Lambda(N)/2` 后，公式对应包含端点的和。

{docstring AnalyticNumberTheory.PrimeDistribution.principal_explicit_error_eq_zeta}

{docstring AnalyticNumberTheory.PrimeDistribution.uniform_character_explicit_formula}

{docstring AnalyticNumberTheory.PrimeDistribution.uniform_character_explicit_formula_nat}

# 既约剩余类中的有限高度显式公式
%%%
tag := "sharp-finite-height-formula-in-a-reduced-class"
file := "sharp-finite-height-formula-in-a-reduced-class"
%%%

以 $`\overline{\chi(a)}/\varphi(q)` 加权平均各特征在同一高度的公式，得到每个既约剩余类中的中值公式。特征数恰为 $`\varphi(q)`，平均后的误差仍由一个绝对常数乘以{ref "error-scale-for-a-character-conductor"}[模数对应的尺度]控制。整数 $`N\equiv a\pmod q` 时补上 $`\Lambda(N)/2`。若此类在截点没有跳跃，就直接得到通常的包含端点计数。

{docstring AnalyticNumberTheory.PrimeDistribution.norm_inv_totient_character_sum_le}

{docstring AnalyticNumberTheory.PrimeDistribution.uniform_progression_explicit_formula}

{docstring AnalyticNumberTheory.PrimeDistribution.uniform_progression_explicit_formula_of_not_primePower}

{docstring AnalyticNumberTheory.PrimeDistribution.uniform_progression_explicit_formula_nat}

# 特征和的截断显式不等式
%%%
tag := "character-truncated-explicit-formula"
file := "character-truncated-explicit-formula"
%%%

{index}[特征和的截断显式公式]设 $`\chi` 是模 $`q` 的非主特征。对所有 $`x\ge4` 和 $`0\le y\le x`，特征和 $`\psi(y,\chi)=\sum_{n\le y}\chi(n)\Lambda(n)` 满足

$$`|\psi(y,\chi)|\ll \sqrt{x}\,(1+\log(qx))^2+\sum_{\substack{L(\rho,\chi)=0,\ 0<\beta<1\\ |\gamma|\le\sqrt{x}}} m(\rho)\,\frac{x^\beta}{1+|\gamma|},\qquad \rho=\beta+i\gamma.`

这里 $`m(\rho)` 是解析重数，隐常数是绝对常数。零点和同时包含正、负虚部和实零点。同一右端控制区间 $`[0,x]` 中的每个截点，也适用于模数超过 $`\sqrt{x}` 的情形。

{docstring nonprincipal_psi_truncated_explicit_bound}

对本原特征，证明在半整数 $`h=\lfloor y\rfloor+1/2` 处使用 Perron 公式。把整函数权 $`g_h(s)=(h^s-1)/s`（其中 $`g_h(0)=\log h`）乘以完成的 $`L` 函数的对数导数，再把积分移到 $`\Re s=-1/2`。每个零点贡献 $`m(\rho)g_h(\rho)`。对于靠近原点的零点，泛函方程将它与同一高度的 $`1-\overline\rho` 配对，二者重数相同，由此得到上式中的零点权。

{docstring AnalyticNumberTheory.DirichletLFunctions.sum_norm_perronDifferenceWeight_le}

由本原特征诱导到模 $`q` 时，临界带内的零点及重数保持不变。von Mangoldt 和中新出现的误差只来自整除 $`q` 的素数幂，可并入平方根误差项。

对于 $`1\le y\le x`，还可以保留留数的复数值，得到固定高度的显式公式

$$`\psi(y,\chi)=-\sum_{|\gamma|\le\sqrt{x}}m(\rho)\frac{y^\rho-1}{\rho}
+O\!\left(\sqrt{x}\,(1+\log(qx))^2\right).`

零点取自 $`0<\Re\rho<1`。在 $`y=1` 处，零点权都为零。一般截点由半整数移来，核对 $`y` 的导数是 $`y^{\rho-1}`，模至多为一。再用单位高度区间中的零点数估计，把避开零点所选的高度移至 $`\sqrt{x}`。

{docstring nonprincipal_psi_signed_explicit_formula}

# 可选截断高度的显式公式
%%%
tag := "explicit-formula-height"
file := "explicit-formula-height"
%%%

{index}[截断高度]取一个非主 Dirichlet 特征 $`\chi\bmod q`，并选定 $`0<T\le\sqrt{x}`。对每个实数端点 $`1\le y\le x`，都有

$$`\psi(y,\chi)
=-\sum_{\substack{L(\rho,\chi)=0,\ 0<\Re\rho<1\\ |\Im\rho|\le T}}
m(\rho)\frac{y^\rho-1}{\rho}
+O\!\left(\frac{x}{T}(1+\log(qx))^2\right).`

隐常数与模数、特征、端点和高度都无关。边界 $`|\Im\rho|=T` 上的零点计入和中。取 $`T=\sqrt{x}` 即得{ref "character-truncated-explicit-formula"}[平方根高度的公式]。取较小的 $`T` 会增大截断误差，同时缩短需要考察的零点区间。

{docstring nonprincipal_psi_signed_explicit_at_height}

当 $`T\ge8` 时，在半整数处使用 Perron 公式，并在 $`[T-3/4,T-1/4]` 中选取避开零点的积分高度。最后移回 $`T` 时，只有宽度至多为一的水平带内的零点会改变留数和。

{docstring perron_halfInteger_height_parameters}

{docstring primitive_signed_explicit_at_height_of_perron}

当 $`0<T\le8` 时，实部在 $`(0,1)`、虚部在 $`[-8,8]` 内的零点个数可由 Jensen 估计控制。正则化权在 $`y=1` 时为零，因此同一公式包括左端点。对非本原特征，诱导保持临界带内的零点及其重数，特征和的差来自整除模数的素数幂。

{docstring nonprincipal_psi_signed_explicit_small_height}

{docstring primitive_signed_explicit_height_of_perron}

# 显式公式中靠近一的零点
%%%
tag := "rightmost-character-zeros"
file := "rightmost-character-zeros"
%%%

{index}[例外实零点的显式项]对非主特征 $`\chi`，在{ref "explicit-formula-height"}[可选高度的显式公式]中只保留 $`\Re\rho\ge\sigma` 的零点。记剩下的复数和为 $`R_\chi(y;\sigma,T)`，记 $`N_\chi(T)` 为临界带内虚部绝对值至多 $`T` 的零点总数，两者都计重数。对 $`1\le y\le x`、$`0<T\le\sqrt{x}` 和任意实数 $`\sigma`，有

$$`\left\lvert\psi(y,\chi)+R_\chi(y;\sigma,T)\right\rvert
\le C\,\frac{x}{T}(1+\log(qx))^2+N_\chi(T)(\log x)x^\sigma.`

被删去的每个零点 $`\rho` 满足 $`\Re\rho<\sigma`。从积分 $`\int_0^{\log y}e^{\rho v}\,dv` 可得其权的模至多为 $`(\log y)y^{\Re\rho}`，即使零点非常接近原点也适用。

{docstring rightmostPerronZeroSum}

{docstring norm_characterPerronZeroSum_sub_rightmost}

{docstring nonprincipal_psi_rightmost_explicit}

若 $`\sigma\ge 1-c/\log(q(T+2))`，经典无零区域表明保留的零点集至多含有一个元素。只要它非空，特征就是实特征，唯一的零点 $`\beta` 是单实零点。此时 $`R_\chi(y;\sigma,T)=(y^\beta-1)/\beta`，同一个 $`\beta` 适用于所有端点。

{docstring nonprincipalDensityFinset_zeroFree_cases}

{docstring rightmostPerronZeroSum_of_singleton}

在整个范围 $`q\le Q` 内取公共边界 $`1-c/\log((Q+2)(T+2))`，{ref "page-prime-progressions"}[Page 定理]还保证：至多只有一个本原特征所诱导的特征能留下零点。这个本原特征的选择与 $`T` 无关。

{docstring page_nonprincipalDensityFinset_empty}

# 小模数特征和的例外主项
%%%
tag := "exceptional-character-main-term"
file := "exceptional-character-main-term"
%%%

{index}[例外特征和的主项]存在绝对正常数 $`\kappa,C`。给定 $`x\ge2`，置 $`u=\sqrt{\log x}`，考虑模数 $`q\le e^{\kappa u}` 的所有非主特征。除了可能由同一个本原实特征诱导的特征以外，任意 $`1\le y\le x` 都满足

$$`\lvert\psi(y,\chi)\rvert\le Cx e^{-\kappa u/2}.`

若在无零区域中保留了一个零点，它是单实零点 $`1/2\le\beta<1`。这时对上述每一个 $`y` 都有

$$`\left\lvert\psi(y,\chi)+\frac{y^\beta-1}{\beta}\right\rvert
\le Cx e^{-\kappa u/2}.`

例外本原特征的选择对这批模数同时有效。实零点的贡献保留了符号；在 $`y=1` 处它等于零。

{docstring page_psi_exceptional_explicit}

在{ref "rightmost-character-zeros"}[只保留右侧零点的公式]中，若 $`T^2x^\sigma\le x`，则被删去零点的总贡献可并入 Perron 截断误差。取 $`\sigma=1-2\log T/\log x` 时恰好有 $`T^2x^\sigma=x`。

{docstring nonprincipal_psi_balanced_explicit}

{docstring height_sq_mul_rpow_balanced}

取 $`T=e^{\kappa u}` 后，实部边界变成 $`1-2\kappa/u`。对充分小的绝对常数 $`\kappa`，它同时落在经典无零区域和 Page 的公共无零区域内。余项中的对数因子可以用 $`e^{\kappa u/2}` 吸收。

{docstring sqrtLog_zeroFreeThreshold}

{docstring nonprincipal_psi_sqrtLog_explicit}

# 把对数模数置于 Page 范围
%%%
tag := "logarithmic-moduli-in-the-page-range"
file := "logarithmic-moduli-in-the-page-range"
%%%

写 $`L=\log x`。当 $`L\ge1` 且 $`L\ge(8/\kappa)^4` 时，$`L^{2-\varepsilon}\le e^{\kappa\sqrt L}`。这给出了应用{ref "exceptional-character-main-term"}[Page 特征估计]的明确门槛。若 $`q\le L^{2-\varepsilon}` 且幂指数为正，有正整数模数就已保证 $`L\ge1`。在此范围还同时有 $`q\le x`。

{docstring AnalyticNumberTheory.PrimeDistribution.logPower_le_page_range}

{docstring AnalyticNumberTheory.PrimeDistribution.one_le_of_logPower_modulus}

{docstring AnalyticNumberTheory.PrimeDistribution.logPower_le_exp}

# 小对数模数中非主特征和的抵消
%%%
tag := "effective-character-sums-at-logarithmic-moduli"
file := "effective-character-sums-at-logarithmic-moduli"
%%%

固定 $`0<\varepsilon\le1/2`，令 $`q\le(\log x)^{2-\varepsilon}`。Page 公式至多保留一个实零点项，其绝对值由{ref "explicit-real-zero-gap-for-logarithmic-moduli"}[数值化间距]控制。于是所有非主特征在每个 $`1\le y\le x` 处都满足 $`|\psi(y,\chi)|\le C_\varepsilon x\exp(-c_\varepsilon(\log x)^{\varepsilon/3})`。指数常数取 Page 常数的一半与实零点间距系数的较小值。

{docstring AnalyticNumberTheory.PrimeDistribution.effective_logPower_nonprincipal_psi}

# 小对数模数中 ψ 和 θ 的一致估计
%%%
tag := "effective-chebyshev-counts-at-logarithmic-moduli"
file := "effective-chebyshev-counts-at-logarithmic-moduli"
%%%

对每个既约类 $`a\bmod q`，{ref "effective-character-sums-at-logarithmic-moduli"}[非主特征和估计]与主特征的素数定理合起来得到

$$`\left|\psi(y;q,a)-\frac y{\varphi(q)}\right|\le C_\varepsilon x\exp\!\big(-c_\varepsilon(\log x)^{\varepsilon/3}\big).`

同一对常数对 $`\theta(y;q,a)` 也成立，因为高次素数幂的总贡献是 $`O(\sqrt y)`。两条结论同时覆盖 $`1\le y\le x`，可以直接交给分部求和使用。

{docstring AnalyticNumberTheory.PrimeDistribution.effective_logPower_psiAP_thetaAP}

# 从 θ 的主项推出素数计数主项
%%%
tag := "from-a-theta-model-to-a-prime-count"
file := "from-a-theta-model-to-a-prime-count"
%%%

若 $`\theta(t;q,a)` 在 $`[2,x]` 上与可微主项 $`F(t)` 相差至多 $`E`，应用{ref "removing-a-logarithmic-weight"}[除去对数权的 Abel 公式]可得 $`\pi(x;q,a)` 与 $`F(2)/\log2+\int_2^x F'(t)/\log t\,dt` 相差至多 $`E/\log 2`。取 $`F(t)=t/\varphi(q)` 时，$`\operatorname{Li}(x)=\int_2^x dt/\log t` 的下端归一化贡献为 $`2/(\varphi(q)\log2)`。

{docstring AnalyticNumberTheory.PrimeDistribution.abs_piAP_sub_density_integral_le}

{docstring AnalyticNumberTheory.PrimeDistribution.abs_piAP_sub_logIntegral_of_uniform_theta}

# 小对数模数中的普通素数计数
%%%
tag := "effective-prime-counts-at-logarithmic-moduli"
file := "effective-prime-counts-at-logarithmic-moduli"
%%%

取 $`0<\varepsilon\le1/2`。在 $`x\ge2`、$`1\le q\le(\log x)^{2-\varepsilon}` 和 $`(a,q)=1` 的范围内，有

$$`\left|\pi(x;q,a)-\frac{\operatorname{Li}(x)}{\varphi(q)}\right|\le C_\varepsilon x\exp\!\big(-c_\varepsilon(\log x)^{\varepsilon/3}\big).`

证明将{ref "effective-chebyshev-counts-at-logarithmic-moduli"}[所有中间端点的 θ 估计]用于{ref "from-a-theta-model-to-a-prime-count"}[分部求和]。小端点贡献被统一吸收到同一误差中。

{docstring AnalyticNumberTheory.PrimeDistribution.effective_logPower_piAP}

# 把特征和近似传给指定剩余类
%%%
tag := "passing-character-models-to-a-residue-class"
file := "passing-character-models-to-a-residue-class"
%%%

用 $`\overline{\chi(a)}/\varphi(q)` 对特征族求平均，就得到它在剩余类 $`a` 上的分量。平均与减法可交换，只含一个特征的项可直接求值。逐特征逼近 $`\psi(y,\chi)` 的误差若都至多为 $`E`，则近似的平均与 $`\psi(y;q,a)` 相差也至多为 $`E`。

{docstring AnalyticNumberTheory.PrimeDistribution.characterClassAverage}

{docstring AnalyticNumberTheory.PrimeDistribution.characterClassAverage_sub}

{docstring AnalyticNumberTheory.PrimeDistribution.characterClassAverage_single}

{docstring AnalyticNumberTheory.PrimeDistribution.norm_psiAP_sub_characterClassAverage_le}

# 每个模数上共同的例外特征
%%%
tag := "one-exceptional-character-at-each-level"
file := "one-exceptional-character-at-each-level"
%%%

固定上界 $`x`，Page 定理在 $`q\le e^{\kappa\sqrt{\log x}}` 的全部模数中给出同一个可能的本原诱导对。由{ref "recovering-a-character-at-a-fixed-level"}[诱导特征的唯一性]，每个模数至多需要保留一个特征。记录它的实性、简单实零点 $`1/2\le\beta<1` 及其重数后，同一选择适用于所有 $`1\le y\le x`。特征和的端点修正取 $`(y^\beta-1)/\beta`，在 $`y=1` 处消失。

{docstring AnalyticNumberTheory.PrimeDistribution.ProgressionExceptionalZero}

{docstring AnalyticNumberTheory.PrimeDistribution.exceptionalCharacterCorrection}

{docstring AnalyticNumberTheory.PrimeDistribution.exceptionalCharacterCorrection_principal}

{docstring AnalyticNumberTheory.PrimeDistribution.page_character_models}

# 例外零点在各剩余类中的符号
%%%
tag := "signed-exceptional-power-in-a-residue-class"
file := "signed-exceptional-power-in-a-residue-class"
%%%

例外特征为实特征，归一化的{ref "passing-character-models-to-a-residue-class"}[特征平均]给出实主项

$$`M(y;q,a)=\frac{y-\chi(a)y^\beta/\beta}{\varphi(q)}.`

若没有例外特征，就取 $`M(y;q,a)=y/\varphi(q)`。特征和从一开始计数，首先得到的是 $`M(y;q,a)-M(1;q,a)`，对 $`|M(1;q,a)|` 的界可以把下端点贡献吸收到余项中。

{docstring AnalyticNumberTheory.PrimeDistribution.progressionExceptionalPower}

{docstring AnalyticNumberTheory.PrimeDistribution.progressionPowerMain}

{docstring AnalyticNumberTheory.PrimeDistribution.abs_progressionPowerMain_le}

{docstring AnalyticNumberTheory.PrimeDistribution.characterClassAverage_exceptionalCorrection}

{docstring AnalyticNumberTheory.PrimeDistribution.characterClassAverage_page_model}

# 带例外实零点的 ψ 和 θ 素数定理
%%%
tag := "exceptional-prime-number-theorem-for-chebyshev-counts"
file := "exceptional-prime-number-theorem-for-chebyshev-counts"
%%%

对每个既约类，$`\psi(y;q,a)` 与 $`\theta(y;q,a)` 都以{ref "signed-exceptional-power-in-a-residue-class"}[同一个有符号幂函数]为主项。误差可由 $`Cx\exp(-c\sqrt{\log x})` 控制，对所有 $`1\le y\le x` 一致。先在整个模数范围内选定可能的例外诱导对，再为每个模数确定例外特征。这个选择与剩余类和计数端点无关。

{docstring AnalyticNumberTheory.PrimeDistribution.page_height_le_cutoff}

{docstring AnalyticNumberTheory.PrimeDistribution.one_le_page_error_scale}

{docstring AnalyticNumberTheory.PrimeDistribution.page_psiAP_thetaAP_exceptional}

# 例外密度与次要对数积分
%%%
tag := "exceptional-density-and-its-logarithmic-integral"
file := "exceptional-density-and-its-logarithmic-integral"
%%%

对例外幂 $`\chi(a)t^\beta/\beta` 求导得到 $`\chi(a)t^{\beta-1}`。把{ref "signed-exceptional-power-in-a-residue-class"}[主项的导数]除以 $`\log t`，从二积分到 $`x`，便得到普通素数计数中的主项

$$`\frac{1}{\varphi(q)}\left(\operatorname{Li}(x)-\chi(a)\int_2^x\frac{t^{\beta-1}}{\log t}\,dt\right).`

此处 $`\operatorname{Li}(2)=0`。若没有例外特征，次要积分恒为零。

{docstring AnalyticNumberTheory.PrimeDistribution.progressionExceptionalDensity}

{docstring AnalyticNumberTheory.PrimeDistribution.progressionExceptionalPrimeIntegral}

{docstring AnalyticNumberTheory.PrimeDistribution.progressionExceptionalPrimeIntegral_some}

{docstring AnalyticNumberTheory.PrimeDistribution.hasDerivAt_progressionPowerMain}

{docstring AnalyticNumberTheory.PrimeDistribution.continuousOn_progressionExceptionalDensity}

{docstring AnalyticNumberTheory.PrimeDistribution.integral_progression_density_div_log}

# 同一例外零点下的三种素数计数
%%%
tag := "page-exceptional-prime-counts"
file := "page-exceptional-prime-counts"
%%%

对 $`q\le e^{\kappa\sqrt{\log x}}`，同一个可能的例外特征同时决定 $`\psi`、$`\theta` 和 $`\pi` 的主项。前两者使用{ref "exceptional-prime-number-theorem-for-chebyshev-counts"}[例外幂]，普通素数计数使用{ref "exceptional-density-and-its-logarithmic-integral"}[次要对数积分]。借助{ref "from-a-theta-model-to-a-prime-count"}[对整个区间的一致分部求和估计]，三种误差都至多为 $`Cx\exp(-c\sqrt{\log x})`，其中常数与模数、既约剩余类及端点无关。

{docstring AnalyticNumberTheory.PrimeDistribution.page_exceptional_prime_counts}

# 给定模数上界时的实零点间距
%%%
tag := "real-zero-gap-for-a-fixed-modulus-window"
file := "real-zero-gap-for-a-fixed-modulus-window"
%%%

先固定 $`Q\ge3`。Page 定理给出至多一个例外导子 $`d`。对 $`q\le Q`、$`d\nmid q`，任何模 $`q` 的非主特征的实零点 $`\beta` 都满足 $`1-\beta\ge b/(3\log Q)`。取 $`d=0` 表示所有正模数都可用。把间距乘以 $`\log x` 再取指数，就得到 $`x^\beta` 的一致上界。

{docstring AnalyticNumberTheory.PrimeDistribution.PageRealZeroWindow}

{docstring AnalyticNumberTheory.PrimeDistribution.exists_page_real_zero_window}

{docstring AnalyticNumberTheory.PrimeDistribution.page_exceptional_conductor_lower_bound}

{docstring AnalyticNumberTheory.PrimeDistribution.rpow_le_of_page_window_gap}

# 例外导子至少有多大
%%%
tag := "size-of-the-excluded-page-conductor"
file := "size-of-the-excluded-page-conductor"
%%%

设 $`d` 是 $`Q` 所对应的例外导子。当 $`\log Q\ge3` 时，二次特征的实零点下界给出 $`d\ge(\log Q)^2/[M^2(\log\log Q)^4]`，其中 $`M=\max(1,7776b/\pi)`。将 $`3\le Q<e^3` 单独估计，就得到对全部 $`Q\ge3` 成立的 $`d\ge k(\log Q)^2/(\log\log Q)^8`。

{docstring AnalyticNumberTheory.PrimeDistribution.page_conductor_log_fourth_bound}

{docstring AnalyticNumberTheory.PrimeDistribution.page_conductor_log_eighth_bound}

# 由大模数同余类的稀疏性估计 ψ 与 θ
%%%
tag := "sparsity-of-large-progression-moduli"
file := "sparsity-of-large-progression-moduli"
%%%

当 $`e^{\kappa\sqrt{\log x}}\le q\le x` 时，一个同余类在 $`[1,x]` 内至多出现 $`x/q+1` 次。给素数加上权 $`\log p` 并估计较高的素数幂，便能对所有 $`1\le t\le x` 控制 $`\psi(t;q,a)` 与 $`\theta(t;q,a)`。主项 $`t/\varphi(q)` 中的比值 $`q/\varphi(q)` 也由 $`\log x` 控制。最后误差为 $`O_\kappa(xe^{-(\kappa/2)\sqrt{\log x}})`。

{docstring AnalyticNumberTheory.PrimeDistribution.div_totient_le_log_cutoff}

{docstring AnalyticNumberTheory.PrimeDistribution.large_modulus_psiAP_thetaAP}

# 模数范围内的例外幂次项
%%%
tag := "bounding-the-secondary-power-in-a-modulus-window"
file := "bounding-the-secondary-power-in-a-modulus-window"
%%%

在同余类 $`a\bmod q` 中，例外主项的分子含有 $`\chi(a)t^\beta/\beta`。由 $`|\chi(a)|\le1`、$`\beta\ge1/2` 及 $`d\nmid q` 时的实零点间距，这一项的绝对值至多为 $`2x\exp[-(b/3)\log x/\log Q]`，对全部 $`1\le t\le x` 成立。

{docstring AnalyticNumberTheory.PrimeDistribution.abs_progressionExceptionalPower_le_window}

{docstring AnalyticNumberTheory.PrimeDistribution.abs_progressionPowerMain_sub_linear_le_window}

# 两个指数误差下的 ψ 与 θ
%%%
tag := "two-exponential-errors-for-chebyshev-counts"
file := "two-exponential-errors-for-chebyshev-counts"
%%%

给定 $`3\le Q\le x`。较小的模数使用{ref "exceptional-prime-number-theorem-for-chebyshev-counts"}[带例外零点的素数定理]，较大的模数直接估计一个同余类的项数。对所有 $`q\le Q` 且 $`d\nmid q` 的既约类，两段估计共同给出主项 $`t/\varphi(q)`。两个误差分别为 $`xe^{-c\sqrt{\log x}}` 和 $`xe^{-c\log x/\log Q}`。

{docstring AnalyticNumberTheory.PrimeDistribution.pageWindowError}

{docstring AnalyticNumberTheory.PrimeDistribution.one_le_pageWindowError}

{docstring AnalyticNumberTheory.PrimeDistribution.page_window_psiAP_thetaAP}

# 避开例外导子倍数后的素数计数
%%%
tag := "uniform-prime-counts-outside-exceptional-multiples"
file := "uniform-prime-counts-outside-exceptional-multiples"
%%%

先给定 $`Q\ge3`，只依赖于 $`Q` 选取例外导子 $`d`。随后 $`x\ge Q` 可以任意变化。对每个 $`q\le Q`、$`d\nmid q` 和 $`(a,q)=1`，普通素数计数 $`\pi(x;q,a)` 的主项为 $`\operatorname{Li}(x)/\varphi(q)`，误差由同样的两个指数项控制。证明在整个 $`[2,x]` 上对 $`\theta` 作 Abel 分部求和。定理同时给出 $`d` 存在时的下界。

{docstring AnalyticNumberTheory.PrimeDistribution.page_window_prime_counts}

# Siegel–Walfisz 定理对整段端点的一致性
%%%
tag := "siegel-walfisz-at-every-partial-endpoint"
file := "siegel-walfisz-at-every-partial-endpoint"
%%%

令 $`q\le(\log x)^A`，其中模数上界在固定的 $`x` 处选定。对每个 $`0\le y\le x`，$`\theta(y;q,a)-y/\varphi(q)` 都由 $`C_Axe^{-c_A\sqrt{\log x}}` 控制。小于 $`\sqrt{x}` 的端点可直接估计；较大的端点满足 $`\log y\ge(\log x)/2`，可应用普通 Siegel–Walfisz 定理。

{docstring AnalyticNumberTheory.PrimeDistribution.abs_thetaAP_sub_linear_le_endpoint}

{docstring AnalyticNumberTheory.PrimeDistribution.siegelWalfisz_thetaAP_uniform_endpoints}

{docstring AnalyticNumberTheory.PrimeDistribution.siegelWalfisz_thetaAP_uniform_log_power}

# 严格截点处的素数权和
%%%
tag := "strict-prime-cutoffs-in-a-reduced-class"
file := "strict-prime-cutoffs-in-a-reduced-class"
%%%

严格求和 $`\sum_{p<y,\,p\equiv a\bmod q}\log p` 位于两个闭截点 $`\max(y-1,0)` 和 $`y` 的 Chebyshev 和之间。两处主项相差至多 $`1/\varphi(q)`，故每个固定的对数幂节省仍对所有严格端点一致成立。这样可直接处理素数差恰在边界上的情形。

{docstring AnalyticNumberTheory.PrimeDistribution.strictThetaAP}

{docstring AnalyticNumberTheory.PrimeDistribution.strictThetaAP_eq_filter}

{docstring AnalyticNumberTheory.PrimeDistribution.strictThetaAP_between}

{docstring AnalyticNumberTheory.PrimeDistribution.siegelWalfisz_strictThetaAP_uniform}

# 主特征和的统一端点误差
%%%
tag := "principal-uniform-main-term"
file := "principal-uniform-main-term"
%%%

给定 $`x\ge2`，对所有 $`1\le y\le x` 和 $`1\le q\le x`，模 $`q` 的主特征 $`\chi_0` 同时满足

$$`\lvert\psi(y,\chi_0)-(y-1)\rvert\le Cx e^{-b\sqrt{\log x}},`

其中 $`b,C` 为绝对正常数。选用 $`y-1` 作主项使它在左端点等于零，导数恒为一。这使{ref "exceptional-fourier-term"}[傅里叶部分求和]可直接用于主特征。

{docstring principal_psi_sub_linear_uniform_exp}

证明先统一普通 $`\psi(y)-y` 的误差。在 $`y\le 2\sqrt{x}` 时用 Chebyshev 的初等估计；在其余区间应用素数定理，利用 $`\log y\ge(\log x)/2` 把指数误差移到同一尺度。由 $`\psi(y)` 换到主特征时，被删去的素数幂总权至多为 $`(\log q)(\log y)/\log 2`。

{docstring abs_psi_sub_id_uniform_exp}

{docstring log_modulus_partial_le_sqrt}

对任意实数 $`b`，配方给出 $`\sqrt{x}\le e^{b^2/2}xe^{-b\sqrt{\log x}}`，所以平方根量级的误差可吸收进上述余项。

{docstring sqrt_le_exp_sqrtLog_error}
