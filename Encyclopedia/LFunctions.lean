import AnalyticNumberTheory.DirichletLFunctions.PeriodicRiemannSiegel
import AnalyticNumberTheory.DirichletLFunctions.PeriodicLogFreeApproximation
import AnalyticNumberTheory.DirichletLFunctions.PrimitiveApproximateFunctionalEquation
import AnalyticNumberTheory.DirichletLFunctions.PeriodicApproximateFunctionalEquation
import AnalyticNumberTheory.DirichletLFunctions.CyclotomicLogValues
import AnalyticNumberTheory.DirichletLFunctions.ParityLogValues
import AnalyticNumberTheory.DirichletLFunctions.LegendreSpecialValues
import AnalyticNumberTheory.DirichletLFunctions.LegendreSineProducts
import AnalyticNumberTheory.DirichletLFunctions.QuadraticCyclotomicProducts
import AnalyticNumberTheory.DirichletLFunctions.QuadraticCyclotomicNorm
import AnalyticNumberTheory.DirichletLFunctions.FunctionalEquation
import AnalyticNumberTheory.DirichletLFunctions.ZeroCounting
import VersoManual

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open AnalyticNumberTheory.DirichletLFunctions

#doc (Manual) "Dirichlet L 函数的函数方程与零点计数" =>
%%%
tag := "dirichlet-functional-equation"
file := "dirichlet-functional-equation"
%%%

{index}[Dirichlet L 函数]设 $`\chi` 是模 $`q` 的原特征。对 $`L(s,\chi)` 补上由特征奇偶性决定的 Gamma 因子，可将 $`1-s` 处的值与共轭特征在 $`s` 处的值联系起来。Lean 采用的补全函数将模数幂单独列出，因此下式右端显式含有 $`q^{s-1/2}`。

{docstring completedLFunction_one_sub_primitive}

归一化 Gauss 和给出的根数决定相位。它的模为一，所以对函数方程两边取绝对值时，根数这一项消失。

{docstring norm_rootNumber_primitive}

# 用分圆对数计算原始特征的 L 值
%%%
tag := "cyclotomic-log-values"
file := "cyclotomic-log-values"
%%%

{index}[分圆对数]设 $`\chi` 是模 $`q` 的原始非主特征，$`\zeta_q=e^{2\pi i/q}`，并记 $`\tau(\bar\chi)=\sum_{a\bmod q}\bar\chi(a)\zeta_q^a`。在 $`s=1` 处，通常以无穷级数定义的值可用有限个复对数计算：

$$`L(1,\chi)=-\frac{1}{\tau(\bar\chi)}\sum_{a=1}^{q-1}\bar\chi(a)\log(1-\zeta_q^a).`

这里取主值对数。非零剩余类给出的 $`1-\zeta_q^a` 都落在开右半平面。Lean 对所有剩余类求和，$`a=0` 处的系数为零。

{docstring LFunction_one_eq_cyclotomicLog}

先引入 $`|z|<1`。对每个 $`a` 展开 $`-\log(1-z\zeta_q^a)`，再对 $`a` 求和。次数 $`n` 的系数含有的 Gauss 和等于 $`\chi(n)\tau(\bar\chi)`，于是

$$`\tau(\bar\chi)\sum_{n\ge1}\frac{\chi(n)}n z^n=-\sum_{a\bmod q}\bar\chi(a)\log(1-z\zeta_q^a).`

{docstring gaussSum_mul_harmonic_abel_eq}

因 $`\chi` 非主，普通调和部分和收敛到 $`L(1,\chi)`。沿实半径令 $`z\uparrow1`，Abel 极限定理给出左端极限，右端只须逐项取极限。这一步也说明有限公式如何处理边界上的条件收敛。

{docstring tendsto_char_harmonic_abel}

{docstring gaussSum_mul_LFunction_one_eq_cyclotomicLog}

# 奇偶特征在一处的有限公式
%%%
tag := "parity-log-values"
file := "parity-log-values"
%%%

在{ref "cyclotomic-log-values"}[分圆对数公式]中，令 $`\theta_a=\pi a/q`，其中 $`1\le a<q`。恒等式 $`1-e^{2i\theta}=2\sin\theta\,e^{i(\theta-\pi/2)}` 给出弦的长度和辐角。由于 $`0<\theta<\pi`，长度为正，辐角位于 $`(-\pi/2,\pi/2)`，所以主值对数为

$$`\log(1-e^{2i\theta})=\log(2\sin\theta)+i(\theta-\pi/2).`

{docstring AnalyticNumberTheory.AnalyticTools.log_one_sub_exp_two_mul_I}

{docstring AnalyticNumberTheory.AnalyticTools.log_one_sub_stdAddChar}

将 $`a` 与 $`q-a` 配对，两项的弦长相等，辐角互为相反数。设 $`\chi` 原始非主，$`\tau=\tau(\bar\chi)`。若 $`\chi(-1)=1`，辐角相消，得到

$$`L(1,\chi)=-\frac1\tau\sum_{a=1}^{q-1}\bar\chi(a)\log\bigl(2\sin(\pi a/q)\bigr).`

{docstring LFunction_one_even_eq_log_sine}

若 $`\chi(-1)=-1`，对数长度相消。又因 $`\sum_a\bar\chi(a)=0`，辐角中的常数 $`-\pi/2` 也消失，留下剩余类代表元的一次矩：

$$`L(1,\chi)=-\frac{\pi i}{q\tau}\sum_{a=1}^{q-1}a\,\bar\chi(a).`

{docstring LFunction_one_odd_eq_first_moment}

# 素数模二次特征的具体 L 值
%%%
tag := "legendre-special-values"
file := "legendre-special-values"
%%%

令 $`\chi_p(n)=\bigl(\frac np\bigr)` 为奇素数 $`p` 的 Legendre 特征。它等于自己的逆特征，且 $`\chi_p(-1)` 由 $`p\bmod4` 决定。在{ref "parity-log-values"}[奇偶特征公式]中代入{ref "quadratic-gauss-evaluation"}[标准 Gauss 和的精确相位]，就得到实数公式。

{docstring legendreCharacter_neg_one}

当 $`p\equiv1\pmod4` 时，$`\tau(\chi_p)=\sqrt p`，于是

$$`L(1,\chi_p)=-\frac1{\sqrt p}\sum_{n=1}^{p-1}\left(\frac np\right)\log\bigl(2\sin(\pi n/p)\bigr).`

{docstring legendre_LFunction_one_of_one_mod_four}

当 $`p\equiv3\pmod4` 时，$`\tau(\chi_p)=i\sqrt p`，故

$$`L(1,\chi_p)=-\frac{\pi}{p\sqrt p}\sum_{n=1}^{p-1}n\left(\frac np\right).`

{docstring legendre_LFunction_one_of_three_mod_four}

例如，模 $`3` 时一次矩为 $`1-2=-1`，从而 $`L(1,\chi_3)=\pi/(3\sqrt3)`。模 $`5` 时，二次剩余为 $`1,4`，非剩余为 $`2,3`。把相同弦长的项合并，再用 $`\sin(2\pi/5)/\sin(\pi/5)=2\cos(\pi/5)=(1+\sqrt5)/2`，得到

$$`L(1,\chi_5)=\frac2{\sqrt5}\log\frac{1+\sqrt5}{2}.`

{docstring legendre_LFunction_three_one}

{docstring legendre_LFunction_five_one}

# 二次剩余与非剩余的正弦乘积
%%%
tag := "legendre-sine-products"
file := "legendre-sine-products"
%%%

取奇素数 $`p`。将 $`1,\ldots,p-1` 分成二次剩余集合 $`R` 与二次非剩余集合 $`N`。两个集合各有 $`(p-1)/2` 个元素。任给实权 $`W`，Legendre 加权和就是 $`W` 在 $`R` 上的和减去它在 $`N` 上的和。

{docstring sum_legendre_eq_residues_sub_nonresidues}

{docstring card_quadraticResidueReps_eq_nonresidues}

记 $`P_R=\prod_{a\in R}\sin(\pi a/p)`，$`P_N=\prod_{a\in N}\sin(\pi a/p)`。由{ref "cyclotomic-chord-products"}[全部弦长的乘积]，$`2^{p-1}P_RP_N=p`。取 $`W(a)=\log(2\sin(\pi a/p))`，两类项数相等，$`\log2` 抵消，余下的和给出 $`\log(P_N/P_R)`。

{docstring prod_quadratic_chords}

{docstring log_legendreSineRatio}

当 $`p\equiv1\pmod4` 时，{ref "legendre-special-values"}[特殊值公式]成为

$$`L(1,\chi_p)=\frac{1}{\sqrt p}\log\frac{P_N}{P_R}.`

实非主特征在一处取正值，故 $`P_N>P_R`。例如 $`p=5` 时，乘积之比为 $`\bigl((1+\sqrt5)/2\bigr)^2`。

{docstring legendre_LFunction_one_eq_log_sineRatio}

{docstring one_lt_legendreSineRatio}

# 分圆因子在一处的值与弦长
%%%
tag := "quadratic-cyclotomic-products"
file := "quadratic-cyclotomic-products"
%%%

记 $`P_R,P_N` 为二次剩余、非剩余对应的{ref "quadratic-class-polynomials"}[分圆因子]。在 $`X=1` 处，两个多项式的值分别为复数乘积 $`\prod(1-\zeta^a)`。合并两组因子，{ref "cyclotomic-chord-products"}[完整的单位根乘积]给出

$$`P_R(1)P_N(1)=p.`

{docstring prod_legendreClasses_eq_reps}

{docstring eval_one_quadraticClassPolynomial}

{docstring eval_one_quadraticClassPolynomial_mul}

每个因子的模是弦长 $`2\sin(\pi a/p)`。在两组绝对值之比中，出现的因子 $`2` 个数相同，因此 $`|P_N(1)|/|P_R(1)|` 恰好等于{ref "legendre-sine-products"}[正弦乘积比] $`Q`。对 $`p\equiv1\pmod4`，这说明 $`|P_N(1)|>|P_R(1)|`。

{docstring legendreSineRatio_eq_norm_classPolynomials}

{docstring norm_eval_one_residue_lt_nonresidue}

# 二次正弦乘积比的整数范数方程
%%%
tag := "quadratic-cyclotomic-norm"
file := "quadratic-cyclotomic-norm"
%%%

对 $`p\equiv1\pmod4` 的素数，把{ref "quadratic-cyclotomic-descent"}[整系数多项式表示]中的 $`X` 取为一，设 $`y=Y(1), z=Z(1)`。由{ref "quadratic-cyclotomic-products"}[两个分圆因子在一处的乘积]等于 $`p`，得到

$$`y^2-pz^2=4p,\qquad Q=\frac{y+\sqrt p\,z}{y-\sqrt p\,z}.`

分子与分母乘积为正，所以这里的商为正。又因为非剩余类因子的模严格较大，两者相等的情形不可能发生，故 $`z\ne0`。因此正弦乘积比 $`Q` 是二次域中的元素，$`L(1,\chi_p)` 则等于它的实对数除以 $`\sqrt p`。

{docstring exists_int_quadraticClassPolynomials_nonzero}

{docstring exists_int_legendreSineRatio_norm}

以 $`p=5` 为例，可取 $`y=5,\ z=1`，于是 $`y^2-5z^2=20`，而 $`Q=(5+\sqrt5)/(5-\sqrt5)=(3+\sqrt5)/2`。

# 按导子计数零点
%%%
file := "conductor-zero-count"
tag := "conductor-zero-count"
%%%

{index}[Riemann–von Mangoldt 公式]设 $`f` 为特征 $`\chi` 的导子。令 $`N_\chi(T)` 为开临界带内满足 $`|\operatorname{Im}\rho|\le T` 的零点数，每个零点按重数计入。对所有 $`T\ge 2`，有

$$`N_\chi(T)=\frac{T}{\pi}\log\frac{fT}{2\pi e}+O(\log(fT)).`

同一个误差常数适用于所有模数、所有特征及所有这样的高度。原始特征的证明对矩形边界应用辐角原理。非原始特征比诱导它的原始特征多出的有限 Euler 因子，在开临界带内处处非零。

{docstring zeroCountL_riemannVonMangoldt_uniform}

主特征的导子为一。由于这里上下两个半平面都计数，其结果正好等于{ref "zeta-zeros"}[黎曼 ζ 函数上半平面零点数]的两倍。

{docstring zeroCountL_principal}

# 周期系数的截断函数方程
%%%
tag := "sharp-periodic-equation"
file := "periodic-cutoffs"
%%%

令 $`\Phi` 是模 $`q\ge1` 的周期函数，满足 $`|\Phi|\le1`。将 $`L(s,\Phi)` 展开成各个剩余类的 Hurwitz ζ 函数，对每一类应用{ref "sharp-hurwitz-equation"}[截断公式]。合并后，直接和为 $`\sum_{n\le qx}\Phi(n)n^{-s}`，另一侧有频率 $`0<|n|\le y`，其中 $`2\pi xy=|\Im s|`。对偶系数是未归一化的有限 Fourier 变换

$$`\widehat{\Phi}(n)=\sum_{r=1}^q\Phi(r)\exp(-2\pi i nr/q).`

在对偶和的每一项中，$`\widehat{\Phi}(n)` 乘以 $`q^{-s}\Gamma(1-s)(-2\pi i n)^{s-1}`。逐类相加给出至多为 Hurwitz 误差界 $`q^{1-\sigma}` 倍的余项，其中 $`\sigma=\Re s`。一般周期函数与任意模 $`q` 的 Dirichlet 特征都可直接使用这个估计。

{docstring periodicLFunction_sharp_afe}

{docstring dirichletLFunction_sharp_afe}

当 $`\chi` 是原特征时，它的 Fourier 变换可写为 Gauss 和乘以共轭特征。由 $`\chi(-1)` 合并正、负频率，对偶侧只需计算一个多项式 $`\sum_{n\le y}\overline{\chi(n)}\,n^{s-1}`。与之相乘的因子包含 $`q^{-s}`、Gauss 和和两个频率的 Gamma 因子，适用于奇、偶两类原特征。

{docstring primitiveLFunction_sharp_afe}

在闭临界带 $`0\le\sigma\le1` 中，若 $`2\le x\le y`，{ref "log-free-hurwitz-approximation"}[无对数的 Hurwitz 估计]给出周期函数的统一余项 $`604q^{1-\sigma}x^{-\sigma}`。同一个误差界适用于原特征的单个共轭对偶多项式。

{docstring periodicLFunction_logFree_sharp_afe}

{docstring primitiveLFunction_logFree_sharp_afe}

# 临界线上的首修正项
%%%
tag := "dirichlet-first-correction"
file := "first-correction"
%%%

设周期为 $`q\ge1` 的系数满足 $`|\Phi(j)|\le1`。对 $`s=1/2+it`、$`t\ge8\pi`，令 $`x=\sqrt{t/(2\pi)}`。将各个位移的{ref "hurwitz-first-correction"}[Hurwitz 首修正项]按系数相加，在长度分别为 $`\lfloor qx\rfloor` 与 $`\lfloor x\rfloor` 的正向和与对偶和之外得到一个显式修正项。余量为 $`O(\sqrt q\,t^{-3/4})`，隐常数与周期和系数无关。对原特征，对偶和的系数化为共轭特征。

{docstring periodicLFunction_first_correction}

{docstring primitiveLFunction_first_correction}
