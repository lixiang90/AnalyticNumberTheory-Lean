import VersoManual

open Verso.Genre Manual

#doc (Manual) "专题阅读指南" =>
%%%
tag := "study-guide"
file := "study-guide"
%%%

若想了解素数定理，先看 Dirichlet 级数如何编码素数幂，再看怎样把 ζ 的零点变成计数误差。若关心一个整数有多少种加法表示，可以直接从指数和与圆法读起。以下十条路线按要解决的问题编排。

* *变换与求和。* 从{ref "abel-summation"}[Abel 与 Euler–Maclaurin 求和]学习如何处理离散截点。掌握{ref "fourier-mellin"}[Fourier、Mellin 与 Laplace 反演]后，可以比较 Poisson 求和的三种情形，分别是{ref "finite-poisson-for-bounded-variation"}[有限区间的跳点与端点]、{ref "poisson-summation-for-integrable-bv-functions"}[整轴上的有界变差函数]和{ref "poisson-summation-with-integrable-second-derivative"}[二阶导数绝对可积的函数]。后一种情形还能对{ref "differentiating-ordered-periodization"}[周期化级数逐项求导]，由{ref "poisson-summation-on-shifted-lattices"}[平移格点公式]读出 Fourier 系数。由{ref "infinite-products"}[无穷乘积的收敛判别]可以过渡到 Gamma 函数的乘积表示。移线时会遇到{ref "gamma-stirling"}[Gamma 函数的 Stirling 估计]和{ref "exponential-integrals"}[指数积分的边界值]。控制复平面上的增长可从{ref "complex-bounds"}[最大模与凸性原理]进入{ref "entire-functions"}[整函数的典型乘积]。先读{ref "weierstrass-factorization-theorem"}[Weierstrass 分解]，再看{ref "hadamard-factorization-for-finite-order"}[有限阶假设怎样限制指数因子]。

* *Dirichlet 级数。* 从{ref "euler-products"}[收敛半平面、系数与 Euler 乘积]进入{ref "perron-inversion"}[Perron 反演]，可以看到为什么整数截点需要单独处理，也可以用平滑核提取加权部分和。

* *黎曼 ζ 函数。* 从{ref "riemann-xi"}[函数方程]得到对称性，从{ref "zeta-zeros"}[对数导数的零点展开]读出重数。沿着实部为一的边界向左，{ref "littlewood-zero-free"}[Littlewood 与 Vinogradov–Korobov 无零区域]给出可排除零点的宽度。要研究临界带内的大小，可接着看{ref "weyl-subconvexity"}[逐点高度界]和{ref "critical-second-moment"}[临界线上的积分均值]。{ref "hardy-critical-zeros"}[Hardy 定理]给出临界线上的无穷多个零点，{ref "riemann-hypothesis"}[黎曼猜想的等价命题]说明更强的零点位置结论将推出哪些算术估计。

* *特征与 L 函数。* 用{ref "character-sums"}[特征正交性、原特征和 Gauss 和]分离剩余类，再从{ref "dirichlet-functional-equation"}[Dirichlet L 函数的函数方程]走向零点计数。当特征与模数一起变化时，{ref "real-zero-repulsion"}[例外实零点与排斥现象]解释实特征为何需要另作处理。

* *素数分布。* {ref "prime-counting"}[素数定理与显式公式]把 ζ 的零点同计数误差联系起来，{ref "prime-oscillation"}[误差的振荡]研究它能有多大。将问题限制在{ref "primes-in-progressions"}[等差数列]后，{ref "zero-density"}[零点密度]和{ref "turan-power-sums"}[Turán 幂和]可用于估计{ref "least-prime-linnik"}[最小素数]。对模数取平均则得到{ref "bombieri-vinogradov"}[Bombieri–Vinogradov 定理]。

* *指数和。* {ref "exponential-sums"}[van der Corput 差分、求和变换与指数对]利用相位导数估计单个和。{ref "vinogradov-mean-values"}[Vinogradov 均值]则把平均后的振荡转化为整系数方程组的解数。

* *加性表示。* {ref "farey-dissection"}[Farey 分割]把一个周期分成有理点附近的弧。对{ref "waring"}[Waring 问题]，主项同时含有{ref "waring-real-density"}[实密度]与{ref "waring-local-densities"}[素数幂模下的局部密度]。换成素数变量可研究{ref "goldbach"}[三素数表示]及{ref "goldbach-exceptional-set"}[二素数表示的例外集]，换成平方自由变量则得到{ref "prime-plus-squarefree"}[一个素数与一个平方自由数的表示]。

* *除数与格点。* {ref "divisor-sums"}[双曲线法与除数问题]把因子分解转化成区域内的格点计数。{ref "circle-lattice-points"}[Gauss 圆问题]把相同的计数思想用于平方和，误差估计需要控制边界附近的振荡。

* *筛法与稀疏取样。* {ref "sieve-methods"}[Brun、Rosser 与 Selberg 筛]比较筛余集合、局部乘积和除数误差。{ref "dirichlet-polynomials"}[Dirichlet 多项式的混合均值]说明大筛如何同时控制许多特征与高度上的取值。

* *模变换与整数分拆。* 从{ref "integer-partitions"}[分拆母函数]进入{ref "dedekind-eta"}[Dedekind η 函数]。{ref "eisenstein-series"}[Eisenstein 格点和]给出另一条通往模变换的路线。母函数在有理尖点附近的行为既能给出{ref "partition-asymptotic"}[Hardy–Ramanujan 渐近式]，也能给出{ref "rademacher-series"}[Rademacher 收敛级数]。
