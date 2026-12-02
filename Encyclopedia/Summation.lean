import AnalyticNumberTheory.AnalyticTools.Summation.Abel
import AnalyticNumberTheory.AnalyticTools.Summation.ReciprocalMean
import VersoManual

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open AnalyticNumberTheory.AnalyticTools.Summation

#doc (Manual) "Abel 分部求和与调和数" =>
%%%
tag := "abel-summation"
file := "abel-summation"
%%%

{index}[Abel 分部求和]给定实数 $`x\ge 1`，记 $`H_{\lfloor x\rfloor}=\sum_{1\le n\le x}1/n`。把计数函数 $`\lfloor t\rfloor=t-\{t\}` 代入 Abel 分部求和公式，连续部分给出 $`\log x`，小数部分留下一个可积的余项。

{docstring sum_inv_abel_formula}

从 $`1` 积到无穷远，余项产生 Euler 常数 $`\gamma`。截断在 $`x` 处时，调和数与 $`\log x+\gamma` 的距离至多为 $`1/x`。这个误差界对非整数端点同样成立。

{docstring abs_sum_inv_sub_log_sub_gamma_le}

# 倒数权部分和的极限与余项
%%%
tag := "reciprocal-mean"
file := "reciprocal-mean"
%%%

设 $`A(x)=\sum_{1\le n\le x}c(n)`，$`S(x)=\sum_{1\le n\le x}c(n)/n`，其中 $`c(n)` 为实数。任取 $`0<a\le b`，Abel 分部求和给出

$$`S(b)-S(a)=\frac{A(b)}b-\frac{A(a)}a+\int_a^b\frac{A(t)}{t^2}\,dt.`

{docstring partialSum_div_sub_eq_integral}

若从 $`X>1` 起有 $`|A(t)|\le Kt/\log^2t`，则 $`A(t)/t^2` 在 $`(X,\infty)` 上绝对可积。取 $`M=S(X)-A(X)/X+\int_X^\infty A(t)t^{-2}\,dt`，对 $`x\ge X` 有

$$`|S(x)-M|\le\frac{K}{\log^2x}+\frac{K}{\log x}.`

第一项来自有限截点，第二项是对 $`K/(t\log^2t)` 从 $`x` 积分到无穷得到的。这一结论适用于带正负号的系数。

{docstring exists_partialSum_div_sub_le_of_log_sq}

{docstring exists_partialSum_div_sub_isBigO_inv_log}
