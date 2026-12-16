# 单带时间上界中的取整误差与扫描系数

这是一份对[第 10 节费用式](../../../preprints/Elliptic-Curve-Discrete-Logarithms-in-L-half-Time-December-16-2026/build/cost.tex)和 [RateSqrtTwelve.lean](../../../lean/ec-dlog-sqrt12/RateSqrtTwelve.lean) 的独立分析。所有结论都针对给定的费用不等式。这里没有构造新的求解器，也没有测量单带机的实际步数。

关于非均匀分块、随机提前停止和最坏输入期望费用，另见[随机分块能否改变 √12？](coverage.md)。该笔记给出抽象覆盖模型的匹配上下界和适用限制。

| 问题 | 结果 |
|---|---|
| 确定性或随机选维度能否降低原表达式的主常数？ | 保留覆盖条件时，表达式对每个维度都有逐点下界 $2^{\sqrt{12}X_n}$。 |
| `Schedule.total_le` 中的统一扫描因子能否缩小？ | 同一组假设下，可由 $H^5$ 降到 $H^4+H^3$。在抽象的实数扫描不等式中该系数最优。 |
| 固定论文的取整规则，余项能否统一写成 $o(\sqrt n)$？ | 对 `work` 的二进制对数，减去主项并除以 $\sqrt n$ 后的聚点集恰为 $[0,6]$。 |

## 1. 一个逐点恒等式

令 $n=3+\lceil\log_2 q\rceil$，$\ell=\log_2 n$，$X_n=\sqrt{n\ell}$。按 `work` 的定义记

$$
W=Y^{10}+Y^6n^{d/2},\qquad d_0=\sqrt{12n/\ell}.
$$

暂时只要求 $d>0$ 和 $Y^d\ge 2^n$，不要求 $d/d_0$ 收敛。取出第二项，配方得

$$
\log_2 W-\sqrt{12}X_n
=\frac{\ell}{2d}(d-d_0)^2
+6\left(\log_2Y-\frac nd\right)
+\log_2(1+Y^4 n^{-d/2}).
$$

三项逐一非负。因此即使 $d,Y$ 依赖输入，或者按某个联合分布抽取，只要覆盖条件每次成立，$W$ 的期望及任意正分位数也满足同一下界。这里没有交换期望和对数。如果一个随机算法只在部分事件上满足此前提，这条逐点推论只适用于这些事件。

因为 $(\ln 2)X_n\sim\sqrt{\ln q\,\ln\ln q}$，重选参数本身既不能把这个式子的主常数降到 $\sqrt{12}$ 以下，也不能把对数增长阶改成 $o(\sqrt{\ln q\,\ln\ln q})$。实际耗时有可能远小于一个宽松的上界。下文给出对费用假设本身的更强检验。

## 2. 收紧扫描不等式

沿用 `scan_algebra` 的变量。取 $H\ge16$，$u\ge v\ge1$，$w\ge1$。非负计数 $G,S,N,L,A$ 依次不超过 $Hu,Hv,Hv,Hw,H$。扫描费用为

$$
F=H\big[(G+N+1)(1+S+A)+N(L+1)(1+A)\big].
$$

这里 $A$ 表示局部空间。按单调性，代入各项上限，再用 $1\le v\le u$，得到

$$
\begin{aligned}
F&\le H\big[(H(u+v)+1)(1+H(v+1))+Hv(Hw+1)(1+H)\big]\\
 &\le H(2H+1)^2uv+H^2(1+H)v+H^3(1+H)vw\\
 &\le (5H^3+5H^2+H)uv+(H^4+H^3)vw.
\end{aligned}
$$

由于 $5+5/H+1/H^2< H$，有

$$
\boxed{F\le(H^4+H^3)(uv+vw).}
$$

在抽象实数条件下固定 $H$，令 $u=v=1$，各计数取上限。此时 $F=5H^3+5H^2+H+(H^4+H^3)w$，所以 $F/(uv+vw)$ 随 $w\to\infty$ 趋于 $H^4+H^3$。这证明了实数条件下统一乘数的最优性。实际参数之间存在更多关系，不能从此例推出具体机器也能取到这个值。

### 整数假设能推出多强的结论？

代回 `Schedule` 的

$$
H=2^{C\sqrt n},\quad C\ge4,\qquad
u=Y^8,\quad v=Y^2,\quad w=Y^4 n^{d/2}.
$$

于是 $uv+vw=W$。对固定参数，令 $M_n$ 为仅受 `Schedule` 约束的最大整数时间。因所有计数非负且扫描式单调，把五个实数上限分别向下取整，代入 $F$ 后再向下取整，恰给出 $M_n$。这只构造了一组数值，未构造实现这些计数的机器。

对任意满足第 1 节条件的参数，甚至可以取
$G=S=A=0$，$N=v$，$L=\lfloor w\rfloor$，$t=NL$
（此处 $Y$ 取正整数）。这组数满足全部不等式，且

$$
M_n\ge t\ge vw/2\ge 2^{\sqrt{12}X_n-1}.
$$

最后一步只用到了第 1 节前两个非负项。因此原有假设本身容许如此大的计数。任何仅由这些假设推出的统一上界都必须覆盖它们。

对于论文指定的 $d,Y$，还有更精确的结论。由第 3 节中 $uv/(vw)\to0$ 和 $H\to\infty$，取上限的整数计数给出

$$
M_n\ge H\lfloor Hv\rfloor(\lfloor Hw\rfloor+1)(1+\lfloor H\rfloor)-1
\ge (1-1/(Hv))H^4vw-1 .
$$

再结合扫描上界，得到 $M_n/(H^4W)\to1$。故

$$
\log_2 M_n=\log_2 W+4C\sqrt n+o(1).
$$

这把原来的 $5C\sqrt n$ 收紧到 $4C\sqrt n+o(1)$。这里的 $C$ 仍是费用前提中的未知常数，不能将其下限 4 当作实测值。`Charges` 是另一组假设，这个结论只针对 `Schedule`。

## 3. 取整余项的全部聚点

现在固定[论文的整数规则](../../../preprints/Elliptic-Curve-Discrete-Logarithms-in-L-half-Time-December-16-2026/build/search.tex)，与 `RateSqrtTwelve.lean` 开头的定义一致。

$$
a=\lceil\sqrt n\rceil,\quad
d=\left\lceil\sqrt{12n/\lceil\ell\rceil}\right\rceil,\quad
g=\lceil a/d\rceil,\quad
k=\lceil n/(2a)\rceil,\quad B=2^{2k}+1,\quad Y=B^g.
$$

令 $\eta=g-a/d\in[0,1)$，$\delta=\log_2 B-n/a\in(0,3)$。则有精确分解

$$
\log_2Y-\frac nd=\eta\frac na+g\delta .
$$

这里 $g=O(\sqrt\ell)$，$n/a=\sqrt n+O(1)$。又因 $d/d_0=1+O(1/\ell)$，
第 1 节的配方项为 $O(X_n/\ell^2)=o(\sqrt n)$。最后，

$$
\frac{\log_2(Y^4 n^{-d/2})}{X_n}
\longrightarrow \frac{4}{\sqrt{12}}-\frac{\sqrt{12}}2
=-\frac{2}{\sqrt{12}}<0.
$$

所以 $uv/(vw)=Y^4n^{-d/2}\to0$，第 1 节最后的对数项趋于零。合并得到

$$
R(n):=\frac{\log_2 W-\sqrt{12}X_n}{\sqrt n}
=6\eta+o(1).
$$

为验证两个端点及中间值，取 $n=2^m$，其中 $m$ 为正整数。此时 $d=\lceil d_0\rceil$ 且

$$
a/d=\sqrt{m/12}+O(m\,2^{-m/2}).
$$

这个误差由 $a-\sqrt n$ 和 $d-d_0$ 都在 $[0,1)$ 直接得到。令正整数 $j$ 趋于无穷。

- $m=12j^2$ 时 $\sqrt n$ 为整数，$a/d\le j$ 且 $a/d=j+o(1)$，故 $g=j$ 最终成立，$R(n)\to0$。
- $m=12j^2+1$ 时 $\sqrt{m/12}-j\sim 1/(24j)$，远大于上述误差。于是 $g=j+1$ 最终成立，$R(n)\to6$。
- 对任意固定 $0<s<1$，令 $m=\lceil 12(j+s)^2\rceil$。则 $a/d=j+s+o(1)$，$R(n)\to6(1-s)$。

每个这样的 $n$ 都可由素数幂 $q=2^{n-3}$ 实现。因此 $R(n)$ 的聚点集恰为 $[0,6]$。同理，固定 $C$ 时，将 $W$ 换成上节的 $M_n$，所得聚点集恰为 $[4C,4C+6]$。这解释了为什么统一减去一个固定的二阶系数不能消除取整波动。

## 4. 复核范围和命令

[ScanBound.lean](ScanBound.lean) 使用 Lean 4.30.0-rc2，只导入 `Init`。在本目录用该版本的 `lean` 和 `leanchecker` 执行：

```sh
out=$(mktemp -d)
lean -DwarningAsError=true -o "$out/ScanBound.olean" ScanBound.lean
LEAN_PATH="$out" leanchecker --verbose --fresh ScanBound
```

| 定理 | Lean 验证范围 |
|---|---|
| `profile_floor` | 令 $y=\log_2 Y$。从 $n\le dy$ 和 $\ell\ge0$ 推出 $48n\ell\le(12y+d\ell)^2$。在本题中两边的平方根取非负值即可。 |
| `scan_split` | 验证第 2 节中分别乘在 $uv$ 和 $vw$ 上的两个系数。 |
| `scan_uniform` | 验证统一上界 $(H^4+H^3)(uv+vw)$。 |
| `scan_sharp` | 在线性有序域上，任何覆盖 $u=v=1$ 且取满上限这一族的统一系数都至少为 $H^4+H^3$。 |

这些是一般的代数命题。它们没有直接导入原稿的 `Schedule`，没有验证具体机器满足费用假设，也没有改动原稿的 Lean 证明。

[check_bounds.py](check_bounds.py) 使用 Python 3.10 或以上版本和 SymPy 1.14.0。

```sh
python3 -IB check_bounds.py
```

脚本分两部分。第一部分将 $H=16+h,v=1+y,u=v+x,w=1+z$ 代入不等式，用整数多项式逐项检查系数非负，并检查 $u=v=1$ 的等式。第二部分只用整数运算为 18 个样例包住 $R(2^m)$，其中 $m$ 最大为 49923。依据是 $2k<\log_2B<2k+1$，以及两个正数之和的二进制对数与两者对数最大值之差在 $[0,1]$ 内。样例不需要生成 $B$ 或 $Y$ 本身。

这是对有限代数和数值样例的检查。聚点集结论由上面的极限论证给出，未做 Lean 形式化。仓库中的[特殊输入情形](../../../preprints/A-deterministic-subexponential-algorithm-for-elliptic-curve-discrete-logarithms-December-15-2026/results.md)有不同的条件，不应混入这里的一般费用式。
