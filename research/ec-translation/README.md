# 平移和中互相补因子的限制

这里检验一种缩短椭圆曲线离散对数判别式的方案。它允许把本来需要除掉的因子放入第二条求和，让两条求和互相补偿。这样做确实能恢复平移相消，但在下述模型中，有一项仍需一个很大的整数步长。本页给出手写证明，不声称改进一般复杂度。

## 两条求和之间的相消

取奇数阶循环群 $H=\langle P\rangle$，记其阶为 $M$。以 $T$ 表示要测试是否为零的点。讨论平移时只用 $T\in H$，讨论一阶项时把 $T$ 当作原点附近的形式参数。按[周期标架](../../preprints/A-deterministic-subexponential-algorithm-for-elliptic-curve-discrete-logarithms-December-15-2026/supplement/research/theta-jets.md)
固定截面的局部坐标。对两个函数 $f,g$ 考虑

$$
N(T)=\sum_{R\in H}\left[
 g(R)\big(f(R)-f(R+T)\big)
 -f(R)\big(g(R)-g(R-T)\big)\right].
$$

在 $H$ 上重排 $R$ 得 $N(T)=0$。它在原点的一阶系数为
$-\sum_{R\in H}(fg)'(R)$，不必为零。例如令 $g=1$，可用[平方和投影](../../preprints/A-deterministic-subexponential-algorithm-for-elliptic-curve-discrete-logarithms-December-15-2026/supplement/research/theta-projection.md)选取 $f$。
若该系数非零，把 $N(T)$ 除以原点有简单零的截面，就得到只在 $O$ 非零的判别式。问题在于怎样计算带这个除法的加权和。

把第一条差分拆成若干比值的差分，清分母时会多出随 $R$ 变化的因子。比如有形式恒等式

$$
(A_0 B_m-B_0 A_m)\prod_{0<i<m} B_i
=\sum_{i=0}^{m-1}(A_i B_{i+1}-B_i A_{i+1})
                 \prod_{j\notin\{i,i+1\}}B_j .
$$

可以尝试用 $g(R)$ 提供中间的 $B_i$，然后用 $f(R)$ 给第二条差分提供相应因子。这解释了为何需要同时检查两条路径。每一条孤立地看，都允许暂时不移动的中心有很大的系数。

## 共同中心的引理

所有平移中心写成 $[r_i]R+U_i$，包括补偿因子。用整数向量 $r=(r_f,r_g)$ 合并两组。设两条路径的总斜率变化分别为 $b_1,b_2$，按同一方向取符号，使

$$
 b_1\equiv (r_f,0),\qquad b_2\equiv(0,-r_g)\pmod M .
$$

假定每一步为 $t_j u_j$，$t_j$ 是整数，$u_j$ 是整数列，且
$r^t u_j\equiv0\pmod M$。这里把第二条路径的各步取负，所以
$w=b_1-b_2=\sum_j t_j u_j$。同余条件来自把这一步单独看成 $[t_j]T$ 的函数并匹配两个截面的零次差类，见[原有的单路径条件](../../preprints/A-deterministic-subexponential-algorithm-for-elliptic-curve-discrete-logarithms-December-15-2026/supplement/research/theta-difference.md)。它是本模型的前提，任意计算方法未必都满足它。

若 $r\not\equiv0\pmod M$，则 $w\ne0$。对每个 $j$，$M\mid w^t u_j$，而
$0<\|w\|^2=\sum_j t_j w^t u_j$，故某个 $|w^t u_j|\ge M$。用 Cauchy 不等式和三角不等式得到

$$
\boxed{ M\le \max_j\|u_j\|\sum_j |t_j|\,\|u_j\|. }
$$

这允许 $r$ 的分量任意大，也无须选取最小剩余代表。

## 允许多个求和点和端点重排

把 $r$ 换成模 $M$ 的 $h\times k$ 矩阵 $V$。记 $L=\operatorname{im}V\subset (\mathbb Z/M)^h$。
可用 $k$ 个求和点。考虑形如

$$
\mathcal F_b(T)=\sum_{z\in(\mathbb Z/M)^k}
   F(P Vz + b T)
$$

的表达式。$F$ 可包含固定平移，记号 $P Vz$ 表示逐坐标乘点，$b$ 是整列。
只需给定 $F$ 在 $H^h$ 上的值和各点的一阶展开。设 $S$ 是带符号置换矩阵，满足 $SL=L$，且 $F(SX)=F(X)$ 在这些值和一阶展开上都成立。令

$$
 b-Sc\bmod M\in L,\qquad b-c=\sum_{j=1}^m t_j u_j,
 \qquad V^t u_j\equiv0\pmod M .
$$

第一条件使 $\mathcal F_b-\mathcal F_c$ 在 $H$ 上为零。因为 $Vz$ 等重遍历 $L$，这一步在 $V$ 不单射时也成立。设 $D$ 为 $S$ 的阶。在特征零或特征不整除 $D$ 时，若该差在原点的一阶系数非零，则

$$
\boxed{ M\le D\max_j\|u_j\|\sum_{j=1}^m |t_j|\,\|u_j\|. }
$$

**证明**　把所有 $F$ 的一阶线性型相加得 $\lambda$，因此 $\lambda S=\lambda$，目标系数为 $\lambda(b-c)$。置
$W=(I+S+\cdots+S^{D-1})(b-c)$。有 $\lambda W=D\lambda(b-c)\ne0$，所以 $W$ 是非零整列。把 $b-c$ 换成 $b-Sc$ 不改变 $W$，因而 $W\bmod M\in L$。于是 $M\mid W^t u_j$。又 $S W=W$，故
$\|W\|^2=D\sum_j t_j W^t u_j>0$。取一项非零内积，并用 $\|W\|\le D\sum_j |t_j|\|u_j\|$ 即得。$\square$

例如 $h=O(\sqrt n)$ 时 $D\le 2\prod_i l_i\le 2^{1+h}$，其中 $l_i$ 是底层置换的圈长。若 $m,\max_j\|u_j\|\le 2^{O(\sqrt n)}$，则
$\max_j|t_j|\ge M/2^{O(\sqrt n)}$。对 $\log_2 M=n-o(n)$，用通常的逐位倍乘链实现这样一个标量便仍有 $(1-o(1))n$ 位要处理。此结论只约束这些分解的参数，既不排除共同处理多步，也不对一般离散对数给出下界。

## 复核

`python3 -B research/ec-translation/check.py` 用整数和有限域运算检验两条求和、带符号重排和一阶系数的条件。脚本中的测试函数只指定群上局部数据，未假定随机局部数据来自某个特定次数的椭圆曲线截面。

[高阶版本](jets.md)允许同一组端点对使用不同的带符号置换。在通过公共二项式矩消去低阶项的模型下，步长限制与除法重数无关，也不依赖共同起点的大小。
