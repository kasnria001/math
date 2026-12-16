# 椭圆曲线离散对数的短壳层判据

**更新**　[多个尖点的下界](many-cusps.md)给出了与假设 S 冲突的手写证明。
在这里的增长维度下，所有候选基数的有理公共表都需要 $\Theta(hB^2)$ 阶。
因此下文的 $\sqrt{11}$ 只记录成本换算，不能作为一般曲线的新上界。
单带预印本的 $\sqrt{12}$ 基准在这一方案中仍然保留。

以下记录原来的条件方案及有限实验。沿用[单带预印本](../../preprints/Elliptic-Curve-Discrete-Logarithms-in-L-half-Time-December-16-2026/proof-guide.md)
的输入约定和数学论证，包括其尚未完全形式化的部分。目标是改善该文定理 1.2 的时间上界。

## 将问题化为有理线性代数

取偶数 A，B=A²+1。对每个模 B 的标签 z 定义

$$
V_z(X)=\sum_{v+Aw\equiv z\pmod B} X^{v^2+w^2},\qquad v,w\in\mathbb Z.
$$

令 H(B,h) 为以下方程有有理解的最小非负整数 H。未知量是公共权重 c，不依赖标签向量。

$$
\sum_{j=0}^H c_j[X^j]\prod_{i=1}^h V_{z_i}(X)=1
\quad(\mathbf z\in(\mathbb Z/B)^h).
$$

原文第 6 节给出上界 $\lfloor4hB^2/3\rfloor$。若某一维度 h 有解，所有较小维度也有解。
具体地，将最后一个标签固定为 0，令 $c'_i=\sum_{j=i}^H c_j[X^{j-i}]V_0$ 即可。
故一个基数只需检查最大维度。另有下界 $H\ge h A^2/4$。取所有标签为 A/2，
对每对整数，若
$|w|<A/2$，则 $A/2-Aw$ 到最近的 B 的倍数至少为 A/2。
若 $|w|\ge A/2$ 则直接得到所需下界。

## 选择基数与验证

设 $n=3+\lceil\log_2 q\rceil$，$a=\lceil\sqrt n\rceil$，
$d=\lceil\sqrt{11n/\lceil\log_2 n\rceil}\rceil$，$g=\lceil a/d\rceil$。
令 $A_0=2^{\lceil n/(2a)\rceil}$。链中至多 4d 个普通因子和 d 个商因子，
每个因子分别至多使用 1 和 3 个角坐标。故取 $h_*=7d$ 即可。

**原假设 S**　对每个充分大的 n，在 $[A_0,2A_0]$ 内至少存在一个偶数 A 使

$$H(A^2+1,h_*)\le \lfloor h_* B^{7/4}\rfloor.$$

这仅涉及整数格点计数，与具体曲线无关。允许选择 A 是为了避开个别不利的模数。
按新的下界，对所有充分大的 n，没有候选 A 通过这项测试。

1. 按升序枚举候选 A。用整数四次方比较确定截断。模 $X^{H+1}$，
   从 $(1,1)$ 出发，做 h* 轮 $(P,t)\mapsto(PV_z,t)$，每轮对所有 z
   的像取线性无关的极大子列。变换线性，因此保留全部必要条件。
   末轮求解 $c\cdot P=t$。最多保存 H+2 个原始乘积，系数位数为
   $O(h_*\log(H+2))$，子式界保证精确消元只需关于 B 和 h* 的多项式时间。
2. 取第一个成功的 A，用固定零标签的方法生成各维权重。直接沿用第 6 节的逐层恒等式，
   在第 7 节清分母并插值后再除。第 9 节内部的短盒子仍用原权重。
   若全部失败，恢复原文的 A、d 和所有表，再执行原算法。失败只影响时间。
3. 其余搜索、子群成员判定、阶的恢复和输出核验均沿用原文。权重检查在搜索前完成，
   无需猜测哪些标签会实际出现。

## 时间分析

写 $D=2^{O(\sqrt n)}$，$X_n=\sqrt{n\log_2 n}$。枚举、消元、清分母均耗时 D。
整个候选区间满足 $\log_2 B=n/a+O(1)$。因此 $Y=B^g$ 仍满足
$\log_2 Y/X_n\to1/\sqrt{11}$，且 $B^a>2^n$。不同 A 不改变列数的渐近界。

原文第 8 节每个低层滤波周期至多为 $B^{7/4}n^{O(1)}$，因为其长度正比于表长乘以
关于 n 的多项式。至多 2g 层，故联合频率数至多 $D Y^{7/2}$。
缩短表只会缩小允许的数字范围。节点数仍至多 $D Y^2$，区间成本仍至多
$D n^{d/2}$，单带远程访问项仍至多 $D Y^{10}$。在 S 下

$$
T\le D(Y^{10}+Y^{11/2}n^{d/2}),\qquad
\limsup\frac{\log_2 T}{X_n}\le
\max\{10/\sqrt{11},(11/2)/\sqrt{11}+\sqrt{11}/2\}=\sqrt{11}.
$$

因 $(\ln 2)X_n\sim\sqrt{\ln q\ln\ln q}$，自然对数下主常数相同。
更一般地，若将 7/4 换为固定的 $\beta\in[3/2,2)$，同步把 d 中的 11 换为
$4+4\beta$，则主常数为 $\sqrt{4+4\beta}$。在这个范围内远程项不超过局部项。
没有假设 S 时，回退给出的最坏上界仍是原文的 $\sqrt{12}$。

## 有限实验与局限

在仓库根目录使用 Python 3.12 和 experiments/dlog/requirements.txt 中的 python-flint 0.9.0 运行

~~~sh
python research/ec-shells/check.py > /tmp/ec-shells.csv
diff -u research/ec-shells/results.csv /tmp/ec-shells.csv
~~~

脚本针对小样本直接枚举不同单坐标多项式的无序乘积，用整数矩阵在有理数域的秩检查
可解性，并验证前一截断不可解。生产算法使用上面的逐层消元，避免枚举全部乘积。
25 组均满足实验阈值。固定 h=3 时，B 为 17、37、65 的最小截断为 31、163、477，
除以 B² 约为 0.107、0.119、0.113。这也与二次增长相容。
有限实验没有覆盖 $h=7d$ 的渐近区间。增长维度下的论证和局限见[新笔记](many-cusps.md)。
在相同环境中可以复核新笔记的局部等式和多点秩估计。

~~~sh
python research/ec-shells/check_cusps.py > /tmp/ec-cusps.txt
diff -u research/ec-shells/cusps.txt /tmp/ec-cusps.txt
~~~

### 与更早的工作对照

仓库中[公共壳权的精确最短前缀][prefix]已在有限特征下给出部分相同参数的对偶证据，
并说明最短截断关于维度的超可加性。这里的 `check.py` 在有理数上验证截断。
在一般奇模数 $B$、$A^2\equiv-1\pmod B$ 的推广中，
[嵌套模数的估计][nested]给出固定素数 $l\equiv1\pmod 4$、
$B=l^v$、$h\gg \log B/\sqrt{\log\log B}$ 时
$H(B,h)\sim (1-l^{-2})hB^2/16$ 的结果。这个模数族与上文要求
$B=A^2+1$ 的候选区间不同，不能直接否定 S，但说明小模数试验尤其容易误导。
[两段进位的反例][carry]也排除了把同一张表直接用于两段相邻数位的简化。

[prefix]: ../../preprints/A-deterministic-subexponential-algorithm-for-elliptic-curve-discrete-logarithms-December-15-2026/supplement/research/shell-cutoff.md
[nested]: ../../preprints/A-deterministic-subexponential-algorithm-for-elliptic-curve-discrete-logarithms-December-15-2026/supplement/research/shell-divisors.md
[carry]: ../../preprints/A-deterministic-subexponential-algorithm-for-elliptic-curve-discrete-logarithms-December-15-2026/supplement/research/carried-shells.md
