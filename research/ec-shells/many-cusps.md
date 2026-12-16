# 公共壳权在增长维度下的最短连续前缀

这里给出一个排除短前缀的论证。它针对[条件方案](README.md)中的有理线性方程。它借用仓库已有的[射影次数计算][geom]，在[短乘积秩估计][rank]上做了两处改动。第一处同时利用非单位标号的尖点，第二处把同一张表放在正规化曲线的多个分支上检验。

## 结论

令 $B>1$ 是奇数，$A^2\equiv-1\pmod B$。写

$$
 V_z(T)=\sum_{v+Aw\equiv z\bmod B}T^{v^2+w^2},\qquad
 D=\frac{J_2(B)-(\varphi*\varphi)(B)}{16},\qquad
 J_2(B)=B^2\prod_{p\mid B}(1-p^{-2}).
$$

乘积中的 $p$ 只取素数，星号表示 Dirichlet 卷积。令 $m_h$ 是最小的 $M$，使得同一个有理线性泛函只读取 $T^0,\ldots,T^M$ 的系数，就能把所有 $h$ 个 $V_z$ 的乘积送到一。以下的 $\log$ 是自然对数。置 $L_B=\log(3B)/\log\log(3B)$。

**命题。** 在特征零，沿任何 $B\to\infty$ 且 $h/L_B\to\infty$ 的序列，一致地有

$$
                  hD-O(DL_B)\le m_h\le hD .                 \tag{1}
$$

因此 $m_h=\Theta(hB^2)$，包括 $B=A^2+1$ 的全部偶数 $A$。原[嵌套模数证明][nested]使用一条相邻比受控的约数链，这里的命题也覆盖素数。证明仅讨论特征零，因有理矩阵的秩扩张到复数后不变，可以全程在复数上工作。

## 1. 已有的曲线与新问题

将 $h$ 个因子的乘积的线性包记为 $U_h$。以 $V_0^h$ 除后，得到 $W_h$，即各 $f_z=V_z/V_0$ 的总次数至多 $h$ 的多项式空间。根据[射影曲线第 1 至 3、5 节][geom]及[一般模数的坐标变换][rank]，有以下事实。

* 取 $T=\exp(2\pi\mathrm i\sigma/(2B))$，齐次坐标 $[V_z]_z$ 定义从 $X(2B)$ 到射影曲线的映射。像的正规化记为 $Y$，坐标零超平面 $X_0=0$ 在 $Y$ 上的拉回是次数 $D$ 的有效除子 $E$。有 $W_h\subset H^0(Y,\mathcal O(hE))$，故 $\dim W_h\le hD+1$。
* 无穷尖点上有一阶的 $f_z$，到 $Y$ 不分歧。另一尖点给出 $f_z=1$，这里取值就是所求的乘法泛函。因此 $m_h\le hD$。有 $D\asymp B^2$，因为 $(\varphi*\varphi)(B)\le B\tau(B)=B^{1+o(1)}$。
* 取 $a\in(\mathbb Z/B)^\times$，模二选单位阵，模 $B$ 选 $\operatorname{diag}(a,a^{-1})$，再提升到 $\mathrm{SL}_2(\mathbb Z)$。在它把无穷送到的尖点上，$f_z$ 展开成 $f_{az}$，至多共同换一个局部参数。该处也不分歧。以 $\{1,-1,A,-A\}$ 为单位子群取商，这些位置在 $Y$ 上给出 $N=\varphi(B)/4$ 个**不同点**。理由是各一阶标签恰为 $a^{-1}\{1,-1,A,-A\}$。尽管它们的射影坐标都是 $[1,0,\ldots,0]$，仍可分别计入零除子。这些点都不在 $E$ 内。

下面先在 $\varphi(B)\ge\eta B$ 时只使用[已有秩结论][rank]，此时可直接阅读第 2 节。第 3 至 5 节将其推广到任意允许的 $B$，把 $\eta$ 从常数中去掉。所需的结论是有绝对常数 $C$ 使

$$
        C_j:=jD+1-\dim W_j\le C D L_B\quad(j\ge1).          \tag{2}
$$

## 2. 同一张表在多个分支上的限制

令 $M=m_h$、$j=\lfloor h/2\rfloor$。把最短表改写到 $W_h$ 上，即先乘 $V_0^h$ 再应用原表。由于 $V_0(0)=1$，最高位置 $M$ 的系数 $c_M$ 保持非零。于是

$$
 (u,v)\longmapsto \sum_{k=0}^M c_k[T^k](uv)
$$

是 $\mathbb C[T]/(T^{M+1})$ 上的非退化配对，幂基矩阵的反对角线全为 $c_M$，其一侧全为零。限制到 $W_j$ 的截断像时，配对是两个取值之积，秩为一。设该像维数为 $r$。配对在该子空间上的核维数 $r-1$ 至多为正交补维数 $M+1-r$，所以 $r\le(M+2)/2$。这也是[消失阶笔记第 2 节][orders]的秩判据。第 1 节的每个分支都只是重排坐标，故各自的截断像维数都是 $r$。

对任意 $1\le t\le N$，在 $t$ 个不同分支同时取前 $M+1$ 项。核中的非零函数在这 $t$ 点各有至少 $M+1$ 阶的零，极点除子至多为 $jE$。核的维数至多为 $\max(0,jD-t(M+1)+1)$。这只是曲线上次数 $d\ge0$ 的除子空间维数至多 $d+1$。所以

$$
      \boxed{\min\{jD+1,t(M+1)\}-C_j\le tr\le t(M+2)/2.}    \tag{3}
$$

取 $t=1$。若 $M\ge jD$，则 $M\ge 2jD-2C_j$，已达 (1)。否则 $M\le2C_j=o(jD)$。对后一情形取

$$
 t=\min\{N,\lfloor(jD+1)/(M+1)\rfloor\}.
$$

由 (3) 得 $tM\le 2C_j$。另一方面，只数首项就有 $M\gg hB$。确实，范数小于 $B/100$ 的高斯整数的数目小于 $B$，故有一个标签的首阶至少是 $B/100$，把它重复 $h$ 次。若取整项达到最小，则 $tM\sim jD$，矛盾。因此小 $M$ 分支必须满足

$$
                        N M\le 2C_j .                          \tag{4}
$$

在 $\varphi(B)\ge\eta B$ 时，左边已是 $\gg_\eta hB^2$，与 (2) 矛盾，故此时证明完成。

**用大素数幂约数去掉最后的比例条件。** 设 $b$ 是 $B$ 的最大素数幂约数，沿 $B\to\infty$ 有 $b\to\infty$。在高斯整数环 $\mathcal O=\mathbb Z[\mathrm i]$ 中，$v+w\mathrm i\mapsto v+Aw\bmod B$ 的核由一个范数为 $B$ 的本原高斯整数 $\varpi$ 生成。对每个 $g\mid B$ 取其范数为 $g$ 的因子 $\varpi_g$，生成模 $g$ 的核，取 $\varpi_1=1$。这些事实由高斯整数的欧几里得算法或核的指数得到。令 $\beta=\varpi/\varpi_b$。将模 $b$ 的每一类乘 $\beta$，就得到模 $\varpi$ 的一个完整陪集，平方范数放大 $B/b$ 倍。因而

$$
                         m_h(B)\ge (B/b)m_h(b).                \tag{5}
$$

具体地，在模 $B$ 的表上只给这些陪集代入，只有次数为 $B/b$ 的倍数的项有用。取出这部分表就是模 $b$ 的表。因 $\varphi(b)/b\ge 1/2$ 且 $L_b=O(L_B)$，上段已证明 $m_h(b)\gg hb^2$。于是 $M\gg hBb$。又因 $B$ 为奇数，

$$
 \varphi(B)/B\ge\prod_{3\le k\le b,\ k\text{ 奇}}(1-1/k)\gg b^{-1/2},
$$

最后一步可对乘积取对数。代回 (4)，左边 $\gg hB^2\sqrt b$。只要 (2) 有绝对常数，必然矛盾。余下工作是证明 (2) 的一致版本。

## 3. 非单位尖点和同一阶的相位

使用 $\varpi$ 的坐标，可以直接写

$$
 V_z=\sum_{x\in\mathcal O+z/\varpi}\exp(\pi\mathrm i\sigma |x|^2).
$$

实内积取 $\langle x,y\rangle=\operatorname{Re}(x\bar y)$，平方范数记作 $\mathrm N(x)$，$\mathrm e(t)=\exp(2\pi\mathrm i t)$。取 $\gamma=\left(\begin{smallmatrix}a&b'\\c&d\end{smallmatrix}\right)$，其中 $a,c,d$ 奇，$b'$ 偶。除去与标签无关的公因子，$V_z(\gamma\sigma)$ 是

$$
 \mathrm e(-ab'z^2/(2B))
 \sum_{r\in\mathcal O+az/\varpi-(1+\mathrm i)/2}
       T^{B\mathrm N(r)}\mathrm e(\langle r,b'z/\varpi\rangle).    \tag{6}
$$

为核对相位，令 $\gamma_1=\left(\begin{smallmatrix}1&0\\1&1\end{smallmatrix}\right)=S T_{\rm tr}^{-1}S^{-1}$，$T_{\rm tr}$ 表示平移一。对一元特征 $[u,v]$，$\gamma_1$ 给出 $[u+v-1/2,v]$ 和相位 $\mathrm e(-v^2/2)$，这是两次 Poisson 反演和一次负平移的直接结果。先对 $\gamma\gamma_1^{-1}\equiv I\bmod2$ 用[射影曲线公式 (4)][geom]，再对 $\gamma_1$ 用此式，两个实分量相乘便是 (6)。

固定 $a\bmod B$，写 $g=(a,B)\le B^{1/3}$、$m=B/g$。下文 $m$ 只表示此商。令 $U=2\varpi r/(1+\mathrm i)$，这里分子中的 $\varpi$ 是高斯整数。则

$$
 \mathrm N(U)\text{ 奇},\quad U\equiv(1-\mathrm i)az\pmod\varpi,
                  \qquad B\mathrm N(r)=\mathrm N(U)/2 .       \tag{7}
$$

反过来这两条同余也确定了 (6) 中允许的格点，因为 $\varpi$ 与 $1-\mathrm i$ 互素。$U=\varpi_g X$，标签 $z\bmod m$ 与 $X\bmod(\varpi/\varpi_g)$ 一一对应。所有标签的最小阶为 $g/2$，取 $X=1$ 即可。零标签的阶为 $B/2$，其首项不相消，例如在 (6) 中 $z=0$ 的相位全为一。故把共同阶减去以后，$X_0=0$ 的拉回阶是 $(B-g)/2$。对任意标签，令 $n_a(z)$ 为 (7) 中的最小范数，则相对阶至少是 $(n_a(z)-g)/2$。若 $n_a(z)<B/4$，最短代表唯一，因为同一陪集两个不同元素的距离至少是 $\sqrt B$，此时相对阶取等号。

选一个对应 $X=1$ 的标签 $z_*$。它的 $g$ 个提升 $z_*+mv$，$0\le v<g$，都有同一最短向量 $U=\varpi_g$。相对于 $v=0$，首项的比为

$$
          \mathrm e\left(\frac{(b'/2)\operatorname{Re}((1+\mathrm i)\varpi_g)v}{g}\right).  \tag{8}
$$

确实 (6) 前面的相位在此变化下不变，余下内积给出 (8)。$\operatorname{Re}((1+\mathrm i)\varpi_g)$ 和 $g$ 互素，否则某个奇素数同时整除 $\varpi_g$ 的两个整坐标，与本原性矛盾。令 $b'/2$ 跑遍模 $g$ 的单位类，每个都能选到这样的 $\gamma$。先取奇数 $a$，用中国剩余定理令 $b'/2$ 还避开 $a$ 其余的素因子，再解 $ad-b'c=1$ 并调整 $c$ 的奇偶。对于 $g=1$ 只取一个矩阵。于是 (8) 是有限 Fourier 矩阵的 $\varphi(g)$ 行，行秩是 $\varphi(g)$。后面只用源曲线上这些局部展开来检验限制的独立性，无需预先断言它们在像上互异。

## 4. 同时分开不同的首列

下面推广[原秩证明第 3 至 4 节][rank]的格点计数。顶点是所有 $g=(a,B)\le B^{1/3}$ 的 $a\bmod B$，先不取单位群的商。对另一顶点 $a'$ 写 $g'=(a',B)$、$\delta=(g,g')$。考虑 $\mathcal O^2$ 中的格

$$
 \mathcal L_{a,a'}=\{(U,V)\equiv(1-\mathrm i)z(a,a')\pmod\varpi
                                      \text{ 对某个 }z\bmod B\}.
$$

这是高斯整数模，因为 $\mathcal O/(\varpi)\simeq\mathbb Z/B$。每个格点有 $\delta$ 个可能的 $z$，格的整数指标是 $B\delta$。设 $\kappa$ 为非零向量 $\mathrm N(U)+\mathrm N(V)$ 的最小值。对 $R\ge1$，范数不超过 $R$ 的非零向量数是

$$
                   O(R/\kappa+R^2/(B\delta)).                 \tag{9}
$$

若 $R<\kappa$，直接为空。否则取最短向量，补成高斯整数基。沿第一条复直线的平方间距为 $\kappa$，另一基向量的正交投影平方长度为 $B\delta/\kappa$，因为复行列式的范数就是整数指标。依次在两个平面圆盘计数即得 (9)。

**近邻数。** 固定 $a$，对 $1\le Z\le 10\log B$，满足 $\kappa\le Z\delta$ 的 $a'$ 至多 $O(Z^4)$ 个。取一个最短向量。若 $U=0$，则 $B/g\mid z$，故 $V$ 被 $\varpi_{B/g}$ 整除，非零时范数至少 $B^{2/3}$，大于 $Z\delta$。对 $V=0$ 同理。因此两者非零。又 $\varpi_g\mid U,\ \varpi_{g'}\mid V$，故 $g/\delta,g'/\delta\le Z$。有至多 $Z$ 种 $\delta$。写 $U=\varpi_\delta U_1,V=\varpi_\delta V_1$，两小坐标有 $O(Z^2)$ 种选择。由定义中共同的 $z$，先将每条同余各自除以 $\varpi_\delta$，再消去公共项，得到

$$
           (a/\delta)V_1\equiv(a'/\delta)U_1
                                     \pmod{\varpi/\varpi_\delta}.
$$

模环同构于 $\mathbb Z/(B/\delta)$，故 $a'/\delta$ 至多有 $\mathrm N(U_1)\le Z$ 个可能。这个除法没有消去剩余模环中的非单位。合并各数即得所称界。

取 $l=\lceil8\log B/\log\log B\rceil$，$R=B/(1000l)$。在满足 $n_a(z)\le R$ 的标签中均匀抽取一个。可选标签数 $\gg R$，因为可取 $\mathrm N(X)\le R/g$ 的所有奇范数 $X$，各有 $g$ 个提升，而且 $R/g\to\infty$ 一致成立。由 (9)，对固定 $a'$，

$$
          \Pr[n_{a'}(z)\le100R]\le C_1(\delta/\kappa+1/l).   \tag{10}
$$

这里用到每个向量对对应 $\delta$ 个标签。独立取 $l$ 个标签。如果在 $a'$ 的范数和小于 $B/20$，则至少一半满足 (10) 的事件。因此失败概率至多
$2^l[C_1(\delta/\kappa+1/l)]^{l/2}$。对 $H<\kappa/\delta\le l$，先取绝对常数 $H$ 充分大，再用 $O(l^4)$ 的近邻数求和，得到 $o(1)$。对 $\kappa/\delta>l$ 求和得到 $B 2^l(2C_1/l)^{l/2}=o(1)$。于是每个顶点都可以取一组 $l$ 个标签，在本点的范数和至多 $B/1000$，在所有满足 $\kappa/\delta>H$ 的点至少为 $B/20$。这里的概率只用于存在性证明。

用 $\kappa/\delta\le H$ 连接不同顶点。图的最大度有绝对上界，故可用常数种颜色着色。给顶点权 $\varphi(g)B/g$，选总权最大的一色 $I$。总权有下界

$$
 \sum_{a\in I}\frac{B\varphi(g)}{g}
 \gg\sum_{g\mid B,\ g\le B^{1/3}}\frac{B}{g}\varphi(g)\varphi(B/g)
 \gg B^2.                                                     \tag{11}
$$

最后一个和若不截断就是 $J_2(B)$，按素数幂验证即可。删掉的部分至多 $B^{5/3}\tau(B)=o(B^2)$。

## 5. 限制秩和全局维数

对 $a\in I$，先取第 4 节的 $l$ 个坐标之积。其相对阶在本组是某个 $e_a\le B/2000$，在其他选中组至少 $B/40-lg'/2>B/50$。本组内每个最小项唯一。对每个 $0\le u\le\lfloor B/(2000g)\rfloor$，把 $u$ 写成四个三角数 $v(v-1)/2$ 之和。再乘四个坐标，分别取 $X=v+(v-1)\mathrm i$，范数 $4\cdot v(v-1)/2+1$。这些坐标在本组增加总阶 $2gu$，在其余组增加非负阶。最后再乘第 3 节的一个提升坐标 $z_*+mv$，对所有 $v$ 取列。其在本组相对阶为零。

对同一 $(a,u)$，取 (8) 中 $\varphi(g)$ 个线性无关列，其首项矩阵仍有满秩，因为原有乘积只把各行乘以非零常数。这些次数 $l+5$ 的单项式限制到 $X_0=0$ 的超平面除子后线性无关。事实上若有一个限制为零的非平凡关系，取含非零系数的一组 $a$ 及其中最小的 $u$。在这组对应的源尖点，阶 $e_a+2gu$ 小于 $B/500$，也小于 $(B-g)/2$。其他组的项不能影响这一级，本组首项满秩也排除了相消。由 (11)，限制秩至少 $cB^2$，$c>0$ 为绝对常数。

为说明如何取得 (2)，简述[一般超平面的论证][rank]。在像的线性包里取一般超平面，将其独立参数的函数域记为 $K$。对一般超平面，限制秩至少等于上面的特殊限制秩。确实，将 $U_s$ 视为 $H^0(Y,\mathcal O(sE))$ 的子空间，限制到截面 $w$ 的零除子时，秩为

$$
 \dim\big(U_s+w H^0(Y,\mathcal O((s-1)E))\big)
                         -\dim H^0(Y,\mathcal O((s-1)E)).
$$

第一项是一个矩阵的秩。一般超平面截面给出 $K$ 上的 $D$ 次域 $F$，没有严格中间域。这里用特征零下一般超平面截面的二重传递性，亦可看过曲线上一点和过有序两个不同点的超平面关联簇，它们都是不可约的，且一般超平面避开奇点并横截。

用一个非零线性坐标的 $s$ 次幂平凡化，把限制像看成 $F$ 中的 $K$ 线性子空间 $A_s$。它包含一且 $A_i A_j$ 的线性包是 $A_{i+j}$。由[秩证明式 (7)][rank]，两个非零子空间的乘积张成空间的维数至少为两维数之和减一与 $D$ 的较小者。由于 $\dim A_{l+5}\gg B^2\gg D$，用绝对常数次乘积就得到 $A_{j_0}=F$，其中 $j_0=O(L_B)$，之后维数保持为 $D$。乘一般超平面截面将 $U_{j-1}$ 单射到 $U_j$ 的限制核，所以 $j\ge j_0$ 时 $\dim U_j-\dim U_{j-1}\ge D$。相加得到 (2)，也完成了 (1) 的证明。

## 6. 对算法的后果与核验范围

[条件方案](README.md)中 $\log B=\Theta(\sqrt n)$，$h_*=7d=\Theta(\sqrt{n/\log n})$，所以 $h_*/L_B\to\infty$。由 (1)，在全部候选模数上一致有

$$
           \frac{m_{h_*}}{h_*B^{7/4}}\gg B^{1/4}\longrightarrow\infty .
$$

因此该方案的假设 S 与这里的推导冲突，不能再作为可信的提速依据。固定把指数 $7/4$ 换成任何小于二的数同样无效。上面的限制只涉及特征零的公共连续表，未给出其他权重、其他展开或椭圆曲线离散对数本身的时间下界。

[检验脚本](check_cusps.py)用整数和有理数核对尖点最小范数、同阶相位、格点重数和缩放子格，并用小模数实际秩检验 (3)。样本列在[核验记录](cusps.txt)。这是手写证明，有限实验不代替渐近论证。

[geom]: ../../preprints/A-deterministic-subexponential-algorithm-for-elliptic-curve-discrete-logarithms-December-15-2026/supplement/research/shell-geometry.md
[rank]: ../../preprints/A-deterministic-subexponential-algorithm-for-elliptic-curve-discrete-logarithms-December-15-2026/supplement/research/shell-rank.md
[nested]: ../../preprints/A-deterministic-subexponential-algorithm-for-elliptic-curve-discrete-logarithms-December-15-2026/supplement/research/shell-divisors.md
[orders]: ../../preprints/A-deterministic-subexponential-algorithm-for-elliptic-curve-discrete-logarithms-December-15-2026/supplement/research/shell-orders.md
