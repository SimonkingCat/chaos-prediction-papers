# 共边的点积修正

[角度界](Faces.md) · [复核程序](dot85.py)

同一条边的两个端点是确定的单位向量，记其点积为 $d_i$。若一侧的面积上界只能在某个边长附近达到，另一侧可能需要不同的边长。为避免把这两个理想情况分别当作可以实现，对两面分配互为相反数的系数 $k_i$，逐面上界改为计算

$$
E-\sum_j\lambda_j\alpha_j-\sum_i k_i d_i.
$$

全部面相加时逐边抵消，所需总和不变。程序接口 weighted(t,k) 沿用[权重表](faces85.py)的三元组，边的顺序为 01、12、20。角系数和边系数均以百万分之一为单位，返回的上界以 $10^{-12}$ 为单位。边系数可正可负。

## 1　内部极点

沿用[扇形分解](Faces.md)的符号。写 $\delta=1-d$。先把 $k\delta$ 加在扇形上，最后逐面扣掉 $\sum k_i$。令 $y=v^2,\ c=\cos x$。由球面余弦定理，

$$
\delta=\frac{2y(1+p^2+2pc)}{(1+y)(1+p^2y)}.
$$

原来每个扇形的待验函数为 $AF-DB-Cx$，其中 $A=2-a-b>0$，$D=b-a\ge0$，$C=a+t$。等距边把 $D/2$ 加进 $C$ 后置 $D=0$。现在考虑

$$
H=AF-DB-Cx+k\delta.
$$

**固定 $x,p$，只需检查 $y=0$ 与 $y$ 的上端点。** 对 $y$ 求导，除以正数 $(1-p^2y^2)/[(1+y)^2(1+p^2y)^2]$，得到

$$
A p\sin x\cdot
\frac{(1+y)^2(1+p^2y)^2}
{(1-p^2y^2)(1-2pyc+p^2y^2)}
+2k(1+p^2+2pc).
$$

这里 $0\le p\le1$ 且 $0\le y<1$。分式单调不减，因为分母第二项的对数导数至多为 $2p/(1+py)\le2/(1+y)$。所以导数只可能从负变正，最大值在端点处。$y=0$ 时只需用 $-DB-Cx\le\max(0,-C\pi)$。异类边在 $k\ne0$ 时即使 $D=0$ 也要保留 $p$ 的全区间，同类边则取 $p=1$。

**上端点的整数区间比较。** 每个矩形都对 $H$ 各项作向外包围。核验程序用原来 $AF-DB-Cx$ 的上界，再对上式中的 $\delta$ 按 $k$ 的正负取上界或下界。可用以下导数减少二分次数

$$
\begin{aligned}
\partial_p H &= \sin x\left[
\frac{Ay}{1-2pyc+p^2y^2}-\frac{D}{1+2pc+p^2}\right]
+\frac{4ky[p(1-y)+c(1-p^2y)]}{(1+y)(1+p^2y)^2},\\
\partial_x H &= \partial_x(AF-DB-Cx)-
\frac{4kpy\sin x}{(1+y)(1+p^2y)}.
\end{aligned}
$$

若第一式在整个矩形的下界非负，取 $p$ 的上端点即可。固定 $p$ 后用第二式得到中点值到整个区间的误差界。所有取整都朝保守方向。浮点数只提议斜率和上界，不能通过整数验证就放宽后重验。

## 2　外部或边界极点

先用[外部极点的角度界](Faces.md)得到 $W=E-\sum_j\lambda_j\alpha_j\le W_0$。对 $k_i>0$，用两端最大极距 $R_j,R_h$ 估计

$$
\delta_i\le 1-\cos(R_j+R_h)
=\frac{2(u_j+u_h)^2}{(1+u_j^2)(1+u_h^2)},\qquad u_j=\tan(R_j/2).
$$

对负系数令 $n_i=\max(0,-k_i)$。设三个顶点为 $z_j$，令 $e=z_1-z_0,\ f=z_2-z_0$。有

$$
\sum n_i\delta_i=\tfrac12\left[(n_0+n_1)\|e\|^2+(n_1+n_2)\|f\|^2-2n_1 e\cdot f\right]
\ \ge\ \sqrt{n_0n_1+n_1n_2+n_2n_0}\,\|e\times f\|.
$$

右式由二阶半正定系数矩阵和 $e,f$ 的 Gram 矩阵得到。两者乘积之迹至少为行列式平方根的两倍，奇异情形取极限。设 $c_j$ 为顶点对应的放宽门槛，故 $\|\sum z_j\|\ge\sum c_j$。由立体角公式

$$
\begin{aligned}
\|e\times f\|&\ge|z_0\cdot(e\times f)|
=(4-\sum\delta_i)\tan(E/2)\\
&\ge \frac{(\sum c_j)^2-1}{4} E.
\end{aligned}
$$

最后一步使用 $4-\sum\delta_i=(\|\sum z_j\|^2-1)/2$ 且所有边的端点点积均正。于是 $\sum n_i\delta_i\ge qE$，其中 $q$ 为上面两个下界的系数之积，程序用整数平方根向下取整。

为了合并 $W_0$ 和该扣除量，取 $a=\min_j\lambda_j$。以顶点 $j$ 作极点，其他两点到它的角距均不超过相应最大极距之和。记

$$
t_j=\prod_{i\ne j}\tan((R_j+R_i)/2),\qquad
g_j=\frac{2t_j}{1+t_j}.
$$

由扇形面积公式与凹性，$E\le2\arctan[t_j\sin\alpha_j/(1+t_j\cos\alpha_j)]\le g_j\alpha_j$。这里 $t_j<1$，中间一项对内角的导数单调不增，在零点取 $g_j$。程序用最大半角正切上界计算这些量。由球面角盈，

$$
 W+a\pi\le \min\{W_0+a\pi,\, C_0 E\},\qquad C_0=1-a-\sum_j(\lambda_j-a)/g_j.
$$

因此 $C_0\le0$ 时 $W-qE\le-a\pi$。否则在两条直线相交处或 $E=0$ 取界，得

$$
 W-qE\le -a\pi+
 \max(0,W_0+a\pi)\max(0,1-q/C_0).
$$

加回正系数的上界、减去 $\sum k_i$，再与内部极点的结果取较大值即可。
