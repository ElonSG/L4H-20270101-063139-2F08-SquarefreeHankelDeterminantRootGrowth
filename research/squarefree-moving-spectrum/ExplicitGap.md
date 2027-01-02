# Explicit normal-order intervals for the squarefree Hankel sequence

Here $H_n=(\mu^2(i+j))_{1\le i,j\le n}$, $D_n=\det H_n$, $D_0=1$.
The moving-index singular-value asymptotic is not needed for these estimates.
We use the cutoff and complete-grid energy approach of
[the prior upper/lower bounds](https://github.com/lean4human/L4H-20270101-063139-2F08-SquarefreeHankelDeterminantRootGrowth/issues/2#issuecomment-8276191251)
and the [moving-index argument](README.md), with explicit constants.

**Claim.** For every integer $x\ge2\cdot10^{34}$ there is an order
$$
   \lfloor x/2\rfloor/10^{37}<r\le x,\qquad D_r\ne0.
$$
In particular, for consecutive nonzero orders $a<b$ with
$b>2\cdot10^{34}$, the intervening zero run has length at most
$2\cdot10^{37}a-1$. At least
$1+\lfloor\log(x/(2\cdot10^{34}))/\log(4\cdot10^{37})\rfloor$
orders in $[1,x]$ are nonsingular. The constants are deliberately loose.

## Spectrum to rank with explicit constants

For $n\ge10^{34}$, choose
$Y=\lfloor(n/10^{34})^{1/3}\rfloor$, $X=100000Y$.
Normalize by $A=H_n/n$ and truncate its entries to
$T(i,j)=n^{-1}\sum_{d\le X,\ d^2\mid i+j}\mu(d)$.
The error satisfies
$$
 \|A-T\|_F^2\le2\sum_{d,e>X}\operatorname{lcm}(d,e)^{-2}\le16/X.
$$
Indeed each sum index occurs at most $n$ times, and at most
$2n/\operatorname{lcm}(d,e)^2$ eligible multiples occur. Writing
$d=gu,e=gv$ for the gcd $g$ and then dropping coprimality, use
$\sum_{u>X/g}u^{-2}\le2g/X$ for $g\le X$ and $\sum_{u\ge1}u^{-2}\le2$
otherwise. The sum over $g\le X$ is at most $4/X$; the rest is at most
$4/X$. The stated $16/X$ bound follows for $X\ge2$.

Write $T=UCU^*$ with $U$ having as columns the distinct normalized
frequencies on the grids of order $d^2$ for squarefree $d\le X$.
The column of frequency $\theta$ has entries
$n^{-1/2}\exp(2\pi i r\theta)$, $1\le r\le n$. In the coefficient
matrix $C$ frequency $\theta$ is paired with $-\theta$. If the radical
of the reduced denominator is $d$, the coefficient has magnitude
$$
 \left|\sum_{k\le X/d}\frac{\mu(dk)}{d^2k^2}\right|
 \ge d^{-2}(2-\zeta(2))>1/(3d^2).
$$
This uses only $\sum_{k\ge1}k^{-2}<5/3$, also seen by adding the first
six terms and bounding the remaining tail by $1/6$. The coefficient
matrix therefore has at least $Y^3/48$ singular values bigger than
$1/(3Y^2)$. To justify the count, for each squarefree $d$ exactly
$\prod_{p\mid d}(p^2-1)$ grid points have radical $d$. This is strictly
greater than $d^2/2$, since
$\sum_{p}p^{-2}\le1/4+1/9+\sum_{k\ge2}(2k+1)^{-2}
 \le1/4+1/9+1/8<1/2$.
The odd-integer sum is bounded by $1/8$ by integrating the convex function
$t\mapsto(2t+1)^{-2}$ over the consecutive unit intervals centered at
$k=2,3,\ldots$.
At least $Y/2$ of the integers up to $Y$ are squarefree by the same
union bound, so their sum of squares is at least $Y^3/24$.

The grid-energy inequality in the [moving-index argument](README.md) gives
$\|U^*U-I\|_F^2\le X^6/n$, hence at most $b\le4X^6/n$ squared
singular values lie outside $[1/2,3/2]$. There are at most
$\sum_{d\le X}d^2\le X^3\le n$ columns. Replacing the exceptional singular
values by 1 in an SVD gives $V$ with
$\operatorname{rank}(V-U)\le b$. Then $VCV^*$ has at least $Y^3/48$
singular values exceeding $1/(6Y^2)$, by the least singular value bound
on $V$ applied on both sides. More explicitly, in a thin QR factorization
$V=QR$, $R$ is invertible with $\|R^{-1}\|\le\sqrt2$; apply the ideal
property to $C=R^{-1}(RCR^*)R^{-*}$. Also
$\operatorname{rank}(VCV^*-T)\le2b$. Hence $T$ has a subspace of
dimension at least $Y^3/48-2b$ on which every unit vector has image of
norm at least $1/(6Y^2)$, by intersecting the corresponding right
singular subspace of $VCV^*$ with the kernel of the rank perturbation.

Intersect once more with $\ker A$. Summing $\|(T-A)v\|_2^2$ over an
orthonormal basis of the intersection bounds its dimension by $576Y^4/X$.
It follows that
$$
 \operatorname{rank} H_n \ge Y^3/48 -8X^6/n -576Y^4/X
 \ge Y^3(1/48-8\cdot100000^6/10^{34}-576/100000)
 >Y^3/100 >n/10^{37}.
$$
The last step uses $n<10^{34}(Y+1)^3\le8\cdot10^{34}Y^3$.
Complex and real ranks agree for a real matrix.

## Scalar orders

The rank-to-normal-index inequality in RankNormal.lean gives an $r$
between $\operatorname{rank}H_n$ and $2n-\operatorname{rank}H_n$
with $D_r\ne0$. Take $n=\lfloor x/2\rfloor$. Taking $x=b-1$ gives
$\lfloor(b-1)/2\rfloor<10^{37}a$, hence $b\le2\cdot10^{37}a$.
Apply the order interval successively to
$\lfloor x/(4\cdot10^{37})^i\rfloor$, as long as this is at least
$2\cdot10^{34}$. These order intervals are disjoint since for each
integer $t\ge2$, $\lfloor t/2\rfloor\ge t/3$.

For consecutive nonsingular leading orders $a<b$, the nullity at
each $a\le n\le b$ is $\min(n-a,b-n)$. This follows from the normal
order bound in RankNormal.lean and the two elementary rank bounds
$\operatorname{rank}H_n\ge a$ and
$\operatorname{rank}H_n\ge b-2(b-n)$ by deleting rows and columns.
GapExact.lean formalizes this classical rank profile. Its summed nullity
on $a\le n<b$ is exactly $\lfloor(b-a)^2/4\rfloor$.

The leading-minor/recurrence mechanism is classical. See S. Pozza and
M. Pranić, *The Gauss quadrature for general linear functionals, Lanczos
algorithm, and minimal partial realization*, Numerical Algorithms,
[DOI](https://doi.org/10.1007/s11075-020-01052-y), [Section 3, pp. 7–9](https://arxiv.org/pdf/1903.11395#page=7).
Their $\Delta_{k-1}$ corresponds to order $k$ here. Equations (3.3)–(3.4)
and Proposition 3.5 give the relation between vanishing determinants
and the recurrence residual. The Lean files prove the finite linear algebra;
the explicit rank estimate above is a written proof.
