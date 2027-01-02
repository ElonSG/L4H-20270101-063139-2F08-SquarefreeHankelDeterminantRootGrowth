# Both signs of the squarefree Hankel spectrum at moving indices

[Question and pinned target](https://github.com/lean4human/L4H-20270101-063139-2F08-SquarefreeHankelDeterminantRootGrowth/blob/4ebf41b185f5e5b25a0bb7f31d08ac693c261dbe/lean/targets/proposition/Target.lean). Let $A=M_n/n$, where
$M_n(i,j)=\mu^2(i+j)$ with $1\le i,j\le n$. Write
$\lambda_j^+(A)$ for its positive eigenvalues in decreasing order, and
$\lambda_j^-(A)$ for the magnitudes of the negative ones in decreasing
order. Write $s_j(A)$ for singular values. Put

$$
\delta=\prod_p(1-p^{-2}),\qquad
C=\prod_p (1-1/p)\left(1+(p^2-1)^{-1/2}\right).
$$

**Result.** For every integer sequence $j\to\infty$ with $j=o(n)$, both
signed lists have at least $j$ entries for all sufficiently large $n$, and

$$
\lambda_j^\pm(A)\sim\delta(C/(6j))^{2/3},
\qquad s_j(A)\sim\delta(C/(3j))^{2/3}.
$$

A consequence at the critical power is

$$
\lim_{n\to\infty}\frac{\sum_{j=1}^n s_j(M_n)^{3/2}}{n^{3/2}\log n}
=\frac{C\delta^{3/2}}{3}.
$$

Each sign contributes half the constant. These are estimates for most of
the logarithmic index scale. The smallest singular values are still outside
their scope, so the determinant conjecture remains open.

## Earlier results and the missing range

[Sun's question](https://github.com/oeis/oeisdata/blob/9b59c758280f870fb681f548fc4827e5ee2fc91c/seq/A228/A228549.seq#L5-L6) asks about the determinant.
We build on wanghuan-520 and collaborators' two-grid difference map, Gram
estimate and rectangular singular-value correction (lines 67–90 of
the linked note), and on loning's fixed-index signed lists (discussion
checked 2027-01-02). This revises the credit in our first version.
Here Parseval bounds the grid energy directly. We track both signs
at growing indices and sum the quantitative errors to obtain
$\sum_j s_j(A)^{3/2}=(C\delta^{3/2}/3)\log n+O(1)$.


[Earlier cutoff and Gram estimate](https://github.com/wanghuan-520/L4H-20270101-063139-2F08-SquarefreeHankelDeterminantRootGrowth/blob/9dd2bcdb51767986f77d249d72b441819ed8ad6e/docs/research/squarefree-hankel-spectral-bounds/spectral-bounds.md#L67-L90) · [Fixed-index calculation](https://github.com/lean4human/L4H-20270101-063139-2F08-SquarefreeHankelDeterminantRootGrowth/issues/2#issuecomment-8294374867) · [Baake and Grimm, equation (12)](https://iopscience.iop.org/article/10.1088/1742-5468/ab02f2)

## Elementary energy estimate for two grids

Write $e(t)=\exp(2\pi it)$ and $F_n(t)=n^{-1}\sum_{i=1}^n e(it)$.
For any positive integers $L,n$,

$$
\sum_{k=1}^{L-1}|F_n(k/L)|^2
=\frac{r(L-r)}{n^2}\le\frac Ln,\qquad r=n\bmod L.
$$

Indeed, sum also over $k=0$ and use orthogonality. The result is
$L/n^2$ times the sum of squares of the occupancy counts of the residue
classes modulo $L$. Those counts are $\lfloor n/L\rfloor$ or one
larger, the latter exactly $r$ times. Subtract the contribution 1 at
zero. The inequality also follows by bounding each class size by
$\lfloor n/L\rfloor+1$.

Take two complete grids of orders $a,b$. The difference map onto the
grid of order $L=\operatorname{lcm}(a,b)$ is a surjective homomorphism
of finite abelian groups, since $1/a$ and $1/b$ generate that group.
Its fibres have size $g=ab/L$. Retaining any subsets and deleting equal
frequencies leaves total squared correlation at most $ab/n$.

This last inequality is formalized in [GridEnergy.lean](GridEnergy.lean)
in its bounded-fibre form. The proof uses the class-size estimate.
Its frequency slots need only be nonzero residues with multiplicity at
most $g$. The equality with the exact remainder above and the application
to the two concrete cyclic groups are written arguments.

## The cutoff and its signed spectrum

Let $Y\to\infty$, $Y^3=o(n)$, and fix a sufficiently large integer $K$. Put
$X=\lfloor KY\rfloor$. Replace $\mu^2(j)$ by
$\sum_{d\le X,\ d^2\mid j}\mu(d)$ in $A$, calling the result $H$.
The squared Frobenius error is $O(1/X)$ uniformly in $n$. To see this,
bound the squared omitted sum by the number of ordered pairs of omitted
divisors. Each sum index occurs at most $n$ times. Thus the squared error
is at most $2\sum_{d,e>X}\operatorname{lcm}(d,e)^{-2}$. Setting
$d=gu,e=gv$ with $g=\gcd(d,e)$ bounds this by
$2\sum_{g\ge1}g^{-2}(\sum_{u>X/g}u^{-2})^2=O(1/X)$ by splitting at $g=X$.

Collect the distinct frequencies from all grids of orders $d^2$ with
squarefree $d\le X$. Each frequency belongs to a unique class indexed
by the radical $d$ of its reduced denominator, with $d=1$ for zero.
Its coefficient is

$$
c_{d,X}=\sum_{k\le X/d}\frac{\mu(dk)}{(dk)^2},\qquad
\left|c_{d,X}-\frac{\mu(d)\delta}{L_d^2}\right|\le\frac{2}{dX},
\quad L_d=\prod_{p\mid d}\sqrt{p^2-1}.
$$

The infinite sum follows by the absolutely convergent product over
primes outside $d$. The tail bound uses $\lfloor X/d\rfloor\ge X/(2d)$.
There are $L_d^2$ distinct frequencies of type $d$ by counting the
nonzero residues modulo $p^2$ separately for each $p\mid d$.
Moreover $\sqrt\delta\,d\le L_d\le d$, so the relative error with
respect to the infinite coefficient is at most $2d/(\delta X)$.

Let $U$ have unit columns $n^{-1/2}(e(i\theta))_{i=1}^n$, one per
distinct frequency. Then $H=U T U^*$ with $T_{\theta,-\theta}=c_{d,X}$
and all other entries zero, interpreting frequencies modulo one.
Indeed the conjugation on the right produces $e((i+j)\theta)$.
The matrix $T$ is Hermitian. Each opposite pair has one eigenvalue of
each sign of magnitude $|c_{d,X}|$. The two possible self-opposites are
zero frequency and the half frequency. Their counting error is at most two.

## Transfer at a moving threshold

If $m$ is the number of columns, $m\le X^3=o(n)$ for fixed $K$.
Each column has norm one. Applying the two-grid estimate to each ordered
pair of types gives

$$
 \|U^*U-I_m\|_F^2\le
 \frac1n\left(\sum_{d\le X}d^2\right)^2\le X^6/n .
$$

In particular, for fixed $0<\eta<1/4$ at most
$b\le X^6/(n\eta^2)=o(Y^3)$ eigenvalues of $U^*U$ are outside
$[1-\eta,1+\eta]$. In a singular value decomposition, replace the
corresponding singular values by 1, completing orthonormal systems
at zero as needed. The new matrix $V$ has $\operatorname{rank}(U-V)\le b$.
Thus $H-VTV^*$ has rank at most $2b$.
For $N_+(R,t)$ counting eigenvalues strictly larger than $t>0$,

$$
N_+(T,t/(1-\eta))\le N_+(VTV^*,t)
\le N_+(T,t/(1+\eta)).
$$

In fact, putting $P=V^*V$, the nontrivial block is unitarily equivalent
to $P^{1/2}TP^{1/2}$. Its count is the positive index of $T-tP^{-1}$.
Bound $P^{-1}$ between $(1+\eta)^{-1}I$ and $(1-\eta)^{-1}I$.
Replacing $T$ by $-T$ proves the negative version.

Set $\tau=\delta/Y^2$. Split $A-H$ into a piece of operator norm at most
$\eta\tau$ and a piece of rank at most $\|A-H\|_F^2/(\eta\tau)^2
=O(Y^3/(K\eta^2))$. This is the spectral truncation of a Hermitian
matrix. A rank-$r$ perturbation changes either count by at most $r$
by intersecting a trial space with its kernel. The small norm piece
shifts the threshold by at most $\eta\tau$. Hence, for either sign,

$$
N_\pm(T,\tau(1+\eta)/(1-\eta))-R
\le N_\pm(A,\tau)
\le N_\pm(T,\tau(1-\eta)/(1+\eta))+R,
\qquad R\le 2X^6/(n\eta^2)+O(Y^3/(K\eta^2)).
$$

## Counting the ideal frequencies

For squarefree $d$, the counting function $Q(y)=\#\{d:L_d\le y\}$
satisfies $Q(y)\sim Cy$. For a fixed cutoff $P$, retain in
$L_d/d$ only the factors with $p\le P$. The resulting proxy $L_{d,P}$
satisfies $e^{-O(1/P)}L_{d,P}\le L_d\le L_{d,P}$ uniformly in $d$.
On squarefree integers, requiring exactly the primes in $S$ among the
primes up to $P$ gives natural density

$$
\delta\prod_{p\in S}\frac1{p+1}\prod_{p\le P,\ p\notin S}\frac{p}{p+1}.
$$

This is the Chinese remainder theorem for finitely many prime squares,
followed by a tail bounded in density by $\sum_{p>B}p^{-2}$ as the
auxiliary cutoff $B$ tends to infinity. Count $L_{d,P}\le y$ on each
such class by scaling $y$. Summing yields density per unit $y$ equal to
$\delta\prod_{p\le P}\frac{p}{p+1}(1+1/\sqrt{p^2-1})$. Passing to the
limit gives $C$ since the factors including $\delta$ are $1+O(1/p^2)$.
Partial summation now gives

$$
 \sum_{L_d\le y}L_d^2
 =y^2 Q(y)-2\int_0^y u Q(u)\,du\sim (C/3)y^3 .
$$

For fixed $\eta$ each threshold used for $T$ lies between $\tau/2$
and $2\tau$. Since $|c_{d,X}|\le\zeta(2)/d^2$, terms with $d>4Y$
cannot contribute. On $d\le4Y$ the relative error is at most $16/(\delta K)$.
The ideal lists at these two thresholds therefore bound the truncated
counts after moving each threshold by a relative $O(1/K)$. No ideal term
above a moved threshold is lost outside the cutoff for sufficiently large
$K$, since $\delta/L_d^2\le1/d^2$. Strict versus weak boundary counts give
the same asymptotic by squeezing between radii $(1\pm\epsilon)y$.

The ideal number of terms of either sign strictly above a threshold $t>0$
is half the sum of $L_d^2$ over $L_d<\sqrt{\delta/t}$, up to a bounded
correction from the two self-opposite frequencies.
Divide by $Y^3$, let $n$ grow first, then $K$ grow, then $\eta$ decrease
to zero. It follows that $N_\pm(A,\delta/Y^2)\sim C Y^3/6$.
This holds along every $Y\to\infty$ with $Y^3=o(n)$. Taking radii
$(1\pm\epsilon)(6j/C)^{1/3}$ and using monotonicity gives the signed
asymptotics. Adding the counts gives the singular-value version.

## The critical moment

For any fixed $0<a<b<1$, the estimate is uniform for
$n^a\le j\le n^b$ by the sequential criterion. The contribution of
these indices to $\sum_j s_j(A)^{3/2}$ is asymptotic to
$(b-a)(C\delta^{3/2}/3)\log n$. The [rank envelope](https://github.com/wanghuan-520/L4H-20270101-063139-2F08-SquarefreeHankelDeterminantRootGrowth/blob/9dd2bcdb51767986f77d249d72b441819ed8ad6e/docs/research/squarefree-hankel-spectral-bounds/spectral-bounds.md)
bounds every summand by a constant times $1/j$. The other two ranges
contribute at most $O((a+1-b)\log n+1)$. Send $a$ to zero and $b$ to one.
The same proof applies to either signed list, padding with zeros.

## Check and attribution

Lean 4.35.0 checks the finite Fourier energy bound and its bounded-fibre
normalization. The operator comparison and limiting argument above are
written proofs. The matrix uses Sun's one-based indexing and the original
squarefree test. The indexing in the finite Lean lemma starts at zero
because a shift multiplies the geometric sum by a unit complex phase.
Use the frozen environment with its Mathlib build on LEAN_PATH. Run
the two commands below after adding this directory to LEAN_PATH.

```sh
lean +leanprover/lean4:v4.35.0 --trust=0 -j2 -DwarningAsError=true -o GridEnergy.olean GridEnergy.lean
leanchecker +leanprover/lean4:v4.35.0 -v GridEnergy
```

The Codex coordinator adapted the earlier Gram comparison to both signs, derived the
critical moment and verified the grid inequality in Lean. A
parallel Codex contributor supplied the elementary counting argument and
another reviewed the moving-threshold estimates. Original contributions
are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

[Bounded error in the critical moment](Quantitative.md) ·
[Quantitative existence of nonzero leading determinants](NonzeroOrders.md)

[Explicit gap bound](ExplicitGap.md) · [Large principal minors](PrincipalProducts.md)

A parallel Codex contributor supplied the explicit constants and the
principal-minor argument. The latter gives a determinant root of order
$n^{1/3}$ for some principal submatrix of size proportional to $n$.
Its indices need not be the first consecutive indices. These written
arguments and the finite Lean files share the license above.
