# Large principal minors at linearly growing orders

This side result uses only finite-dimensional linear algebra. It concerns
arbitrary principal submatrices, whose row and column index sets agree.
Their common index set need not be an initial interval.

**Lemma.** Let $M$ be a real symmetric matrix of size $n\ge1$. Assume
$s_r(M)\ge L>0$, where $s_r$ is the r-th largest singular value,
$1\le r\le n$. For any $0<\varepsilon<r/n$, there exists a principal
submatrix $M[S,S]$ of order $k>r-\varepsilon n$ with
$$
   |\det M[S,S]|^{1/k}\ \ge\
     L\,2^{-3/\varepsilon-2/(r/n-\varepsilon)} .
$$

**Proof.** Let $P(z)=\det(I+zM)=\sum_{k=0}^n e_kz^k$. Equivalently,
$e_k$ is the sum of the $k$-th principal minors and is also the
$k$-th elementary symmetric polynomial of the real eigenvalues.
Put $t=1/L$ and $B=2^{3/\varepsilon}$. The triangle inequality and
$1+u\le\sqrt{2(1+u^2)}$ for $u\ge0$ give
$$
 \sum_k |e_k|t^k\le \prod_j(1+ts_j)\le 2^{n/2}|P(it)|.
$$
Since $ts_j\ge1$ for $j\le r$,
$$
 |P(iBt)|/|P(it)|=\prod_j\sqrt{\frac{1+B^2t^2s_j^2}{1+t^2s_j^2}}
 \ \ge\ (B/\sqrt2)^r .
$$
Thus
$$
 \sum_{k\le r-\varepsilon n}|e_k|(Bt)^k
  \le 2^{(n+r)/2}B^{-\varepsilon n}|P(iBt)|
  \le 2^{-2n}|P(iBt)|.
$$
As $|P(iBt)|\ge1$, the remaining terms total at least $1/2$
in absolute mass. Expanding those coefficients by principal minors yields
$$
 \sum_{|S|>r-\varepsilon n}|\det M[S,S]|(Bt)^{|S|}\ge1/2.
$$
There are at most $2^n$ terms. Consequently some term of order $k$
is at least $2^{-n-1}$. Taking roots and using
$(n+1)/k\le2/(r/n-\varepsilon)$ gives the claim.

**Application.** If $s_{\lceil\alpha n\rceil}(H_n)\ge c n^{1/3}$ eventually,
as in the published [squarefree spectral lower bound](https://github.com/lean4human/L4H-20270101-063139-2F08-SquarefreeHankelDeterminantRootGrowth/issues/2#issuecomment-8276191251),
then for every fixed $0<\varepsilon<\alpha$, there is an index set of
size $k>(\alpha-\varepsilon)n$ with determinant root
$\gg_{\alpha,c,\varepsilon} n^{1/3}$. The prior rank envelope
$s_j(H_n)\ll n j^{-2/3}$ bounds this root above by $O_{\alpha,\varepsilon}(n^{1/3})$
by compression, determinant as product of singular values and $k!\ge(k/e)^k$.
The result does not require nonsingularity of the full matrix.

The direct rank proof in ExplicitGap.md implies the singular-value
hypothesis with absolute constants after a small change. In its final
subspace argument intersect with the right singular subspace of $A$
having singular values below $1/(12Y^2)$. The Frobenius-loss term is
then $2304Y^4/X$. For $X=100000Y$ this estimate alone is insufficient.
Instead in the last step use $1/(60Y^2)$; the loss term is
$(16\cdot60^2/9^2)Y^4/X$. Then
$$
 1/48-8\cdot100000^6/10^{34}-16\cdot60^2/(9^2\cdot100000)>1/100 .
$$
Hence for $n\ge10^{34}$, there are more than $n/10^{37}$ singular
values of $H_n$ at least $n/(60Y^2)\ge n^{1/3}$.
