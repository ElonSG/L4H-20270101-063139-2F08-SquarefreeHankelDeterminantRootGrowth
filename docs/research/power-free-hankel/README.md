# Determinant upper bounds for power-free Hankel matrices

For an integer \(r\ge2\), let \(M_n^{(r)}\) be the \(n\times n\) matrix whose entry in one-based row \(i\) and column \(j\) is one if \(i+j\) is \(r\)-free, and zero otherwise. Then for each fixed \(r\),
\[
|\det M_n^{(r)}|^{1/n}=O_r(n^{1/(r+1)}).
\]
The squarefree case concerns the same matrices as Sun's OEIS A228549. The published squarefree argument in Lean4Human topic 2F08 uses a Möbius cutoff, a residue rank bound and a greatest-common-divisor decomposition. The calculations below extend those steps to any fixed exponent \(r\). [Original question](https://oeis.org/A228549) · [Published squarefree work](https://github.com/lean4human/L4H-20270101-063139-2F08-SquarefreeHankelDeterminantRootGrowth/issues/2)

For \(D\ge1\), take the cutoff with entries
\[
(B_D)_{ij}=\sum_{1\le d\le D}\mu(d)\mathbf 1_{d^r\mid i+j}.
\]
In the full finite sum, squarefree \(d\) range over products of the primes whose \(r\)th powers divide \(i+j\). Summing their signs gives zero if there is any such prime and one otherwise. The \(d\)-summand has rows indexed by the residue of \(i\) modulo \(d^r\), so
\[
\operatorname{rank} B_D\le \sum_{d=1}^D d^r\le D^{r+1}.
\]
The attached Lean module proves the last bound for the complete cutoff with arbitrary real weights by a rectangular matrix factorization.

For the residual, count the pairs of divisors whose powers both divide an entry's index sum. At most \(n\) ordered index pairs yield each such sum, and the number of multiples of \(\operatorname{lcm}(d,e)^r\) through \(2n\) is at most \(2n/\operatorname{lcm}(d,e)^r\). Thus
\[
\begin{aligned}
\|M_n^{(r)}-B_D\|_F^2
&\le 2n^2\sum_{d,e>D}\operatorname{lcm}(d,e)^{-r}\\
&\le 2n^2\sum_{g\ge1}g^{-r}
       \biggl(\sum_{a>D/g}a^{-r}\biggr)^2
\le A_r n^2 D^{1-r},
\end{aligned}
\]
where \(A_r=2(4^{r-1}/(r-1)^2+4/(r-1))\). For the second inequality write \(d=ga,e=gb\) with \(g=\gcd(d,e)\), then remove the coprimality condition from this sum of nonnegative terms. For \(g\le D\), integral comparison gives
\[
\sum_{a>D/g}a^{-r}
\le\frac{\lfloor D/g\rfloor^{1-r}}{r-1}
\le\frac{2^{r-1}}{r-1}(D/g)^{1-r}.
\]
The corresponding outer sum is bounded by using \(\sum_{g\le D}g^{r-2}\le D^{r-1}\). For \(g>D\), the inner sum is at most \(1+1/(r-1)\le2\). Integral comparison bounds the \(g>D\) tail by \(D^{1-r}/(r-1)\).

For the \(k\)th largest singular value, \(k\ge2\), choose \(D=\lfloor(k/2)^{1/(r+1)}\rfloor\). The span of the top \(k\) right singular vectors meets \(\ker B_D\) in dimension at least \(k-D^{r+1}\ge k/2\). On this intersection every unit vector has residual norm at least \(\sigma_k(M_n^{(r)})\). Sum over an orthonormal basis of the intersection to obtain
\[
\sigma_k(M_n^{(r)})^2\le 2A_r n^2 k^{-1}D^{1-r}.
\]
Since \(\lfloor x\rfloor\ge x/2\) for \(x\ge1\), this gives \(\sigma_k(M_n^{(r)})\le C_r n\, k^{-r/(r+1)}\) with \(C_r=\sqrt{A_r}\,2^{r/2+(r-1)/(2(r+1))}\). The first singular value is at most \(n\) by the Frobenius norm. Multiply the bounds and use \(n!\ge(n/e)^n\) to obtain
\[
|\det M_n^{(r)}|^{1/n}
\le C_r e^{r/(r+1)} n^{1/(r+1)}.
\]

The matrix factorization and cutoff rank bound in PowerFreeCutoffRank.lean passed strict compilation and independent kernel replay with Lean 4.35.0 and Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679. The Möbius identity, residual estimate and determinant bound above were checked in the written proof. This upper bound gives no divergent lower bound for the squarefree determinant roots. The squarefree cutoff formalization grew out of the publication worker's independent calculation and was compared with Wang Huan's published package before considering public delivery.

## Replay

From the topic checkout with its pinned Lean and Mathlib dependencies available, run the following.

```sh
research_dir="$PWD/docs/research/power-free-hankel"
cd lean/environment
lake env sh -c '
  cd "$1" &&
  lean --trust=0 -DwarningAsError=true -o PowerFreeCutoffRank.olean PowerFreeCutoffRank.lean &&
  LEAN_PATH="$1:$LEAN_PATH" leanchecker -v PowerFreeCutoffRank
' sh "$research_dir"
```
