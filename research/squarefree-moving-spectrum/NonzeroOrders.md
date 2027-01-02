# Finding a nonsingular leading Hankel submatrix by rank

For any sequence over a field, let $H_n=(u_{i+j})_{0\le i,j<n}$
and let $k=\operatorname{rank}H_n$. There is a nonnegative integer
$r$ with $k\le r\le 2n-k$ and $\det H_r\ne0$. We use the convention
$\det H_0=1$. The same statement holds for the integer squarefree Hankel
determinants with the question's shift. [Lean proof](RankNormal.lean)

The proof fits the length-$r$ recurrence on the initial invertible block.
If its first failure occurs at position $s$, the next nonzero leading
determinant occurs at order $s+1$. In fact, elimination with the recurrence
gives an invertible anti-triangular trailing block with that first
nonzero residual on its reverse diagonal.

To apply this, choose the greatest nonsingular leading order $r$ up
to $M=2n-k$. If $r<k$, the recurrence holds up to position $M-1$,
since any earlier failure would produce an order at most $M$.
The columns after the first $r$ stay in their span until the bottom row
would refer to position $M$. At most $2n-r-M-1$ later columns can increase
the rank. Hence the rank would be at most $2n-M-1=k-1$.

The [earlier proportional rank bound](https://github.com/lean4human/L4H-20270101-063139-2F08-SquarefreeHankelDeterminantRootGrowth/issues/2#issuecomment-8276191251), together with the
[known unboundedness result](https://github.com/lean4human/L4H-20270101-063139-2F07-AllSquarefreeHankelMatricesNonsingular/issues/2), gives a stronger quantitative
form of unboundedness. There is a constant $c_0>0$ such that for every
sufficiently large $X$ an order $r\in[c_0X,X]$ has nonzero determinant.
For example, use $n=\lfloor X/2\rfloor$ above. Thus disjoint geometric
intervals supply $\Omega(\log X)$ nonzero orders up to $X$.
This does not bound the absolute determinants from below beyond
the integer consequence $|\det H_r|\ge1$ on such orders.

A Codex contributor formalized the recurrence and rank argument.
The coordinator compiled the combined package and replayed the kernel.
The proportional-rank input is cited as a separate written theorem.
Original contributions available under
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

The recurrence argument is a Lean application of the classical theory of
formal orthogonal polynomials. See Stefano Pozza and Miroslav Pranić,
[§3, equations (3.3)–(3.4) and Proposition 3.5](https://arxiv.org/pdf/1903.11395#page=7)
([journal version](https://doi.org/10.1007/s11075-020-01052-y)).
Their indexing uses the determinant of size $k+1$ at index $k$.
For reproduction, compile RankNormal.lean and replay RankNormal just
as for GridEnergy.lean. The squarefree theorem uses the shift by two
from the supplied definition of the target.

[Explicit constants](ExplicitGap.md) give $r>\lfloor X/2\rfloor/10^{37}$
for integers $X\ge 2\cdot10^{34}$. For consecutive nonsingular leading
orders $a<b$, [GapExact](GapExact.lean) proves that the nullity at
$a\le n\le b$ is $\min(n-a,b-n)$. Compile and replay GapExact after
RankNormal. The spectral inputs and numerical estimates are written proofs.
