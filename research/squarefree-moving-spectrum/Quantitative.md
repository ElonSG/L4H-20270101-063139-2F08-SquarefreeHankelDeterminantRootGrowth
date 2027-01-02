# A bounded remainder for the critical moment

With the notation of the [main argument](README.md), put $\rho=Y^3/n$.
For some absolute constants $c,\rho_0>0$, uniformly for $Y$ sufficiently
large and $\rho\le\rho_0$, the count of either sign is
$$
N_\pm(M_n/n,\delta/Y^2)=\frac C6Y^3+
 O\left(Y^3(e^{-c\sqrt{\log Y}}+\rho^{1/21})\right).
$$
Thus the normalized critical singular-value moment is
$(C\delta^{3/2}/3)\log n+O(1)$. Each signed list has half the
leading coefficient and the same order of remainder.
### A uniform, elementary estimate for the ideal count

The squarefree labels are the positive squarefree integers $d$. For a squarefree integer $a$ let
$g(a)=\prod_{p\mid a}(1-p^{-2})^{-1/2}$, so $1\le g(a)\le\delta^{-1/2}$. Write $D=\prod_{p\le P}p$ and
$$
 Q_P(y)=\sum_{d\ {\rm squarefree}}{\bf1}_{d\le y g(\gcd(d,D))}.
$$
For squarefree $m$ put $H_m(z)=\#\{1\le d\le z:\ m\mid d,\ d\ {\rm squarefree}\}$.
Expanding $\mu^2$ gives
$$
 H_m(z)=\sum_{k\le\sqrt z}\mu(k)\left\lfloor\frac{z}{[m,k^2]}\right\rfloor
 =z d_m+O(\sqrt z),\qquad d_m=\delta\prod_{p\mid m}(p+1)^{-1}
$$
uniformly for $z\ge1$. Indeed the floor errors sum to at most $\sqrt z$, the tail costs at most $z\sum_{k>\sqrt z}k^{-2}$, and the Euler factor at $p\mid m$ changes from $1-p^{-2}$ to $1/p-1/p^2$. We also have $H_m(z)\le z/m$ and $d_m\le1/m$.

Inclusion-exclusion for the exact set of primes up to $P$ gives
$$
 Q_P(y)=\sum_{m\mid D}\sum_{a\mid m}
   \mu(m/a)H_m(y g(a)).
$$
Set $R=y^{1/4}$. Replacing $H_m$ by its main term for $m\le R$ costs $O(\sqrt y R\log(2R))$ since $\sum_{m\le R}2^{\omega(m)}\le\sum_{m\le R}\tau(m)=O(R\log(2R))$. For $m>R$, the combined cost of both terms is
$$
 \ll y\sum_{m\mid D,\ m>R}\frac{2^{\omega(m)}}m
 \le y R^{-1/\log P}\prod_{p\le P}(1+2p^{-1+1/\log P})
 \le y\exp\left(-\frac{\log y}{4\log P}+2e\log P\right).
$$
The last estimate uses $p^{1/\log P}\le e$ and $\sum_{2\le k\le P}1/k\le\log P$.
Take $P=\exp(\sqrt{\log y}/10)$. The replacement therefore costs $O(y e^{-c\sqrt{\log y}})$, and its main term is
$$
 y\delta\prod_{p\le P}\frac{p}{p+1}
   \left(1+\frac1{\sqrt{p^2-1}}\right).
$$
Including the local factors of $\delta$ shows that the coefficient here is $C+O(1/P)$.
The omitted factors in $g(d)$ change $g(\gcd(d,D))$ by a relative $O(1/P)$ uniformly in $d$. Squeeze the true count between $Q_P(y)$ and $Q_P((1+O(1/P))y)$ with the very same $P$ in both. The preceding estimates hold for this enlarged argument as well because the argument is comparable to $y$ and $P$ was fixed from $y$. This proves $Q(y)=Cy+O(y e^{-c\sqrt{\log y}})$, e.g. with $c=1/20$. Partial summation gives
$\sum_{L_d\le y}L_d^2=(C/3)y^3+O(y^3e^{-c'\sqrt{\log y}})$, including for strict inequality by comparison with $y-1$ and $y$. Split the integral at $\sqrt y$ to take any $0<c'<c/\sqrt2$.

### Uniform comparison rather than a sequence of fixed choices

First restrict $Y^3/n=\rho$ to $(0,\rho_0]$ and $Y\ge2$. Set
$$
 K=\left\lceil\rho^{-1/7}\right\rceil,\qquad X=\lfloor K Y\rfloor,\qquad
 \eta=\rho^{1/21}.
$$
Then $KY/2\le X\le KY\le 2\rho^{-1/7}Y$. Hence $m\le X^3\le 8n\rho^{4/7}<n$ once $\rho_0$ is small enough. Also $\eta<1/4$ and $16/(\delta K)<1/4$ after shrinking $\rho_0$. All constants in the rank bounds are absolute, as they come directly from the squarefree tail and grid inequalities. The relative count penalty is
$$
 \frac R{Y^3}\ll\frac{K^6 \rho+1/K}{\eta^2}
 =O(\rho^{1/21}).
$$
Here $R$ denotes the exceptional rank in the main proof, distinct from the preceding arithmetic cutoff. The two perturbed thresholds for the ideal lists move by at most a relative $O(\eta+1/K)=O(\rho^{1/21})$, as $2d/(\delta X)\le16/(\delta K)$ for $d\le4Y$. The inequalities $\zeta(2)/16<\delta/2$ and $\delta/L_d^2\le1/d^2$ exclude all $d>4Y$ for both thresholds and for their ideal comparisons, respectively. For instance choose $\rho_0$ small enough so the ideal threshold adjustments stay strictly between $\tau/3$ and $3\tau$. No fixed-$K$ or fixed-$\eta$ little-oh estimate is used here. Applying the preceding count at the perturbed radii proves the claim.

### Inversion and summation

Write $B=C/6$ for either sign or $B=C/3$ for singular values. Let $z=(j/B)^{1/3}$. Uniformly on $z/2\le Y\le2z$ the relative counting error is at most
$$
 E=L\left(e^{-c''\sqrt{\log j}}+(j/n)^{1/21}\right)
$$
for one absolute $L$ and sufficiently small $c''>0$, provided $j$ is large and $8j/(Bn)\le\rho_0$. Choose a fixed large $j_0$ and a fixed small $r_0$ guaranteeing $E<1/8$ for $j_0\le j\le r_0 n$ and the previous conditions. Evaluate the strict counting function at radii $(1-2E)z,(1+2E)z$ in this order. Since $(1-2E)^3(1+E)<1<(1+2E)^3(1-E)$, the counts are respectively below $j$ and above $j$. This also proves existence of the signed entry. Hence its magnitude, or the singular value, raised to $3/2$, is
$$
 \frac{\delta^{3/2}B}{j}(1+O(E)).
$$
The error contributes only $O(1)$ after summing, by the integral test with variable $u=\log j$ for the first part, and by $n^{-1/21}\sum_{j\le n}j^{1/21-1}=O(1)$ for the second. For $j<j_0$ the matrix has Frobenius norm at most one. For $j>r_0n$ the earlier rank envelope bounds the sum by $O(1+\log(1/r_0))$. Both bounds are absolute after fixing the endpoints once. The result for $M_n$ uses $s_j(M_n)^{3/2}=n^{3/2}s_j(A)^{3/2}$. A bound on the remainder does not assert convergence of that remainder.

The ideal count and inversion are written arguments. The finite Parseval
bound used in the comparison is checked in [GridEnergy](GridEnergy.lean).
Codex contributors developed and independently checked the quantitative
refinement. Original contributions are available under
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
