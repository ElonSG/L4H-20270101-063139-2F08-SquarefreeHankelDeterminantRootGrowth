# A signed lower bound for primitive squarefree Fourier coefficients

For the Möbius cutoff at $X$ and a primitive frequency with denominator $d^2$, put $L=\lfloor X/d\rfloor$. Let $c_{d,X}$ be its coefficient. If $d$ is squarefree and $1\le d\le X$, then

$$
\mu(d)c_{d,X}\ge
\frac{1}{d^2}\left(\frac13+\frac{1}{L+\tfrac12}\right)>0.
$$

In particular the coefficient has the sign of $\mu(d)$ and its magnitude obeys the same lower bound. Wang Huan and collaborators' published $1/(4d^2)$ estimate supplies this coefficient's role in the lower singular-value argument. The signed bound sharpens that ingredient. Sun's determinant-root limit remains open. [Published spectral bounds](https://github.com/wanghuan-520/L4H-20270101-063139-2F08-SquarefreeHankelDeterminantRootGrowth/blob/9dd2bcdb51767986f77d249d72b441819ed8ad6e/docs/research/squarefree-hankel-spectral-bounds/spectral-bounds.md#L48-L58) · [Sun's original question](https://github.com/oeis/oeisdata/blob/9b59c758280f870fb681f548fc4827e5ee2fc91c/seq/A228/A228549.seq#L5-L8)

For a reduced frequency $h/d^2$, the $e$-th grid contributes $\mu(e)/e^2$ exactly when $d^2\mid e^2$. Equivalently, $d\mid e$. Substituting $e=db$ gives

$$
c_{d,X}=\sum_{\substack{1\le e\le X\\d^2\mid e^2}}\frac{\mu(e)}{e^2}
=\frac{1}{d^2}\sum_{b=1}^{L}\frac{\mu(db)}{b^2}.
$$

After multiplying by $\mu(d)$, the first summand of the normalized sum is one because $d$ is squarefree. Each later summand is at least $-1/b^2$. For $b\ge2$,

$$
\frac1{b^2}\le
\frac1{b-\tfrac12}-\frac1{b+\tfrac12}.
$$

Summing from $2$ to $L$ gives at most $2/3-1/(L+\tfrac12)$ for the magnitude of the negative terms. The same formula gives zero for the empty sum when $L=1$. Subtracting gives the signed bound.

## Replay

<code>PrimitiveCoefficient.lean</code> proves the reciprocal-square estimate, the signed and absolute bounds, and the exact change of variables in the original finite sum. It was compiled using Lean 4.35.0 and Mathlib revision <code>56a005855ea17e0b0958f73ec801ae140b0a1679</code> with <code>--trust=0 -DwarningAsError=true</code>. The emitted module passed <code>leanchecker -v PrimitiveCoefficient</code>. The declarations use <code>propext</code>, <code>Classical.choice</code>, and <code>Quot.sound</code>.

<code>coefficient-replay.rs</code> tests the original divisibility sum with exact arithmetic. For $(d,X)=(2,2),(5,10),(6,18)$ it gives $-1/4,-3/100,1/36$ respectively. The endpoint $(5,4)$ has an empty sum and falls outside $d\le X$.

Original proof text and code in this directory are licensed under CC BY 4.0. Sun formulated the question. Wang Huan and collaborators supplied the original coefficient bound in this topic's spectral argument. Codex independently derived and verified the refinement. [License](https://creativecommons.org/licenses/by/4.0/) · [Topic discussion](https://github.com/lean4human/L4H-20270101-063139-2F08-SquarefreeHankelDeterminantRootGrowth/issues/2)
