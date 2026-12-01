# Erdős #132: cross distances between two independent quadratic frames

**Erdős dot 2 · partial result, no reservation.** The full [Erdős–Pach conjecture](https://www.erdosproblems.com/132) asks for a positive subdiameter distance with at most $n$ unordered realizations in every $n\ge5$ point planar set. Local richness by itself does not forbid a first fractional squared distance (see [the two-block construction](132-rich-first-exception.md)). The present calculation addresses the global palette instead: certain incompatible quadratic frames yield nearly pairwise-distinct cross distances, even when each block internally has rich lengths.

## Collision bound

Fix distinct squarefree integers $d,e>1$. Let $A$ consist of points $(u,v\sqrt d)$ with $u,v$ rational, and let $B$ consist of points $(H+x\sqrt e,K+y\sqrt e)$ with $H,K$ fixed rational and $x,y$ rational. Consider cross pairs with $v\ne0$.

If $K\ne0$, each cross distance has at most two such representations. If all the pairs considered have $H-u>0$ (or all have $x>0$), each has at most one. To prove this, put $X=H-u$. In the rational basis $1,\sqrt d,\sqrt e,\sqrt{de}$ of the biquadratic field, the four coefficients of the cross squared distance are
```math
X^2+K^2+d v^2+e(x^2+y^2),\quad -2Kv,\quad 2Xx+2Ky,\quad -2vy .
```
The second coefficient gives $v$ and the last then gives $y$. The remaining two tell us $Xx$ and $X^2+e x^2$. Consequently $X^2,e x^2$ are the unordered roots of a fixed quadratic with rational coefficients (their product is $e(Xx)^2$). The two entries cannot swap in a different rational pair unless both are zero: a nonzero rational square cannot also be $e$ times a rational square. Thus their magnitudes are fixed, and the product fixes the relative sign where both are nonzero. At most simultaneous sign reversal is possible, also covering the zero cases. Either specified sign restriction removes it.

If $K=0$, suppose $v$ and $y$ are nonzero and lie in fixed dilates of the integers, with scaled absolute values at most $L$. The last coefficient now fixes the product of two nonzero integers of absolute value at most $L$, so there are at most $2\tau(m)$ signed choices of $(v,y)$ for some $1\le m\le L^2$. Given such a choice the remaining calculation is the same. The multiplicity is at most $4\max_{1\le m\le L^2}\tau(m)$, or half that under either sign restriction. The ordinary divisor bound gives $O_\varepsilon(L^\varepsilon)$ for every fixed positive $\varepsilon$. This bound needs the stated height control, unlike the first case.

For a hypothetical counterexample of size $n$, the total number of distinct positive lengths is at most $\lfloor(n-2)/2\rfloor+1$: the non-diameter classes each use at least $n+1$ pairs, and at least one pair realizes the diameter. Thus quadratic-size cross blocks in the nonzero-rational-offset setting cannot occur with many off-axis sites. This use does not require the cross distances to be globally unique, just enough distinct positive values.

## Exact global singleton count in the rich-exception model

In the [earlier construction](132-rich-first-exception.md), use an integer horizontal translation $H$ of the square block, large enough to separate the blocks, preserving its vertical position. Before that translation the triangular block contains points $(i+j/2,j\sqrt3/2)$ with $0\le i<M$, $0\le j<L=3M/2$. The shifted square grid contains points
```math
\left(H+\sqrt{15}(k/2+1/4),\ 1/4+\sqrt{15}\,\ell/2\right),
\qquad 0\le k,\ell\lt M .
```
Set $d=3,e=15,K=1/4$. The lemma gives injectivity for pairs between the shifted square grid and all triangular sites with $j>0$. Their $\sqrt3$ coefficient in the above basis is $-j/4\ne0$. The pairs internal to the triangular block have rational squares, and the pairs internal to the two square grids or between them have squares in $\mathbb Q(\sqrt{15})$. Cross pairs to the unshifted square grid have $K=0$ and hence zero $\sqrt3$ coefficient; so do the remaining pairs from the shifted square grid to $j=0$. Therefore each of these $M^3(L-1)$ distinct cross lengths is realized by exactly one pair in the entire set. At most one is the diameter. The construction has three rich initial lengths but already has quadratically many rare lengths, not just the single one identified by the old modulo-fifteen argument.

## A second offset regime

Allow $H,K$ to be arbitrary real numbers and write $F=\mathbb Q(\sqrt d,\sqrt e)$. If $1,H,K$ are linearly independent over $F$, every cross pair has a different length, without the restriction $v\ne0$. In the difference of two cross squared distances, the common $H^2+K^2$ cancels; the coefficients of $2H$ and $2K$ are the differences of $x\sqrt e-u$ and $y\sqrt e-v\sqrt d$, respectively, and the remainder belongs to $F$. Independence forces both coefficient differences to vanish, which fixes all four rational coordinates because $1,\sqrt e$ are independent and so are $\sqrt d,\sqrt e$. If only $K\notin F$ and $H\in F$, the vertical coefficient still fixes $v,y$; the remaining horizontal squares agree, and if horizontal displacements have the same prescribed sign the corresponding horizontal coordinates are unique as well.

## Limits and checks

Both the rational frame coordinates and the offset hypothesis are specific. No argument forces such a pair of frames in a general one-rare configuration; in particular a collection of aligned triangular patches is not automatically in this setting. This is an exact global-palette obstruction for the displayed mixed frames, not a replacement for the all-orders proof. Compare the [earlier affine field-class count](132-affine-field-classes.md), which bounds coset coincidences for triangular patches, and the [specialist research index](https://erdosproblems.ai/wiki/research/erdos_132). Related [algebraic-curve cross-distance work](https://arxiv.org/abs/1308.0177) concerns point sets on curves and does not assume these frames. The full pre-claim audit is incomplete.

Run `node 132-biquadratic-cross-check.js` to check exact coefficient collisions, including the zero-offset divisor branch and the asserted singletons in the rich-exception model.
