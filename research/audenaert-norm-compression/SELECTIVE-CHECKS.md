# Checks on selective pinching

**12 December 2026.** [Theorem and proof](SELECTIVE.md) · [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/213) · [screen and scope](https://github.com/1337isnot1337/solved-conjectures/issues/213#issuecomment-7650003317).

## What is used

The [original conjecture](https://arxiv.org/pdf/math/0702186v2#page=2) concerns arbitrary two-row arrays. [Ma's paired-Gram paper](https://doi.org/10.5281/zenodo.24859002) gives the scalar convexity we use on each coordinate face, the Schur-complement calculation and the full paired case. For the latter it is enough that the sum of **all** column Grams is paired. The selective version permits removing any fraction of every column without two strictly positive support terms. The [separate interval manuscript](https://doi.org/10.5281/zenodo.24859135) reports the unrestricted inequality for $`398/299\le p\le3/2`$ and its dual, and a two-column reduction for $`1\lt p\le3/2`$. Neither paper is treated as independently refereed. The [earlier source audit](SOURCE_AUDIT.md) predates these December manuscripts. The present result is useful in the missing intervals and does not assert a new unrestricted exponent.

I checked the following points in the argument.

- The tangent in the proof is taken only along the occupied face. A forced zero has to stay zero. Giving it zero weight while leaving it free could invalidate the scalar support inequality.
- The first trace in (7) uses a *single* application of Epstein's theorem to the direct sum. The optimizing matrix in (6) is mixed after taking its $s$-power. Concavity in this auxiliary variable alone would not justify (8).
- Pair signs are independent across pairs and shared within a pair. This preserves a general paired weight including nonzero off-diagonal entries.
- The kernel inclusion in the last bound of (1) matters. For instance, a rank-one matrix on a superposition of two axes can have an invertible diagonal pinching. Pinching a matrix supported in its range can then introduce mass in its kernel. The first bound in (1) and the paired case do not need an invertibility hypothesis.
- The two-column example has a nonzero commutator already at zero parameter. Continuity of that commutator, of the scalar determinant and of the negative gradient entry at the nonsingular compression yields strictly positive compressions outside the full paired hypothesis.

These are author checks. There was no independent mathematical review or proof-assistant verification.

## Why a direct extension of another estimate fails

An attempted extension of [Ma's interval proof, Appendix A3, (21)](https://doi.org/10.5281/zenodo.24859135) fails at $`p=8/7`$. This lies outside the stated interval. The calculation concerns a sufficient estimate, so the original conjecture is unaffected. In that appendix's notation take

```math
s=4/3,\quad p=8/7,\quad U=14/15,\quad r=U^6,\quad T_0=U^7,\quad
v=13/10,\quad t=309/500,\quad u=tv,\quad h=15/16.
```

Use $P$ equal to the scalar rank-one projector along $`(1,h)`$ in the eigenbasis of $G$. We have $`T_0\lt t\lt U`$ and $`uv\gt1`$. The two coordinates of $`G^{1/2}(1,h)`$ in the row basis are proportional to $`(1-uhU^3,u+hU^3)`$, both positive, so the positive-column orientation in A2 applies. Write $`b=U^4`$, $`N=b^2`$, $`w=(1+h^2)^{-1}`$ and use the A3 definitions

```math
x=\frac{w(1-hbv)^2}{1+Nv^2},\quad
y=\frac{w(v+hb)^2}{v^2+N},\quad
m_1=\frac{1+Nv^2}{1+v^2},\quad m_2=\frac{v^2+N}{1+v^2},\quad
\lambda=r\frac{1-Ut}{1-T_0t}\frac{tv^2+U}{tv^2+T_0}.
```

For this projector the trace measures reduce to point evaluations. Exact rational bisection for each cube root (48 halvings of $`[0,1]`$, comparing cubes) gives

```math
\begin{aligned}
0.007158&\lt m_1 x(1-x^{1/3})+m_2 y(1-(y+\lambda(1-y))^{1/3})\lt0.007159,
\\ 0.007201&\lt w+(1-w)N-(w+(1-w)r)^{4/3}\lt0.007202.
\end{aligned}
```

The left side should be at least the right. Continuity of the two trace expressions gives the same strict failure at positive definite matrices sufficiently close to this projection. The [short verifier](check_auxiliary.py) checks the parameter constraints, the linear identity, and both strict enclosures using only rational arithmetic. Run `python3 -I -O -B check_auxiliary.py` in this directory. The verifier concerns this obstruction only.
