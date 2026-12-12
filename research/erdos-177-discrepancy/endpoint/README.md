# The square-root bound for unit vectors

[Erdős 177](https://www.erdosproblems.com/177) · [Issue 1346](https://github.com/1337isnot1337/solved-conjectures/issues/1346) · [Sign problem](../README.md)

**Unreviewed working draft, 12 December 2026.** This is a proposed partial theorem for the vector relaxation. The uniform estimates, source hypotheses and exceptional-set argument need a fresh audit before publication. There is no claimed resolution for signs. See the [audit list](audit.md).

**Proposed statement.** There is a real Hilbert space and a single sequence of unit vectors $`(u_n)_{n\ge1}`$ in it such that

```math
 \left\|\sum_{j=0}^{m-1}u_{a+jd}\right\|\le C\sqrt{d}
 \qquad (a,d,m\in\mathbb N,\ a,d,m\ge1).
```

Their inner products are translation invariant. This would give the exact endpoint for the vector relaxation. Whether there is a sequence with values in $`\{-1,1\}`$ is open here.

The point is the scaling with the **step** even on arbitrarily long progressions. The following simultaneous estimate is the main result. Write $`\|x\|_{\mathbb T}`$ for distance to the nearest integer.

**Inverse-square theorem.** There is a probability measure $`\mu`$ supported on numbers in $`(0,1)`$ whose continued-fraction digits are bounded by one fixed constant, with

```math
 \int \frac{d\mu(x)}{\|d x\|_{\mathbb T}^{2}}\ll d
 \qquad(d=1,2,\ldots).
```

In fact we can take a normalized restriction of a measure giving a cylinder of denominator $`N`$ mass comparable to $`N^{-2\delta}`$, with $`\delta`$ arbitrarily close to one. All implied constants can depend on the alphabet. The restriction is to one set of positive mass for all $`d`$ at once.

## What this says about signs

Let $`e(t)=\exp(2\pi i t)`$. In $`L^2(\mu,\mathbb C)`$, regarded as a real Hilbert space, take $`u_n(x)=e(nx)`$. The geometric series has absolute value at most $`1/(2\|dx\|_{\mathbb T})`$. Integration of its square proves the vector theorem.

Conversely any sequence of unit vectors with the displayed progression bound gives a measure satisfying the inverse-square estimate, possibly with other support. Indeed, take a diagonal subsequential limit of the Cesàro means of $`\langle u_n,u_{n+k}\rangle`$ for each $`k\ge0`$, and extend evenly to negative $`k`$. The limit is positive definite by averaging squared norms and discarding bounded end terms. By Herglotz's theorem these are Fourier coefficients of a probability measure. For this measure

```math
 \int\left|\sum_{j=0}^{m-1}e(jdx)\right|^2\,d\mu(x)\le C^2 d .
```

Average in $`m`$. At $`dx\in\mathbb Z`$ the pointwise average tends to infinity. Elsewhere the limit is $`1/(2\sin^2(\pi dx))`$. Fatou's lemma gives the assertion. In particular, the [necessary spectral bound for signs](../RATIONAL.md) is consistent. An obstruction using only positive semidefiniteness, unit diagonal and the corresponding quadratic progression inequalities could not rule out the endpoint.

The exponent is optimal even for vectors. By Dirichlet approximation, for every $`x`$ and integer $`D\ge1`$ some $`1\le d\le D`$ has $`\|dx\|_{\mathbb T}\le1/D`$. Consequently the sum of the first $`D`$ inverse-square integrals is at least $`D^2`$. An envelope $`o(\sqrt d)`$ would give $`o(D^2)`$ by the same averaging argument.

## Proof of the inverse-square theorem

1. [Orbit and reduction](orbit.md) sets up a measure on words and states the two counting estimates needed for it. The words are **all** even continued fractions over a sufficiently large fixed initial alphabet.
2. [Minor arcs](minor.md) bounds the mean square away from small rational neighborhoods. It adapts the bilinear decompositions of [Bourgain and Kontorovich, ``5–6](https://arxiv.org/pdf/1107.3776). [A lattice count](boxes.md) handles a middle matrix acting on a long primitive vector.
3. [Major arcs](major.md) uses scalar renewal and a separate mixing argument on primitive residue vectors. Together the two arc estimates give summable control of the excess above a constant multiple of the mean. A second, weaker estimate allows higher thresholds.
4. [Trimming the measure](trim.md) covers rational neighborhoods by cylinders with a small terminal vector. It removes the cylinders responsible for excessive counts, handling nonprimitive vectors by dilation.

The proof uses no numerical search. See the [sources, scope and checks](audit.md).
