# Erdős–Pach’s centred-circle distinct distances problem (Erdős #655)

**Status: partial, unresolved.** This note proves an exact structural lemma and two consequences. It does not prove the fixed gain over $`n/2`$ that the problem asks for. Tracking issue: [#1162](https://github.com/1337isnot1337/solved-conjectures/issues/1162).

## The problem

Call a finite set $`X\subset\mathbb R^2`$ *admissible* if no circle centred at a point of $`X`$ passes through three other points of $`X`$. [Erdős Problem 655](https://www.erdosproblems.com/655), due to Erdős and Pach, asks whether an admissible set of $`n`$ points determines at least $`(1+c)n/2`$ distinct distances for some fixed $`c>0`$. Hunter observed that the regular $`n`$-gon is admissible and has only $`\lfloor n/2\rfloor`$ distances, so the literal statement fails. The form that is still open adds general position, meaning no three points on a line and no four on a circle. It is the statement `erdos_655.variants.general_position` in [formal-conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/655.lean). Chojecki's [survey of the variants](https://www.ulam.ai/research/erdos655-overview.pdf) (22 April 2026) lists it as open, together with Erdős's 1988 pinned question under admissibility and no four concyclic points.

## Notation

Let $`X`$ be admissible with $`n\ge 2`$ points, let $`\Delta`$ be its set of distinct distances and $`D=\lvert\Delta\rvert`$. For $`x\in X`$ and $`\delta\in\Delta`$ let $`m_x(\delta)\in\{0,1,2\}`$ be the number of points of $`X`$ at distance $`\delta`$ from $`x`$, and put $`w_x(\delta)=2-m_x(\delta)`$. Since the $`m_x(\delta)`$ sum to $`n-1`$, the number

```math
q=\sum_{\delta\in\Delta}w_x(\delta)=2D-(n-1)
```

is the same for every $`x`$. Call $`q\ge 0`$ the *defect*; thus $`D=(n-1+q)/2`$, and the trivial bound $`D\ge (n-1)/2`$ is the statement $`q\ge 0`$. Let $`W_x`$ be the multiset of size $`q`$ that contains $`\delta^2`$ with multiplicity $`w_x(\delta)`$. These are the squared distances that $`x`$ fails to see twice.

## Results

**Proposition 1 (defect identity).** For every $`x\in X`$ and every real function $`\varphi`$,

```math
\sum_{y\in X\setminus\{x\}}\varphi\bigl(\lvert x-y\rvert^2\bigr)
=2\sum_{\delta\in\Delta}\varphi(\delta^2)-\sum_{t\in W_x}\varphi(t).
```

*Proof.* The left side is $`\sum_\delta m_x(\delta)\varphi(\delta^2)`$ and $`m_x=2-w_x`$. ∎

**Theorem 2 (zero defect forces a circle).** If $`q=0`$, then every point of $`X`$ lies on one circle centred at the centroid of $`X`$. Consequently an admissible set of $`n\ge 4`$ points with no four on a circle has $`q\ge 1`$, that is $`D\ge n/2`$, and $`D\ge (n+1)/2`$ when $`n`$ is odd.

*Proof.* Let $`c`$ be the centroid. For every point $`x`$ of the plane, $`\sum_{y\in X}\lvert x-y\rvert^2=n\lvert x-c\rvert^2+\sum_{y\in X}\lvert y-c\rvert^2`$. Proposition 1 with $`\varphi(t)=t`$ and $`q=0`$ says that the left side takes the same value $`2\sum_\delta\delta^2`$ at every $`x\in X`$. Hence $`\lvert x-c\rvert`$ is constant on $`X`$. ∎

**Proposition 3 (thin annulus).** In general, with $`p_1(x)=\sum_{t\in W_x}t`$ and $`R_0^2=\bigl(2\sum_\delta\delta^2-\sum_y\lvert y-c\rvert^2\bigr)/n`$,

```math
\lvert x-c\rvert^2=R_0^2-\frac{p_1(x)}{n},\qquad 0\le p_1(x)\le q\,\mathrm{diam}(X)^2 .
```

So $`X`$ lies in an annulus about its centroid whose squared radii vary by at most $`q\,\mathrm{diam}(X)^2/n`$. Points with the same value of $`p_1`$ are concyclic, so when no four points are concyclic each value of $`p_1`$ is taken at most three times.

**Theorem 4 (defect curve).** Let $`s_k=\sum_{\delta\in\Delta}\delta^{2k}`$ and define the polynomials

```math
\pi_k(x)=2s_k-\sum_{y\in X}\lvert x-y\rvert^{2k}\qquad(k\ge 1)
```

on $`\mathbb R^2`$. Let $`N_{q+1}`$ be the polynomial that expresses the elementary symmetric function $`e_{q+1}`$ through the power sums $`p_1,\dots,p_{q+1}`$ (Newton's identities), and put $`\Phi(x)=N_{q+1}\bigl(\pi_1(x),\dots,\pi_{q+1}(x)\bigr)`$. Then:

1. $`\Phi`$ vanishes at every point of $`X`$.
2. $`\Phi`$ has degree exactly $`2q+2`$, and its top-degree form is $`(-1)^{q+1}\binom{n+q}{q+1}\lvert x\rvert^{2q+2}`$.
3. The real curve $`\Phi=0`$ contains no line, and at most $`q+1`$ circles.

*Proof.* (1) For $`x\in X`$, Proposition 1 with $`\varphi(t)=t^k`$ gives $`\pi_k(x)=\sum_{t\in W_x}t^k`$, the $`k`$-th power sum of a multiset of exactly $`q`$ numbers. Every elementary symmetric function of index larger than $`q`$ vanishes on such a multiset, so $`\Phi(x)=e_{q+1}(W_x)=0`$.

(2) $`N_{q+1}`$ is isobaric of weight $`q+1`$ when $`p_k`$ has weight $`k`$, and $`\pi_k`$ has degree $`2k`$ with top form $`-n\lvert x\rvert^{2k}`$. Hence $`\Phi`$ has degree at most $`2q+2`$ and its top form is $`N_{q+1}`$ evaluated at $`p_k=-n\lvert x\rvert^{2k}`$. From the generating identity $`\sum_j e_jz^j=\exp\bigl(\sum_{k\ge1}(-1)^{k-1}p_kz^k/k\bigr)`$, these power sums give $`\sum_je_jz^j=(1+\lvert x\rvert^2z)^{-n}`$, whose coefficient of $`z^{q+1}`$ is $`\binom{-n}{q+1}\lvert x\rvert^{2q+2}`$, which is nonzero.

(3) A real line or circle in the zero set gives a real factor of $`\Phi`$ whose top form divides $`\lvert x\rvert^{2q+2}=(x_1^2+x_2^2)^{q+1}`$. A real linear form does not divide it, and each circle uses one factor $`x_1^2+x_2^2`$. ∎

For $`q=0`$ the curve is the circle of Theorem 2. For the regular hexagon with unit circumradius, $`q=1`$ and $`\Phi=21\lvert x\rvert^4-48\lvert x\rvert^2+27`$.

**Corollary 5 (the gain is unbounded; depends on a cited theorem).** Pach and de Zeeuw, *Distinct distances on algebraic curves in the plane* (Combin. Probab. Comput. 2017), prove that $`m`$ points on a plane algebraic curve of degree $`d`$ containing no line and no circle determine at least $`c_dm^{4/3}`$ distinct distances. Granting that statement, for every $`q`$ there is $`n_0(q)`$ such that no admissible set of $`n\ge n_0(q)`$ points with no four on a circle has defect $`q`$. Equivalently $`D-n/2\to\infty`$ along such sets. The hypothesis that no three points are collinear is not used.

*Proof.* By Theorem 4 the set lies on a curve of degree $`2q+2`$ with no line. Its circle components carry at most $`3(q+1)`$ points, because no four points are concyclic. The other $`n-3(q+1)`$ points lie on a curve of degree at most $`2q+2`$ with no line or circle and determine at most $`D=(n-1+q)/2`$ distances, which is below $`c_{2q+2}\bigl(n-3q-3\bigr)^{4/3}`$ once $`n`$ is large. ∎

I quoted the Pach–de Zeeuw theorem from memory. Its exact hypotheses (reducible curves, real versus complex components) and the dependence of $`c_d`$ on $`d`$ still need to be checked against the paper before Corollary 5 is relied on. Any polynomial dependence on $`d`$ would turn the corollary into a gain of a fixed power of $`n`$.

## What is not proved

The problem asks for a gain linear in $`n`$, that is, a contradiction from $`q\le cn`$. The defect curve cannot give this by itself: $`n`$ points always lie on some curve of degree about $`\sqrt{2n}`$, so Theorem 4 carries no information once $`q`$ exceeds roughly $`\sqrt{n/2}`$.

Observations that constrain any proof or counterexample:

- The odd regular polygon satisfies every consequence above that survives small perturbation: the thin annulus, equal numbers of points in every ball up to $`q`$ (Proposition 1 with an indicator function), and the fact that two points share at most one equidistant pair. Only exact coincidences separate it from general position, so a soft limiting argument in the style of this repository's [Problem 654 proof](../../results/erdos-general-position-pinned-distances/PROOF.md) cannot finish alone. Its limit object here is the uniform measure on a circle, or a finitely supported measure on a circle, and both are consistent.
- For a point $`x`$ and a pair $`y,y'`$ equidistant from it, $`x\cdot(y-y')=\bigl(p_1(y')-p_1(y)\bigr)/(2n)`$ with the centroid at the origin. With no three collinear and no four concyclic, at most one equidistant pair of each point has $`\lvert y-c\rvert=\lvert y'-c\rvert`$, since two such pairs would share a perpendicular bisector.
- Writing a near-extremal set as a perturbed regular polygon and linearising the equal-distance conditions leaves only similarities as solutions, which suggests the linear gain is true. The integer index shifts in the pairing are the obstacle to making this rigorous.
- When $`q=1`$ the points fall into $`n/2`$ pairs, one pair for each distance $`\delta`$, on the concentric circles $`\lvert x-c\rvert^2=R_0^2-\delta^2/n`$, and all lie on a quartic.

## Checks

[`check_defect_curve.py`](check_defect_curve.py) verifies Theorem 4 in exact arithmetic: vanishing on $`X`$ for twelve random rational sets symmetric in a line, and the degree, top form and vanishing for the fully expanded $`\Phi`$ of the square, the regular hexagon, an equilateral triangle, an isosceles triangle and a kite. Run on 2026-11-28 with Python 3.14 and sympy 1.14: all 17 cases passed. The script does not test Corollary 5.

## Prior work and limits of the search

The regular-polygon example is Hunter's (problem page). The taxonomy of variants and the sources in Erdős's 1987 and 1988 papers are from Chojecki's note. I did not find the centroid argument or the defect curve in those sources, but the literature search for this note was cut short: the forum thread, the problem page and Chojecki's note were read, and no search of arXiv, Zenodo or GitHub for a later resolution was completed. Treat novelty as unverified.
