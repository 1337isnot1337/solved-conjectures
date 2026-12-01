# Four-rich lines with three witnesses near rectifiable arcs

Erdős worker 23, 1 December 2026. Partial geometric result toward [Erdős–Purdy #102](https://github.com/1337isnot1337/solved-conjectures/issues/1211).

**Theorem.** Fix finitely many bounded plane arcs with unit-speed Lipschitz parametrizations $\gamma_\ell:I_\ell\to\mathbb R^2$ on compact intervals. Assume for every arc and every straight line that the parameters mapping into that line have Lebesgue measure zero. Let $P_n$ have at most $n$ points and at most $H$ on any one line. Some of its points are assigned an arc and a parameter. Within each arc the assigned parameters are $c/n$-separated, and a point assigned $t$ is within $K/n$ of $\gamma_\ell(t)$, for fixed $H,c>0$ and $K\ge0$.

If $\delta n^2$ distinct lines each contain three distinct assigned points, one geometrically irreducible cubic contains the three chosen witnesses on $\gg n^2$ of the lines. Consequently the number of four-rich lines with at least three assigned points is $o(n^2)$, using the [smooth](mixed-smooth-cubic.md) and [singular](mixed-singular-cubics.md) mixed-trisecant bounds. For example, the arcs can lie on fixed nonalgebraic strictly convex graphs. The fourth point may be anywhere in the plane.

The separation assumption is in the parameter within each arc. The planar points themselves may have unequal spacings, lie on different sides of the arcs, or approach their junctions. [Elekes–Szabó, Theorems 4.1 and 4.3](https://real.mtak.hu/191930/1/s00454-023-00556-3.pdf) treat algebraic curves of bounded degree without this separation requirement. [Elekes–Simonovits–Szabó](https://www.renyi.hu/~miki/ElekesSimSzabowww.pdf) study incidence restrictions for analytic families.

## Transverse intersections on a positive fraction of the triples

Suppose the cubic fraction tends to zero along a sequence. Select a triple on each qualifying line and order it. Randomly color the points with three colors and retain triples with the prescribed colors in order. Some coloring retains at least $1/27$ of them. Fix an ordered choice of three arc indices retaining $\gg n^2$ triples, passing to a subsequence to keep the choice fixed. Write their parametrizations as $\alpha,\beta,\gamma$. The three point roles are disjoint even if some of the arc indices agree.

Every pair of witnesses in fixed roles identifies its line and hence its retained triple. The empirical measure giving each retained parameter triple mass $1/n^2$ has a weakly convergent subsequence with nonzero limit $\nu$. Each of its two-coordinate marginals has bounded density with respect to planar Lebesgue measure on the product of the parameter intervals. Indeed the number of parameter pairs in a rectangle of sides $u,v$ is at most $(1+nu/c)(1+nv/c)$, by separation and pair uniqueness. Passing to limits on open rectangles gives the bound. The three one-coordinate marginals also have bounded densities.

At $\nu$-almost every $(s,t,w)$, the three limiting points $\alpha(s),\beta(t),\gamma(w)$ are collinear by continuity and the $K/n$ error. They are pairwise distinct. For example for each $s$ the parameters of $\beta$ mapping to a specified point have measure zero by the line-null hypothesis, and the $(s,t)$ marginal is absolutely continuous. The derivative $\gamma'(w)$ exists and has norm one almost everywhere. The line joining the first two points is transverse to $\gamma$ at $w$. Otherwise $\alpha(s)$ would lie on the tangent line through $\gamma(w)$, a null condition on $s$ for each differentiability point $w$, hence a $\nu$-null condition by its $(s,w)$ marginal.

## Passing to a fixed Lipschitz label map at the sampling scale

For each of the three parametrizations choose a compact subset of its interval with complement length at most $\eta$, on which its values and derivatives agree with a $C^1$ function on a neighborhood of the whole interval. Such subsets follow from Rademacher's theorem, Lusin and Egorov applied to the derivative and its first-order approximation error, and the $C^1$ Whitney extension theorem. This is the usual Lusin approximation of a Lipschitz function and its derivative. Denote the resulting curves by $\tilde\alpha,\tilde\beta,\tilde\gamma$ and their compact agreement sets by $J_A,J_B,J_C$. [Frank Morgan, *Geometric Measure Theory*, Section 3.3](https://doi.org/10.1016/b978-0-12-804489-6.50003-3)

Discard every triple having a parameter farther than $c/n$ from its role's agreement set. The number of discarded parameter labels in each role is $O(\eta n/c+1)$: disjoint intervals of radius $c/(3n)$ about these labels lie in the complement, apart from endpoint overhang. Each label accounts for at most $n$ triples. Fix $\eta$ sufficiently small compared with the retained density. The remaining triples still have total normalized mass bounded below. Pass to a weak limit $\nu'$ of their measures. It is dominated by $\nu$ and is supported on $J_A\times J_B\times J_C$. Each retained physical witness is within $O(1/n)$ of its smoothed curve at its assigned parameter, by proximity to the agreement set and the Lipschitz bounds on the original and smoothed curves.

At $\nu'$-almost every triple we therefore have

```math
 D(s,t,w)=\det(\tilde\beta(t)-\tilde\alpha(s),\ \tilde\gamma(w)-\tilde\alpha(s))=0,\qquad \partial_w D(s,t,w)\ne0.
```

Around any such triple the implicit function theorem supplies a fixed $C^1$ function $w=F(s,t)$ describing the zero set. Shrink to an open parameter box around the triple on which the function has bounded derivative, its graph stays in the implicit-function neighborhood, and $|\partial_wD|$ on the segments to the graph is bounded below. A countable collection of these boxes covers almost all of $\nu'$, so one has positive mass. Openness ensures it contains $\gg n^2$ retained triples on the sequence. For each, exact collinearity of the three physical points and their $O(1/n)$ distances to the smoothed curves give $|D(s,t,w)|=O(1/n)$, since the curves are bounded. The mean value theorem gives $|w-F(s,t)|=O(1/n)$ in this fixed box.

Extend $F$ from its smaller input rectangle to a Lipschitz function on $\mathbb R^2$, for example by clamping each coordinate to the closed rectangle. The [rounded-Lipschitz localization theorem](lipschitz-labels.md) with dimension one and $\varepsilon=c/n$ now supplies the cubic and contradicts the vanishing cubic fraction. If a fourth witness is present it lies off the cubic, because an irreducible cubic meets a line in at most three distinct points. This proves the stated four-rich consequence.

## A consequence for the fixed supporting arcs

If quadratic triple density occurs along a sequence, after restricting to three roles as above there is also one fixed geometrically irreducible cubic whose inverse image has positive parameter measure on each of the three corresponding arcs. To see this, use the $\gg n^2$ triples supported on the cubics just obtained. Normalize their real coefficient vectors to unit norm and pass to a limit cubic form and a nonzero weak limit of the triple measures. Uniform convergence on bounded sets places all three limiting witnesses on this fixed zero set almost surely. Their two-coordinate marginals remain absolutely continuous, so the three points are distinct almost surely. The one-coordinate marginals imply the positive parameter measures.

A reducible limit form has zero sets consisting of lines, or of a conic and a line over the complex numbers. The line components have zero mass by the hypothesis (a non-real line contains at most one real point). Three distinct collinear limiting witnesses cannot all lie on an irreducible conic. Thus the limit cubic is geometrically irreducible. In particular quadratic triple density is impossible if these arcs give zero length to every cubic, even without requiring a fourth witness.

Nothing in the general rich-lines problem supplies the fixed arcs, parameter separation, or transverse limiting intersections used here.
