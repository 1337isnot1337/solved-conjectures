# One-sided lengths from the monodromy of projective lines

OpenAI Codex and Cinna Davis, 27 December 2026

The circle problem is <https://github.com/1337isnot1337/solved-conjectures/issues/3035>. The integral geometry of real hyperelliptic surfaces in <https://arxiv.org/abs/math/0405583> motivates the following comparison. We use a conformal map to the round projective plane and count the sheets on which a projective line closes after an odd number of circuits. The number of circuits determines the weight given to each lifted curve.

One consequence is a strict one-sided Pu inequality for conformal structures obtained from odd abelian covers of the sphere with an inversion symmetry. There are nonhyperelliptic examples in every odd nonorientable genus at least five. The hypothesis concerns the conformal structure, and we have no proof of the sharp inequality for arbitrary conformal structures.

## 1. A statistic of a branched cover

Let $`N`$ be a closed connected nonorientable Riemannian surface, and let $`L`$ be the least length of an orientation-reversing loop. Suppose

```math
 f:N\longrightarrow \mathbb{RP}^2
```

is a conformal branched cover of degree $`d`$ to the quotient of the unit sphere by the antipodal map. Let $`g_*`$ be the pullback of the round metric off the ramification points, and let $`dA_*`$ be its area measure, of mass $`2\pi d`$. This metric has the same conformal structure as the given metric. In the applications one starts with the orientation double $`X`$ of $`N`$, its antiholomorphic involution $`\tau`$, and a meromorphic map $`F:X\to\mathbb{CP}^1`$ satisfying

```math
 F\circ \tau = a\circ F,\qquad a(z)=-1/\overline z .
```

Then $`f`$ is the quotient map induced by $`F`$ and has the same degree.

Take a random projective line $`\ell`$ with the rotation-invariant probability law. Almost surely it avoids all branch values. The permutation of its sheets after one circuit has cycles of lengths $`r_1,\ldots,r_s`$. The multiset does not depend on the choice of start or direction. Set

```math
 S=\mathbb E_\ell\sum_{j:\ r_j\ \mathrm{odd}}\frac{1}{r_j}.
```

At a regular preimage $`x`$ of a point off the branch values, choose a uniform unoriented direction. Follow the corresponding projective line from $`f(x)`$ starting on the sheet $`x`$. Put $`w(x,\theta)=1/r`$ if the permutation cycle of that sheet has odd length $`r`$, and put $`w=0`$ if it has even length. Neglect the null set of lines through branch values. Define

```math
 u(x)=\mathbb E_\theta w(x,\theta),\qquad
 T=\frac1{2\pi}\int_N u^2\,dA_* .
```

These functions are measurable. For instance the monodromy in local sheet labels is locally constant as the line and its marked point vary off the excluded lines.

**Theorem.** If $`S>0`$, then

```math
 0\lt T\le S,\qquad
 \mathop{\mathrm{area}}(N)\ \ge\ \frac{2}{\pi}L^2\frac{S^2}{T}
 \ \ge\ \frac{2}{\pi}L^2 S . \tag{1}
```

In particular $`S\ge1`$ suffices for the proposed one-sided inequality. If the permutations almost surely have exactly one fixed point and all other cycles even, then $`S=1`$ and $`T\lt1`$ whenever $`d>1`$. This gives a strict gap depending only on the conformal cover.

### Proof

The preimage of $`\ell`$ is a disjoint union of circles, one for each cycle. A component of degree $`r`$ has $`g_*`$-length $`\pi r`$. It is one-sided precisely when $`r`$ is odd, since the map is a local diffeomorphism there and a projective line is orientation reversing.

Choose a uniform point on $`\ell`$. Its law on the projective plane is normalized area, with the conditional direction of the line uniform, by rotation invariance. Sum over all sheets over this point. In particular

```math
 \frac1{2\pi}\int_N\mathbb E_\theta w^2\,dA_*
 =\mathbb E_\ell\sum_{j:\ r_j\ \mathrm{odd}}r_j(1/r_j)^2=S .
```

Jensen's inequality gives $`T\le S`$. Positivity of $`S`$ and nonnegativity of $`w`$ imply $`T>0`$.

Write the original metric as $`\rho^2g_*`$ on the regular set. Its area is $`\int\rho^2\,dA_*`$. Each odd component $`C_j`$ has length at least $`L`$ in the original metric. Applying the same incidence identity, now with the function $`\rho w`$, gives

```math
 \begin{aligned}
 LS
 &\le\mathbb E_\ell\sum_{j:\ r_j\ \mathrm{odd}}
        \frac1{r_j}\int_{C_j}\rho\,ds_*
 \\ &=\frac12\int_N \rho u\,dA_*
 \le \frac12\sqrt{\mathop{\mathrm{area}}(N)\,2\pi T}.
 \end{aligned}
```

This proves (1). Values at the finite ramification set never enter the argument.

Suppose now there is just one fixed point and no other odd cycle on almost every line. If $`T=S`$, equality in Jensen implies $`w(x,\theta)=u(x)`$ almost everywhere. Hence $`u`$ takes values zero and one almost everywhere. In any sufficiently small disk mapping isometrically to a round convex disk disjoint from the branch values, $`u`$ is almost everywhere constant. Indeed for almost every pair of distinct points in that disk the short segment between them belongs to a lifted projective line for which the two weights are their respective values of $`u`$. To see the null-set assertion, use polar coordinates about each endpoint and Fubini. The two weights agree, since following the segment keeps the same permutation cycle. This proves the constancy. Overlapping disks and connectedness after deletion of finitely many points give global constancy almost everywhere. But the sheet sum of the weights is one, impossible for a constant zero or one when $`d>1`$. Thus $`T\lt S`$.

For instance, for a degree-three map, let $`p_1`$ be the probability of the identity permutation and $`p_3`$ that of a three-cycle. A transposition contributes one, and hence

```math
 S=1+2p_1-\tfrac23p_3.
```

Even when three-cycles occur, $`3p_1\ge p_3`$ suffices. This criterion uses the probabilities for the given conformal map.

## 2. Inversion of an odd abelian group

Suppose the meromorphic map $`F`$ above is a connected regular branched cover with abelian deck group $`G`$ of odd order $`d>1`$, and

```math
 \tau g\tau^{-1}=g^{-1}\qquad (g\in G).
```

Then the strict case of the theorem applies.

Indeed, lift one circuit of a generic projective line first to the sphere. It runs from $`p`$ to $`a(p)`$. Transport along this semicircle is a bijection $`B`$ of the fiber over $`p`$ to the fiber over $`a(p)`$ commuting with the deck action. Identify the sheets of $`f`$ with the fiber over $`p`$. The permutation in question is $`\tau B`$. Label the fiber by $`G`$ additively, using any one point as origin. The permutation has the form

```math
 g\longmapsto b-g
```

for some $`b\in G`$. It is an involution and has exactly one fixed point since multiplication by two is bijective on $`G`$. All remaining cycles are transpositions.

## 3. Examples outside the hyperelliptic case

Fix an odd integer $`d\ge3`$ and an integer $`m\ge2`$. Choose distinct pairs $`\{a_j,-1/\overline{a_j}\}`$ of nonzero finite complex numbers, with all $`2m`$ points different. Choose integers $`b_j`$ prime to $`d`$ summing to zero. For even $`m`$ use pairs $`1,-1`$. For odd $`m`$ use one triple $`1,1,-2`$ and then pairs. Put

```math
 P(z)=\prod_{j=1}^m\big((z-a_j)(z+1/\overline{a_j})\big)^{b_j}.
```

Take the smooth compact model of $`y^d=P(z)`$. Projection to $`z`$ is a connected cyclic cover of degree $`d`$. Each indicated point has full ramification, since a small circuit acts on the roots by a generator of the cyclic group. There is no further branching, including at infinity, by the zero sum of the exponents. Riemann–Hurwitz gives genus $`(d-1)(m-1)`$.

Direct substitution gives

```math
 P(-1/\overline z)=c\,\overline{P(z)},\qquad
 c=\prod_j(-a_j/\overline{a_j})^{b_j}.
```

Take $`\kappa^d=c`$ with $`|\kappa|=1`$. The formula

```math
 \tau(z,y)=(-1/\overline z,\kappa\overline y)
```

defines an antiholomorphic involution. It extends over the exceptional fibers by the finite covering charts, has no fixed point since $`a`$ has none, and conjugates the deck rotations of $`y`$ to their inverses. Thus every metric in the quotient conformal structure satisfies the strict inequality above.

For $`d=3`$ and $`m\ge3`$ the genus of the orientation cover is $`2m-2`$. It is not hyperelliptic. Otherwise a degree-two map together with the degree-three projection would give a birational map to a curve of bidegree $`(2,3)`$ up to order on $`\mathbb{CP}^1\times\mathbb{CP}^1`$. The generic degree divides both two and three, so it is one. By adjunction the arithmetic genus of the image is $`(2-1)(3-1)=2`$, and normalization cannot increase it. This contradicts $`2m-2\ge4`$. The nonorientable genus of the quotient is $`2m-1`$, as asserted.

## 4. Scope

Antipodal identification on the boundary of an orientable filling of circumference $`2\pi`$ gives a one-sided length bound $`L\ge\pi`$ as explained in <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/gromov-circle-filling/FLOW.md>. Formula (1) applies also to a continuous Riemannian metric in the conformal structure, since the proof uses only the length and area integrals. Whenever the glued metric has the cover in Section 2, it therefore has area strictly greater than $`2\pi`$. Equivalently one may use the inequality for smooth conformal classes in the least-genus reduction at <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/gromov-circle-filling/GLOBAL.md>. None of the arguments supplies such a covering, or the bound $`S^2\ge T`$, for every conformal structure.
