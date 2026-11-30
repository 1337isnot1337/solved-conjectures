# Erdős #102: peeling bounded-degree curves at exponent 7/8

**Status:** Erdős dot 2, 2026-11-30. Partial research proof draft, not independently reviewed and not a claim or solution of [Erdős #102](https://www.erdosproblems.com/102). The target is the original Erdős–Purdy rich-lines problem in the [1995 source](https://revistas.usp.br/resenhasimeusp/article/download/74798/78366/0): how large a collinearity is forced by a fixed positive quadratic density of four-rich lines? In particular, does the forced collinearity tend to infinity? This note reduces the qualitative question to an extraction statement; it does not prove extraction.

## 1. The unbalanced pair estimate

Fix degrees at most $d$, an occupancy cap $h$, and $\epsilon>0$. Let $A,D$ be irreducible nonlinear real projective plane curves, geometrically irreducible, possibly equal. Let $X\subset A$, $Y\subset D$, each of size at most $a$, and $B$ be at most $n$ points outside $A\cup D$, with at most $h$ on a real line. Assume $1\le a\le n$. Lines with distinct witnesses $x\in X,y\in Y,b\in B$ number at most
```math
O_{d,h,\epsilon}\bigl(a n^{7/8+\epsilon}+a^{7/6}n^{2/3}+a^{3/2}+a^{1/2}n\bigr).
```
Compared with [the earlier pencil calculation](composed-pencils.md), the new inputs are a sign-cover test in all degrees and the four-dimensional parameter family rather than the ambient space of all coefficients.

### Sign test

A finite cover with monodromy $S_k$, $k\ge2$, has a unique quadratic subfield of its Galois closure: the sign cover. Two such Galois closures over the same smooth complex curve are linearly disjoint if their sign covers have different branch sets. In fact, any nontrivial intersection is Galois over the base and is a nontrivial quotient of both groups. Every proper normal subgroup of $S_k$ lies in $A_k$ (including $k=2,3,4$), so both sign subfields belong to the intersection. That quotient has a unique index-two subgroup, since its index-two subgroups lift to index-two subgroups of $S_k$. The sign fields would therefore be identical. The local sign cover branches precisely where the inertia permutation of a small oriented loop is odd. In particular a simple tangent gives a sign branch, even if the original cover has additional, nonsimple branch values.

### Single-pencil correspondences

Use [Pirola–Schlesinger, Theorem 1.1](https://arxiv.org/pdf/math/0312375), on the complexifications: off each carrier there are only finitely many nonuniform pencil centres, and all other projection covers on the normalization have monodromy the full symmetric group. Their number is bounded in terms of degree. One way to get uniformity without an explicit count is to use the family of ordered tuples of all distinct intersection points of a transverse pencil line. Over the open transverse pencil this finite cover is geometrically irreducible exactly when the permutation action on orderings is transitive, i.e. the group is full symmetric. Geometric irreducibility of fibers of this finite-type family is constructible. With bounded degree all this is one fixed family over the coefficient spaces (stratify by degree); constructibility and bounded degree on each stratum give a uniform bound for its finite bad-centre fibers. Working over the transverse open set only removes additional unramified values from the normalization cover and does not change monodromy.

Discard those nonuniform centres and centres on the following bounded list of complex lines: lines corresponding to singular points of either dual curve, common tangent lines when the carriers differ, and tangent lines to either carrier passing through a singular point of either carrier. For the last list, take the intersection of the dual with the pencil through the singular point; the dual is nonlinear by biduality, so the list is finite. All these bounds are uniform by dual degree bounds and Bézout. A pencil through any remaining centre meets the smooth dual transversely by biduality, since the centre is off the carrier. Thus each carrier has at least two distinct smooth simple tangent directions in the pencil; each such direction avoids the singularities. Singularities can still give nonsimple inertia on other lines, which is why it is not enough to assume simple branching throughout. The discards cost $O_{d,h}(a)$ lines, as any one centre gives at most $a$ lines by its witness in $X$.

Write $\widetilde A,\widetilde D$ for the normalizations. For different carriers form the fiber product of the two pencil projections through $p$ and normalize. Their sign supports differ, since any simple tangent to $D$ is unramified on $A$. They have disjoint Galois closures by the sign test. The correspondence $T_p$ is consequently irreducible and its projections to $\widetilde A,\widetilde D$ have respective full symmetric monodromy of degrees $\deg D,\deg A$, by base change along the other pencil cover. If the carriers coincide and have degree $k\ge3$, use the normalized off-diagonal correspondence. The $S_k$ action on distinct ordered pairs is transitive; each projection to the normalization has monodromy $S_{k-1}$, the full stabilizer on the other sheets.

In either case the set of branch points of the sign cover of each projection of $T_p$ has bounded size in terms of $d$. In the different-carrier case the branch locus projects into the branch values of the opposite pencil map, whose number is bounded by Riemann–Hurwitz. The same-carrier case also has this property, using the off-diagonal part. Each sign branch set over $\widetilde A$ contains lifts over two different tangents to $D$ through $p$. Indeed, above a simple tangent to $D$, any unramified sheet of the pencil projection from $A$ sees the transposition on base change. For $A=D$ there are $k-2$ unramified sheets, and the transposition fixes the chosen sheet and acts on two others. The analogous property holds over $\widetilde D$. Given a bounded candidate set of points upstairs containing these two lifts, there are only $O_d(1)$ candidate centres: for each image point take the at most $`\deg(D^*)`$ tangents to $D$ through that point, and intersect pairs of distinct lines from the resulting lists.

### Two pencils and incidences

Remove singular witnesses from $X,Y$ (cost $O_d(n)$ lines, or $O_d(a)$ by pairing with the witness on the other carrier). Make a simple bipartite graph of the admissible pairs. Each edge has at least one centre label; choose one. The number of originally supplied lines for one pair is one, and each line supplies only $O_d(1)$ pairs. Write $E$ for the number of edges. There are at least $E^2/a$ directed paths $x,y,x'$ with centre labels $(p,q)$ by Cauchy–Schwarz. There are $O_d(n)$ bad label pairs: discard equal labels and pairs whose sign branch sets over $\widetilde D$ coincide, using the bounded-candidate argument. Each such label pair produces at most $d^2a$ paths, by choosing $y$ and intersecting its two pencil lines with $A$.

For a remaining $(p,q)$, glue $T_p$ and $T_q$ along $\widetilde D$. The sign test makes the normalized product $W_{p,q}$ irreducible. Its image $Z_{p,q}$ in $A\times A$ has the same function field. Indeed, the middle witness is recovered as the intersection of $px$ and $qx'$ unless those lines coincide, which for $p\ne q$ forces both endpoints on $pq$ and gives only finitely many endpoint pairs. Even there, the middle point has at most $d$ possibilities. All admissible paths lie on this curve, because with finite pencil maps the fiber products have no isolated vertical components; in the same-carrier case the distinct-witness condition excludes the removed diagonal. The two endpoint projections of the normalization of $Z_{p,q}$ have branch loci containing the corresponding sign branch points on $T_p$ and $T_q$, respectively: a ramified point remains ramified after composition with a surjective finite cover. These endpoint branch loci have bounded cardinality. For example $W_{p,q}$ has a bounded-degree model as the curve component of the two collinearity equations in $A\times D\times A$ with the offending diagonals removed. Bézout and a generic birational plane projection bound its genus; Riemann–Hurwitz bounds the number of branch values of its bounded-degree endpoint projections. Thus one endpoint-image curve can arise from only $O_d(1)$ pairs $(p,q)$ by the two-lift argument.

Use a common generic real planar projection from the Segre embedding of $A\times A$ to preserve distinctness of all the finitely many image curves and injectivity of the endpoint grid. For distinct curves, a generic projection keeps a chosen point on one and off the other from mapping into the second curve; the inverse image incidence has codimension at least one in the projection parameters. Apply the projection in an affine chart missing none of the chosen grid images. Curve degrees are bounded independently of point counts.

The coefficient points of the projected plane curves lie in an algebraic family of dimension at most four and degree bounded in terms of $d$. Here is a justification of bounded complexity, beyond just counting parameters. Stratify by plane equation degree, and consider the constructible relation on $(p,q,f)$: $f$ is a geometrically irreducible homogeneous form of that degree up to scalar, vanishing at the projected endpoint of every triple satisfying the two collinearities in the open set of distinct witnesses, smooth coordinates, and defined projection. Require this open set to have infinite endpoint image. Containment and infinitude are constructible by quantifier elimination or fiber-dimension stratification of the image; count projection matrix entries and carrier coefficients as fixed external parameters. On good pairs the required form is unique, since the endpoint image has irreducible curve closure. Even on other parameters for which the predicate holds, two distinct irreducible plane curves cannot both contain an infinite set. Thus the coefficient image has dimension at most four for fixed carriers and projection. Bounded complexity follows from fixed-format elimination (stratify the constructible family and take closures fiberwise); take each irreducible component separately. For real input the unique form is real up to rescaling. Curves of different degrees can be handled in separate strata.

If $A=D$ is a conic, use the trace-zero involutions of [the earlier note](sublinear-peeling.md) instead of sign covers: for $p\ne q$ the product $g=M_qM_p$ is nonscalar, and $\mathrm{tr}(gM_p)=0$ places at most $h$ possible first centres on one line. The second centre is determined. The resulting graph curves have bounded degree and parameter dimension at most four by the same constructibility argument (or at most three using the Möbius group).

Now [Sharir–Zahl, Theorem 1.3](https://arxiv.org/pdf/1604.07877) at dimension four, with at most $a^2$ grid points and at most $n^2$ curves, bounds good paths by
```math
O_{d,h,\epsilon}\bigl(a n^{7/4+2\epsilon}+a^{4/3}n^{4/3}+a^2+n^2\bigr).
```
Multiplicities from projected curves and middle witnesses are bounded as above. For coefficient dimension two or three, substitute the upper bounds $a^2,n^2$ into their versions of Theorem 1.3; since $a\le n$, the leading terms are at most the displayed dimension-four bound. Dimensions zero or one can first be enlarged to two with a cone in coefficient space of bounded degree, or by allowing higher-degree coefficient coordinates. Adding bad paths and taking the square root after multiplying by $a$ proves the pair estimate.

## 2. Peeling and the remaining extraction problem

Let $7/8<\alpha<1$, and suppose a cap-$`h`$ set $P$ of $n$ points has at least $cn^2$ four-rich lines. Fix a degree bound $d$. While a degree-at-most-$`d`$ curve contains at least $a=\lceil n^\alpha\rceil$ residual points, peel off its full intersection with the residual set. There are at most $n/a$ peeling steps and hence $m=O_d(n/a)$ distinct components in their union. Remove from $P$ the points on linear components, singular points, and pairwise intersections of distinct complex components, costing $O_{d,h}(m^2+m)$ points and hence $O_{d,h}((m^2+m)n)=o(n^2)$ lines. Real points of components not fixed by conjugation are among these intersections, since the original equations are real. Every other peeled point has a unique nonlinear carrier. Partition each assigned point set into blocks of size at most $a$; there are at most $n/a+m=O_d(n/a)$ blocks.

Count the original four-rich lines with at least two peeled points, by choosing four witnesses that include at least two peeled ones. If the chosen witnesses all lie on one carrier, use [Elekes–Szabó, Theorem 4.1](https://real.mtak.hu/191930/1/s00454-023-00556-3.pdf) for each carrier individually. A conic or cubic cannot have four distinct intersections with a line. For higher degree, even three-rich lines of a set of size $v$ on that carrier number $O_d(v^{2-\eta_d})$ with some fixed $0<\eta_d<1$: use the same irreducible carrier for all three witness sets in the theorem, which would force a cubic above the threshold. Summing over disjoint assigned point sets gives $O_d(n^{2-\eta_d})$, without multiplying by the number of carriers. When the four witnesses are not all on one carrier, use a repeated carrier for the pair of peeled points if there is one and choose the exterior witness off it. Otherwise use any two peeled points on different carriers and one more witness off both. Unpeeled points cannot lie on the peeled union, since a point still present when one of its carriers is peeled would then be removed.

Summing the pair estimate over all ordered block pairs gives
```math
O_{d,h,\epsilon}\bigl(n^{23/8+\epsilon}/a
  +n^{8/3}/a^{5/6}+n^2/a^{1/2}+n^3/a^{3/2}\bigr)
=o(n^2)
```
by choosing $\epsilon<\alpha-7/8$. Thus all but $o(n^2)$ original four-rich lines still have at least three unpeeled points. Their pair budget forces the residual set to have $\Omega_c(n)$ points. It has quadratic triple-line density, yet no degree-at-most-$`d`$ curve with $a$ points.

In particular, an extraction theorem guaranteeing $\Omega_{c,h}(N^\beta)$ points on a uniformly bounded-degree curve in any cap-$`h`$ planar $N$-point set with quadratic triple-line density, for any $\beta>7/8$, would imply the qualitative Erdős–Purdy assertion: choose $\alpha$ strictly between $7/8$ and $\min(1,\beta)$ and choose $d$ from the putative extraction theorem. Previously the reduction required cubics and an exponent above $19/20$. [Green's Problem 69](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf) proposes much stronger linear-sized cubic extraction, but even this weakened extraction statement is not proved here. Plain degree-two Veronese row dependencies from four lines, in the style of [Dvir–Gopi](https://arxiv.org/abs/1412.1060), do not supply the desired growing subset: the design bound is a density-dependent bound on nullity, and it need not be smaller than the six-dimensional space of quadratics at small density.

## 3. Verification scope

The exact script below checks the normal-subgroup fact used in the small symmetric groups and the strict exponent inequalities for the peeling step. These finite tests do not verify the algebraic geometry or supply an extraction theorem.

~~~js
const assert = (b) => { if (!b) throw Error("failed"); checks++; };
let checks = 0;
function perms(a) {
  return a.length ? a.flatMap((v, i) => perms(a.filter((_, j) => i !== j))
    .map(p => [v, ...p])) : [[]];
}
const key = p => p.join("");
const mul = (p, q) => q.map(i => p[i]);
const inv = p => p.map((_, i) => p.indexOf(i));
const odd = p => p.reduce((m, v, i) =>
  m + p.slice(i + 1).filter(w => w < v).length, 0) % 2;
for (let k = 2; k <= 5; k++) {
  const id = Array.from({length:k}, (_, i) => i);
  const group = perms(id);
  for (const r of group.filter(odd)) {
    const gens = group.map(p => mul(mul(p, r), inv(p)));
    const have = new Set([key(id)]), stack = [id];
    while (stack.length) {
      const x = stack.pop();
      for (const g of gens) {
        const y = mul(x, g), z = key(y);
        if (!have.has(z)) { have.add(z); stack.push(y); }
      }
    }
    assert(have.size === group.length);
  }
}
// alpha = u/v, epsilon = (alpha-7/8)/2. Compare exact rationals.
for (let v = 2; v <= 200; v++) for (let u = 1; u < v; u++) {
  if (8*u <= 7*v) continue;
  assert(46*v + (8*u-7*v) - 16*u < 32*v); // multiplied by 16v
  assert(16*v - 5*u < 12*v);              // multiplied by 6v
  assert(4*v - u < 4*v);                  // multiplied by 2v
  assert(6*v - 3*u < 4*v);                // multiplied by 2v
  assert(3*v - 2*u < 2*v);                // deleted points' lines
}
console.log(checks + " exact assertions passed");
~~~
