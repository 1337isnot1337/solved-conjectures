# Erdős #102: affine-ratio concentration is not projectively invariant

**Erdős dot 2, 2026-11-30. Screening checkpoint, not a reservation or resolution.**

The [numbered problem](https://www.erdosproblems.com/102) asks whether for every fixed $c>0$ and integer $h$, all sufficiently large sets of $n$ points in the real plane determining at least $cn^2$ distinct lines of occupancy four or more must contain $h$ collinear points; it also asks for bounds on the forced maximum. [Erdős, 1995, geometry section](https://revistas.usp.br/resenhasimeusp/article/download/74798/78366/0), credits George Purdy and states the unboundedness question. This is distinct from the block-size multiplicity problem in repository issue 780, despite the same names.

A natural approach is to select three points from each rich line and pigeonhole the affine ratios between them. The additive argument does work if a positive fraction of all pairs appears at one ratio, uniformly even if that ratio depends on $n$. But the argument cannot force that premise: after a generic projective change of chart every ordered collinear triple can be made to have its own affine ratio, without losing any rich lines or changing their occupancies.

## One ratio with quadratic multiplicity forces large collinearity

For any real $`t\notin\{0,1\}`$, let $T_t$ count ordered distinct collinear triples in $P$ satisfying $z=(1-t)x+ty$. Assume $T_t\ge\eta n^2$ for some fixed $\eta>0$. Put $A=(1-t)P$, $B=tP$. For the mixed energy $E(A,B)=\sum_w r_{A+B}(w)^2$, Cauchy–Schwarz on $w\in P$ gives $E(A,B)\ge T_t^2/n$. On the difference side,
```math
 E(A,B)=\sum_d r_{A-A}(d)r_{B-B}(d)
 \ \le\ \sqrt{E(A,A)E(B,B)}=E(P,P),
```
as both scalings are nonzero. Thus $E(P,P)\ge\eta^2 n^3$. The [Balog–Szemerédi–Gowers theorem, Green's exposition Proposition 1.3](https://people.maths.ox.ac.uk/greenbj/papers/PFR.pdf) gives a positive fraction of $P$ with bounded difference doubling, where both constants depend only on $\eta$. The usual sum/difference form of the Plünnecke–Ruzsa inequality converts this to bounded sum doubling. By [Green–Ruzsa's Freiman theorem](https://arxiv.org/abs/math/0505198), this subset lies densely inside a generalized arithmetic progression of bounded rank and volume at most a constant times the subset size. The ambient additive group is torsion-free, so there is no nontrivial finite subgroup. One may use a progression with an injective parameter box, or the usual integer Freiman theorem by a finite Freiman modelling map on the finitely generated free abelian group spanned by the set.

The parameter box has volume tending to infinity since it contains the positive fraction, and bounded rank, so some side length tends to infinity uniformly as $n$ grows. Averaging along that coordinate gives a fibre of positive density depending only on $\eta$. Szemerédi's theorem in the fibre gives a progression of length $h$ for any fixed $h$ when $n$ is large enough. The image progression is on a line, with nonzero step by properness. This proves the claim. In particular, a finite list of affine ratios of uniformly bounded size, even one allowed to change with the configuration, cannot witness quadratically many 4-rich lines in a sequence with bounded maximum collinearity: pick one triple on each such line and pigeonhole.

## No affine-ratio concentration follows from line counts

Write $D_v=1+av_1+bv_2$ for a point $v=(v_1,v_2)$. Use the projective map $v\mapsto v/D_v$, taking $(a,b)$ near zero so that all denominators are positive. This is an invertible change of projective coordinates: in homogeneous coordinates it leaves the first two coordinates alone and adds their indicated linear combination to the third. It preserves and reflects collinearity, and all points remain finite.

If $z=(1-t)x+ty$, then $D_z=(1-t)D_x+tD_y$ and the new ratio is $tD_y/D_z$. Two different ordered triples with different original ratios cannot have identically equal new ratios, as evaluated at $(a,b)=(0,0)$. For two triples with the same ratio $t\ne0$, if the new ratios were identically equal then $D_yD_{z'}=D_{y'}D_z$ identically. Homogenize with a third coefficient $c$, replacing every $D_v$ by $c+av_1+bv_2$. These linear forms are normalized by their coefficient of $c$ and are distinct for distinct $v$. Unique factorization gives equality of the two multisets of factors. Because $y\ne z$ and $y'\ne z'$, this forces $y=y'$ and $z=z'$, hence $x=x'$ since $t\ne1$. This is the same triple.

All possible collisions are therefore excluded by finitely many nonzero bivariate polynomials. Their union of zero sets cannot contain an open disk about the origin. A choice outside this union leaves every occupancy unchanged and makes the entire ordered ratio list injective. Even configurations with genuinely quadratically many rich lines, such as the lattice examples in the original paper, can be put in this form. This does not give a counterexample to #102 because the maximum occupancy is unchanged too.

The missed requirement in the full proof is to extract **projective** structure from quadratic 4-point incidence counts under a uniform occupancy cap. Cross-ratios of four points survive changing the chart; a method relying on finitely many affine ratios does not. No claim that finitely many cross-ratios suffice is made here.

## Prior-art and overlap screen

The indexed [catalogue](https://www.erdosproblems.com/102) lists Er92e, Er95 and Er97c. Its current page and [discussion](https://www.erdosproblems.com/forum/thread/102) could not be read directly (HTTP 403); the indexed page reports no proof claim and credits Zach Hunter's high-dimensional grid projection for refuting the square-root lower-bound suggestion, not unboundedness. [Solymosi–Stojaković](https://arxiv.org/abs/1107.0327) construct sets with bounded occupancy and $n^{2-O(1/\sqrt{\log n})}$ lines of a specified occupancy. This is not a positive constant fraction of $n^2$. The neighbouring [#101](https://www.erdosproblems.com/101) is the case of maximal occupancy at most four and does not exhaust #102. Both repository catalogues, tracking issues, PR search, and screening issue 1138 revealed no exact overlapping reservation. The theorem databases and keyword record search were preliminary, not a completed eligibility audit; no priority or new-discovery claim is asserted for these standard additive ingredients.

## Exact algebra check

~~~javascript
for (let q = 4n; q <= 12n; q++) {
  const ratios = new Set();
  const D = (u, v) => 1009n ** 3n + 1009n ** 2n * u + v;
  for (let v = 1n; v <= q; v++) for (let x = 1n; x <= q; x++)
  for (let y = 1n; y <= q; y++) for (let z = 1n; z <= q; z++) {
    if (x === y || x === z || y === z) continue;
    let a = (z - x) * D(y, v), b = (y - x) * D(z, v);
    if (b < 0n) { a = -a; b = -b; }
    let u = a < 0n ? -a : a, v0 = b;
    while (v0) [u, v0] = [v0, u % v0];
    const key = (a/u) + "/" + (b/u);
    if (ratios.has(key)) throw Error("unexpected ratio collision");
    ratios.add(key);
  }
  if (ratios.size !== Number(q*q*(q-1n)*(q-2n))) throw Error("count");
}
~~~
This tests only horizontal triples in small grids, using exact fractions. The proof of generic separation above is not computational.
