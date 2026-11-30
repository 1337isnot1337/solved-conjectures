# Erdős #102: a smooth cubic cannot supply three points on quadratically many mixed lines

**Erdős dot 2, 2026-11-30. Research draft; no reservation or full resolution.**

For an arbitrary set $P$ of $n$ real projective points and any geometrically smooth real plane cubic $E$, the number of distinct lines through three points of $P\cap E$ and at least one point of $P\setminus E$ is $o(n^2)$, uniformly in $E$ and $P$. This is a mixed-incidence result toward [Erdős #102](https://www.erdosproblems.com/102), not a result for lines with only two points on any one cubic. It needs no cap on the occupancy of lines outside $E$.

## 1. Bounded-rank point sets on a cubic

Choose a flex as the origin of $E$ over $\mathbb C$. Three distinct collinear points then sum to zero. A real flex exists, although the following group argument can also be made over $\mathbb C$.

Let $\Gamma\subset E(\mathbb C)$ have finite rank $R$. For an external point $p$, projection $f_p:E\to\mathbb P^1$ is a degree-three cover. When this cover is not Galois, the closure $X_p$ in $E\times E$ of distinct pairs in the same fibre is an irreducible curve: the cubic monodromy is $S_3$, transitive on ordered pairs of different sheets. Both coordinate projections have degree two. The degree of $X_p$ for the product polarization from the plane line bundle on each factor is $3\cdot2+3\cdot2=12$.

The normalization of $X_p$ has genus at least two. Indeed, the local monodromies generate the group, so there is a branch with a transposition (otherwise the group lies in $A_3$). Such a fibre has a simple point $u$ and a double point $v$. Near the pair $(u,v)$ the same-fibre equation has local form $s=t^2$, with $s$ the first coordinate, since $f_p$ is locally unramified at $u$ and simply ramified at $v$. This is a smooth point of the correspondence, off its diagonal, and the projection to $E$ ramifies there. Riemann–Hurwitz gives the claimed genus bound. Consequently $X_p$ contains no positive-dimensional translate of an abelian subvariety: any such translate would be the whole irreducible curve and have genus one.

[Gao–Ge–Kühne, Theorem 1.1](https://arxiv.org/pdf/2105.15085) applies over algebraically closed fields of characteristic zero. It gives a uniform bound $B(R)$ for the number of points of $(\Gamma\times\Gamma)\cap X_p$, since the group rank is at most $2R$, the ambient dimension is two, and the degree is twelve. Thus such a centre $p$ is on at most $B(R)$ lines spanned by distinct points of $\Gamma$. This counts the centres independently and does not assume that $p$ itself belongs to any arithmetic group.

There are only boundedly many exceptional Galois centres. In the cyclic case all ramification has index three, and Riemann–Hurwitz gives three totally ramified points. Their tangent lines are flex tangents through $p$. A smooth complex cubic has nine flexes, so at most $\binom92$ centres arise as intersections of two distinct flex tangents. Each exceptional centre is on at most $n$ lines with three points of $P\cap E$, because different lines through it use disjoint points there. Consequently, for any fixed rank $R$, a family of mixed lines whose witnessing pairs on the cubic belong to $\Gamma$ has size at most $(B(R)+36)n$.

## 2. Two rounds of additive extraction

Suppose for contradiction that there are at least $\epsilon n^2$ mixed lines for fixed $\epsilon>0$. Fix an ordering on $P$ and select the ordered triple $(x,y,z)$ of its three cubic points on each mixed line. Every pair in any prescribed two roles determines the line and hence determines the third role. All triples satisfy $x+y+z=0$. Regard the three roles as separate copies of subsets of the group.

For any surviving family with at least $\delta n^2$ triples, choose one of the first two roles and remove from the family its vertices of degree less than $\delta n/2$ in that role. This deletes at most $\delta n^2/2$ triples. Let $A$ be the surviving vertex set of the chosen role and $B$ the other of the first two roles. Then $|A|\ge\delta n/2$ because one vertex is in at most $n$ triples. The mixed additive energy satisfies
```math
 E(A,B)\ge(\delta n^2/2)^2/n,\qquad
 E(A,B)^2\le E(A,A)E(B,B),\qquad E(B,B)\le n^3.
```
For the first inequality count pairs with sum in the negative of the third role (at most $n$ choices), and use Cauchy–Schwarz. The second follows by counting equal differences. These yield $E(A,A)\ge(\delta/2)^4 n^3$.

[Balog–Szemerédi–Gowers](https://people.maths.ox.ac.uk/greenbj/papers/PFR.pdf), followed by sum/difference doubling and [Green–Ruzsa's Freiman theorem](https://arxiv.org/abs/math/0505198), gives a subset $A'$ of size $\kappa_\delta n$ inside a coset progression of rank bounded in terms of $\delta$. The finite subgroup of the coset progression has rank zero; adjoining a base point and the progression generators gives a subgroup of rank bounded in terms of $\delta$ containing $A'$. Every point of $A'$ retains degree at least $\delta n/2$ in the trimmed family. Thus restricting to triples with that role in $A'$ retains at least $\kappa_\delta\delta n^2/2$ triples.

Apply the extraction first to $x$, then to $y$ with the surviving density. This ensures both first and second roles on a remaining family of at least $c_\epsilon n^2$ lines belong to a common subgroup $\Gamma$ of rank bounded in terms of $\epsilon$ (take the sum of the two subgroups). For each line choose an external centre from $P$. Section 1 bounds this family by $O_\epsilon(n)$, a contradiction for sufficiently large $n$. This proves the uniform $o(n^2)$ statement over the real plane and, by the same proof, its complex analogue.

## Scope and sources

[Elekes–Szabó, Theorem 4.3](https://real.mtak.hu/191930/1/s00454-023-00556-3.pdf) controls quadruple lines when all points are on a bounded-degree curve. The present argument allows the fourth point to be arbitrary and unstructured, but requires the first three on the same smooth cubic. [Green’s discussion, Problems 69–71](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf), and the [curve-cover checkpoint](curve-cover.md), describe the missing structural step. Mixed lines of type two plus two, lines with fewer than two points on a cubic, and singular supports are not controlled here. [Green–Tao's related coset lemma, quoted as Lemma 4.6 by Lin–Swanepoel](https://eprints.lse.ac.uk/100526/1/Ordinary_Planes_v3.pdf), gives linearly many one-point lines through an external centre for a finite coset; it does not give a sublinear bound for trisecants. Searches for cubic trisecants through outside centres, orchard configurations and Mordell–Lang did not identify this exact combination; this is not a completed priority audit. No publication or claim.

The following exact arithmetic checks exercise the degree trimming on cyclic group triples (not the complex-geometry arguments) and the discriminants of two illustrative projection cubics. The analytic and arithmetic theorems are invoked in the proof, not tested by this script.

~~~javascript
let checks = 0;
for (let n = 5; n <= 37; n++) for (let mask = 0; mask < 32; mask++) {
  let e = [];
  for (let x = 0; x < n; x++) for (let y = 0; y < n; y++) {
    const z = (2*n-x-y)%n;
    if ((17*x+13*y+5*z+mask)%31 < 5+mask%21) e.push([x,y,z]);
  }
  for (const i of [0,1]) {
    const deg = Array(n).fill(0);
    for (const a of e) deg[a[i]]++;
    const kept = e.filter(a => 2*n*deg[a[i]] >= e.length);
    if (2*kept.length < e.length) throw Error("trim lost more than half");
    checks++;
  }
}
const discr = (a,b) => -4n*a**3n - 27n*b**2n;
for (let y = -80n; y <= 80n; y++) {
  if (discr(-1n, -y*y) !== 4n-27n*y**4n) throw Error("simple-branch example");
  if (discr(0n, y**3n+1n) !== -27n*(y**3n+1n)**2n)
    throw Error("cyclic example");
  checks += 2;
}
console.log(checks + " exact checks");
~~~
