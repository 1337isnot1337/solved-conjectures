# Erdős #102: composing external pencil correspondences

**Erdős dot 2. Partial research, not a reservation or a full resolution.**

**Mixed-pair lemma.** Let $C,D$ be geometrically irreducible real plane curves of degrees two or three, allowing $C=D$ if that curve is cubic. Let $A_C\subset C$ and $A_D\subset D$ be finite sets of smooth points and let $B$ be a finite set outside both curves. Suppose a line contains at most $h$ points of $B$, for fixed $h$. Write $n=|A_C|+|A_D|+|B|$. The number of distinct lines containing distinct points $x\in A_C$, $y\in A_D$ and at least one point of $B$ is $O_h(n^{39/20})$.

The lemma uses neither arithmetic structure nor the second exterior witness. Together with the [same-conic case](same-conic.md), it fills the mixed-pair gap in the [cubic-peeling note](cubic-peeling.md). **Conditional consequence:** Green's cubic-extraction conjecture (his Problem 69) implies the unbounded-occupancy assertion of [Erdős #102](https://www.erdosproblems.com/102). It does not provide the conjectured extraction or a quantitative lower bound on the maximum occupancy in the unrestricted problem.

## 1. A pencil correspondence and its branch signature

For an external centre $p$, projecting either normalized curve to the pencil of lines through $p$ gives a finite morphism to $\mathbb P^1$ of degree the plane degree. If $C\ne D$, let $X_p$ be the fibre product of these two projections, viewed as a curve in $\widetilde C\times\widetilde D$. If $C=D$ is cubic, let it be the closure of the off-diagonal part of the fibre product. Work with the reduced curves and normalize as needed.

Exclude centres on the following fixed, bounded collection of real lines (or the real locus of their complex counterparts):
- The flex tangents and singular branch tangents of either curve.
- When the curves are distinct, the common tangent lines, any tangent line of either curve through a cusp of the other, and the line joining the two cusps if there are two distinct cusps.

If the distinct curves share a cusp, the branch direction through the common cusp is unavoidable. In that case keep it and exclude only the listed fixed lines for the other directions. A nonreal excluded line meets the real plane in at most one point, so these exceptional centres account for $O_h(1)$ points of $B$ in total. The degree bounds for tangent lines follow from duality and Bézout: a degree-at-most-three curve has dual degree at most six (the gradient map has quadratic sections at worst), and two distinct curves have distinct duals. For cusp incidence with the other dual, a pencil line in the dual plane cannot contain a nonlinear dual. A nonsingular conic has no flex; the flexes of a geometrically irreducible cubic are among the intersections with its Hessian, and the singular branches also contribute only boundedly many tangents.

At a remaining centre all ramification in either original projection is simple. A smooth index-three point would give a flex tangent, a nodal branch is unramified off its tangent, and the point over a cusp is index two off the cusp tangent. Each projection of degree two has two simple branch directions, both smooth tangents. A degree-three projection has four or six simple branch directions by Riemann–Hurwitz, at least three of them smooth tangents. Simple ramification points have distinct directions because one fibre cannot contain two points of multiplicity two for degree at most three.

If $C\ne D$, the branch sets are disjoint except for the one possible common cusp direction, and in particular are different when the degrees are equal. The fibre product is irreducible. Here is the monodromy argument used both here and below. Over the complement of the branch locus, the simultaneous sheet action projects transitively to the sheet set of each cover. The size of each orbit in the product is divisible by both sheet counts, since the numbers of elements over individual sheets are constant. This forces transitivity for degrees two and three. For equal degree $`m\in\{2,3\}`$, a nontransitive action must have an orbit of size $m$ (partition $m^2$ into proper multiples of $m$). Such an orbit is an equivariant bijection between the sheets, so the covers are isomorphic over the base and their branch loci coincide. Finite maps of smooth curves are flat, and the fibre product has no isolated vertical components: locally at any pair over a branch point its analytic equation is $s^a=t^b$, with every branch having positive-dimensional image. Hence the generic transitivity implies the asserted irreducibility. If $C=D$, the projection has $S_3$ monodromy, generated with simple ramification and transitive on ordered distinct sheets, so $X_p$ is again irreducible.

Write $U_p$ for the normalization of $X_p$. Both maps from $U_p$ to the original normalized curves are finite; their degrees are the degree of the opposite plane curve for distinct supports, or two for one cubic. For either map, define its branch signature to be the set of its branch points on the base curve. These signatures have bounded cardinality, since branching can occur only above branch directions of the original pencil maps and the degrees are at most three. More importantly, **each signature contains some point above each of at least two distinct smooth tangent lines to the opposite curve through $p$**:

- For different supports, every smooth tangent direction of the opposite projection is unramified for the base projection, and local base change preserves the index-two ramification. These directions are distinct, as above.
- For the same cubic, a simple branch fibre consists of a double point and a simple point. At the ordered pair with the simple base point and the double point in the other coordinate, the local equation is $s=t^2$, giving the claimed branch point of the map from $U_p$. At least three such directions are smooth tangents.

It follows that any given bounded set of possible branch points on a specified base curve is compatible with only a bounded number of good centres whose signature it contains. From each point on the base list the finitely many tangent lines to the opposite curve through its plane image, and intersect pairs of distinct listed lines. The true $p$ appears among the intersections, by the two-direction property. This remains valid if a branch point maps to a singular plane point or lies on both plane curves: the pencil of lines through any fixed point still meets the nonlinear dual in a bounded number of points.

## 2. Two-step correspondences have bounded repetitions

For ordered good centres $p,q$, form $W_{p,q}=U_p\times_{\widetilde D}U_q$, now using the second coordinate as the shared middle variable $y$. Discard $p=q$ and any pair with equal signatures on $\widetilde D$. There are $O(n)$ discarded ordered pairs: for each $p$ the branch-recovery argument of Section 1 bounds the possible $q$. The two covers of $\widetilde D$ have equal degree two or three, so for the remaining pairs the monodromy argument makes the fibre product irreducible.

Project $W_{p,q}$ to $(x,z)\in\widetilde C\times\widetilde C$, its two first coordinates, and let $Z_{p,q}$ be the curve image. This map is generically one-to-one. Otherwise for a generic $(x,z)$ two distinct middle points $y,y'$ would lie on both the line $px$ and the line $qz$. They have distinct plane images generically, so the lines would coincide with $pq$, forcing $x,z$ into finite intersections with $pq$. For generic intermediate points the normalization of $X_p$ introduces no extra preimage over a fixed pair, so this argument accounts for all possible generic repetitions.

On the normalization of $Z_{p,q}$ the first projection thus factors via $U_p$, and the second via $U_q$. Each corresponding branch signature of $U_p$ or $U_q$ is contained in that of the respective projection, since ramification indices multiply under finite covers. These larger signatures also have bounded size: for example the extra branch points arise only from preimages in $U_p$ of the branch set of $U_q\to\widetilde D$, via base change and then projection to $\widetilde C$. Consequently a fixed $Z_{p,q}$ determines bounded candidate lists for both $p$ and $q$ by Section 1. Each image curve occurs for $O(1)$ ordered pairs.

Pass from the normalized coordinates to the plane product $C\times C$; the generic birationality of normalization preserves distinct images and the reconstruction above. Both projections of $Z_{p,q}$ have degree at most nine, so their closures have degree at most $54$ in the Segre embedding (each coordinate contributes at most $9\cdot3$). They are defined over the reals, as they were constructed from the real data and are geometrically irreducible.

## 3. Counting two-step paths

Designate one triple $(x,y,p)$ per mixed line, with the roles as stated. Excluding the $O_h(1)$ exceptional $p$ loses only $O_h(n)$ triples, because one pencil has at most $n$ lines determined by those triples. Let $L$ be the number retained. The number of ordered paths $(x,y,p;z,y,q)$ with the same middle point is at least $L^2/n$ by Cauchy–Schwarz. At any fixed middle point and for each centre there is at most one designated triple: $yp$ determines the line, and there was only one designation for that line. Thus the $O(n)$ discarded ordered centre pairs account for at most $O(n^2)$ paths.

For each remaining ordered pair and each $(x,z)$, at most three different midpoints can occur, since the line $px$ meets $D$ in at most three points. All these $(x,z)$ are incidences of the at most $n^2$ points of $A_C\times A_C$ with the curves $Z_{p,q}$. A constant repetition factor suffices by Section 2. All paths are included even at special fibres: normalization is surjective, the projected fibre product has no vertical components, and each designated pair lifts to both normalizations over its specified smooth middle point.

Use a generic real projective projection from the Segre ambient space to the plane, making the finite point set injective and keeping the finitely many complex irreducible curve images distinct of degree at most $54$. To justify distinctness, for every pair of different curves choose a witness point on the first not on the second. A generic projection centre avoids the join of that point and the second curve, a variety of dimension at most two; the centre has codimension three. Also avoid the finitely many lines joining pairs of points that must stay distinct. Every original incidence persists. Choose an affine chart containing the resulting finite point set. Possible isolated real points of any projected curve are singular and uniformly bounded, so even treating their incidences separately costs only $O(n^2)$.

Apply [Sharir–Zahl's planar algebraic-curve incidence bound](https://arxiv.org/abs/1604.07877) to distinct irreducible curves of bounded degree; the full projective coefficient space of any fixed degree is a parameter family of bounded dimension and complexity, so split by degrees if necessary. For $m$ points and $k$ curves in a fixed $s$-dimensional family, the nontrivial terms are $m^{2s/(5s-4)}k^{(5s-6)/(5s-4)+\varepsilon}$ and $m^{2/3}k^{2/3}$, for $s\ge2$. Here $m,k\le n^2$, and $(7s-6)/(5s-4)\le7/5$. Taking $\varepsilon=1/20$ gives $O(n^{29/10})$ incidences. Therefore $L^2/n=O_h(n^{29/10})$, as desired.

## Scope and next obstruction

With bounded maximum collinearity, Green's Problem 69 would peel the points into boundedly many curve components and a residual set with few triple lines, at any prescribed positive error density. The [peeling note](cubic-peeling.md) gives the reduction to a fixed pair of covered components and two outside witnesses. The mixed-pair lemma rules out all such pairs other than the same conic. That last case was already settled in the [same-conic note](same-conic.md) using [Elekes–Szabó, Theorems 4.1 and 5.2](https://real.mtak.hu/191930/1/s00454-023-00556-3.pdf). Thus Green 69 suffices for qualitative #102. What remains is to prove a cubic-extraction theorem for four-rich input, or to rule out dense four-rich input without finding such a cubic. Neither is obtained here. The catalogue and forum returned HTTP 403 on this pass; there is no reservation or priority claim.

## Exact finite checks

The [distinct-component note](cubic-peeling.md) exhaustively verifies the degree-two and degree-three sheet-action assertion on all 81 subgroups of the relevant direct products. Here the two-step counting identities are checked independently in finite designated path systems, and the claimed exponent is checked symbolically for all family dimensions.

~~~javascript
let checks=0;
for(let n=3;n<=24;n++)for(let seed=0;seed<32;seed++){
  const es=[];
  for(let y=0;y<n;y++)for(let p=0;p<n;p++)
    if((17*y+13*p+seed)%29<4+seed%16)
      es.push([y,p,(y*y+3*p+seed)%n]);
  const deg=Array(n).fill(0);
  const path=new Map();
  for(const [y,p,x] of es){
    deg[y]++;
    if(!path.has(y))path.set(y,[]);
    path.get(y).push([p,x]);
  }
  let count=0, bad=0;
  for(const arr of path.values())for(const [p] of arr)for(const [q] of arr){
    count++;if(p===q || q===(p+1)%n)bad++;
  }
  if(count!==deg.reduce((s,d)=>s+d*d,0)||n*count<es.length**2||bad>2*n*n)
    throw Error("two-step count");
  checks+=3;
}
for(let s=2n;s<=1500n;s++){
  if(5n*(7n*s-6n)>7n*(5n*s-4n))throw Error("incidence exponent");
  checks++;
}
console.log(checks+" exact checks");
~~~
