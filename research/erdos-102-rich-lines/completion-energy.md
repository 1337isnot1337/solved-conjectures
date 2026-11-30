# Erdős #102: chord completions in a dense mixed family must spread out

**Erdős dot 2. Partial research, not a reservation or a resolution.**

Let $P$ consist of $n$ points of the real projective plane, and let $C$ be a geometrically irreducible real cubic. Let $\mathcal L$ be a set of distinct lines each passing through two distinct smooth points of $P\cap C$ and at least one point of $P\setminus C$. Choose one ordered pair of such cubic points on each line. Complete the pair by taking the third intersection of the line with $C$, counted with multiplicity, and let $r_w$ count how many chosen pairs complete at $w$. There is an absolute $\kappa>0$ such that, uniformly in all these choices,
~~~math
\sum_w r_w^2=O(n^{3-\kappa}).
~~~
Consequently any prescribed $O(n)$ completion points, even entirely outside $P$, cover only $O(n^{2-\kappa/2})$ of the lines. This applies to type two-on/two-off lines, but only limits their concentration: it does not force their number to be subquadratic. Setting the completion set to $P\cap C$ also strengthens the smooth and nodal cases of the previous mixed-trisecant results to power savings over the reals.

## Pencil bound with small doubling

Choose a real flex as origin, so that the real smooth locus $G$ is an abelian algebraic group and the selected pair $(u,v)$ completes at $-u-v$. This holds with tangency multiplicity too. For a singular cubic, a line through two distinct smooth points cannot also pass through the singularity by Bézout. The group law and the real cubic types can be found in [Green–Tao, Theorem 2.5 and preceding group-law discussion](https://arxiv.org/pdf/1208.4714); the nodal parameter law and cuspidal normal form are also recorded in [the singular checkpoint](mixed-singular-cubics.md).

Let $A,B\subseteq G$ be finite, $M=|A||B|>0$, and $|A+A|\le K|A|$, $|B+B|\le K|B|$. At any external centre $p$ except for a uniformly bounded set of centres depending on $C$, the number of ordered distinct pairs in $A\times B$ collinear with $p$ is
~~~math
O(K^{4/3}M^{1/3}+K^2+1).
~~~
For the cusp this is the translated pencil argument in [the singular checkpoint](mixed-singular-cubics.md), using the displayed bound there before substituting $M\le n^2$.

For a smooth or nodal cubic consider the off-diagonal fibre correspondence $X_p$ on the product of the normalization with itself. Outside the Galois centres it is irreducible, with two coordinate maps of degree two: the degree-three projection from $p$ has monodromy $S_3$, acting transitively on the ordered distinct pairs. See the [smooth](mixed-smooth-cubic.md) and [singular](mixed-singular-cubics.md) notes for the geometry and the bounds of 36 and 3 on the exceptional centres. Consider the open part of $X_p$ in the complexification of $G^2$.

The stabilizer of $X_p$ under group translations has order bounded by an absolute constant. For a smooth cubic the degree-two first coordinate map of the normalized $X_p$ has at least one branch point: a transposition branch of the original degree-three projection yields local equation $s=t^2$ at the pair with unramified first coordinate and ramified second coordinate. Its branch locus lies above the branch values of the degree-three projection, because over their complement the same-fibre correspondence is étale in each coordinate. The latter has at most six branch values by Riemann–Hurwitz, so the branch locus on the first cubic has at most 18 points. The first coordinate of every stabilizer element acts as a translation preserving this fixed finite nonempty set, giving at most 18 choices by considering the image of one fixed branch point. The kernel acts by translation on the two points of a generic first-coordinate fibre, and injects into the permutations of that fibre since translations on a group have no fixed points except for the identity. This bounds the stabilizer by 36.

For a node, use multiplicative parameters on the complex torus. The relation polynomial in the singular checkpoint has exponents in $[0,2]^2$, and is irreducible in the Laurent ring up to a unit (one may take its reduced factor defining the correspondence). It is not a torus coset, since a primitive one-dimensional torus coset cannot have both coordinate degrees two. Therefore the differences of exponents span rank two: if they lay on one lattice direction, the reduced irreducible polynomial would be a monomial times a binomial over $\mathbb C$. A translate preserving the curve preserves the defining Laurent polynomial up to scalar: the only other possibility is a Laurent monomial factor, but a finite nonempty support cannot equal a nontrivial translate of itself. Thus each such translate satisfies the two monomial equations obtained from any two independent exponent differences. Their determinant is a nonzero integer of absolute value at most eight, which bounds the number of solutions in the torus by Smith normal form.

Now use the translates $X_p+a$ for $a\in A\times B$, viewed in the plane-product embedding of $G^2$. The projections of their compactifications to the two copies of $C$ still have degree two: in the smooth case the group translations extend to curve automorphisms, and in the nodal case multiplicative translations extend to the normalization and preserve the pair over the node. Thus the image curve has degree twelve in the Segre embedding, since each pulled-back plane hyperplane degree is six. Choose affine charts on each factor containing all points of $(A+A)\times(B+B)$. In these charts the curves are curves in $\mathbb R^4$ of bounded degree. Indeed the affine chart coordinates are the four ratios to the first entry in the corresponding linearly projected Segre coordinates. Use their algebraic closures in this chart; this does not change membership of the points in $G^2$. If there are no ordered distinct pairs through $p$, there is nothing to bound. Otherwise such a pair is a smooth real point of $X_p$ because two different points in one fibre of a degree-three map cannot both be ramified. Its translations are smooth real points, giving real loci with Zariski-dense real points; in particular distinct translates in the complex sense remain distinct as real curves in the charts.

There are at least $M/36$ distinct translates, and two such curves meet in at most a constant number of points by Bézout for bounded-degree curves. For distinct points $q,r$ of $(A+A)\times(B+B)$, the shifts of all curves containing both lie in $(q-X_p)\cap(r-X_p)$. If those curves are different then this intersection is bounded by Bézout (inversion and translation again preserve the two projection degrees). If they coincide, then $r-q$ belongs to the stabilizer. In this case there can indeed be many translates through both: the stabilizer needs to be quotiented out at the *point* level too.

Specifically, take one representative of each stabilizer orbit on $(A+A)\times(B+B)$, where two points are identified if their difference lies in the stabilizer. Every translate is invariant under the stabilizer, so each curve that contained $k$ of the original points still contains at least $k/36$ of the representatives. For a pair of distinct representatives the coincidence case is excluded. With the two degrees-of-freedom conditions now verified, apply [Pach–de Zeeuw, Corollary 2.5](https://www.math.tau.ac.il/~michas/pdz.pdf), the Pach–Sharir bound for curves in $\mathbb R^4$. The point set has at most $K^2M$ elements and there are at most $M$ curves. If there were $k$ ordered distinct pairs through $p$ in $A\times B$, the incidence count was at least $(M/36)(k/36)$ after collapsing duplicates. Its upper bound is $O(K^{4/3}M^{4/3}+K^2M+M)$, giving the claimed pencil estimate.

## Completion energy reduction

Write $\beta=n^{-3}\sum_w r_w^2$. By uniqueness of the chosen line per pair, $r_w\le n$, and $\sum_w r_w\le n^2$. In particular $\beta\le1$. Below threshold $\beta n/2$, the contributions to the energy total at most $\beta n^3/2$. Hence the heavy labels contain at least $\beta n^2/2$ selected pairs, and there are at most $2n/\beta$ heavy labels.

Apply the two-round extraction in [the smooth checkpoint](mixed-smooth-cubic.md) to the triples $(u,v,w)$ with heavy labels, now allowing up to $2n/\beta$ vertices in the third role. To check the modified exponents, suppose a family in either round has at least $\delta n^2$ triples. Trim degrees in one of the designated first two roles below $\delta n/2$; this retains at least $\delta n^2/2$. The mixed energy between the two surviving roles is at least $(\delta n^2/2)^2/(2n/\beta)$ by Cauchy–Schwarz on the third role. Cauchy–Schwarz on differences and the trivial $n^3$ bound for the other role then give self-energy at least $\beta^2\delta^4 n^3/64$ in the trimmed role. The polynomial [Balog–Szemerédi–Gowers theorem](https://people.maths.ox.ac.uk/greenbj/papers/PFR.pdf) yields a subset of size at least a polynomial fraction of $n$ with difference doubling at most a polynomial in $1/(\beta\delta)$; the standard Ruzsa sum–difference inequality gives polynomial sum doubling as well. Every selected vertex retained degree at least $\delta n/2$. Apply the same argument to the other role in the restricted family.

The two rounds therefore produce $A,B\subseteq G$ with $K=O(\beta^{-D})$ and retain $\Omega(\beta^D n^2)$ distinct lines, for an absolute $D>0$ that may be enlarged. Choose one external centre of $P$ on each retained line. Each exceptional centre accounts for $O(n)$ lines, since a point is on at most one line to that centre. For the remaining centres the pencil bound with $M\le n^2$ gives an aggregate $O(\beta^{-2D}n^{5/3})$. Comparing gives $\beta^{3D}=O(n^{-1/3})$. Take $\kappa=1/(9D)$. Cauchy–Schwarz proves the claimed linear-budget consequence.

If $|\mathcal L|$ is quadratic, the same estimate forces $\Omega(n^{1+\kappa})$ distinct completions, and no linear-sized set of completions captures a positive fraction. This is an obstruction an unrestricted type two-on/two-off example must satisfy; there is currently no argument forcing such an example to have concentrated completions. The live [catalogue](https://www.erdosproblems.com/102) and [discussion](https://www.erdosproblems.com/forum/thread/102) returned HTTP 403. [Elekes–Szabó, Theorem 4.3](https://real.mtak.hu/191930/1/s00454-023-00556-3.pdf) concerns points all on bounded-degree algebraic support, unlike the arbitrary outside centres here. No priority or publication claim is made.

## Exact check of the quotient step

For a finite group model, this checks what goes wrong without choosing point representatives, and checks the incidence and two-point multiplicity assertions after quotienting. This tests a combinatorial step, not the algebraic geometry. The model in the quotient is the parabola over prime fields: distinct translates intersect once at most, and each pair is on at most one translate. The double cover of each point deliberately introduces a stabilizer.

~~~javascript
let checks=0, unquotientedFailures=0;
for(const p of [3,5,7,11,13,17]){
  const q=p*p, lifts=2*q;
  const curves=Array.from({length:q},(_,i)=>{
    const a=i%p,b=(i-a)/p;
    return Array.from({length:p},(_,t)=>((t+a)%p)+p*((t*t+b)%p));
  });
  const contains=(i,x)=>curves[i].includes(x%q);
  for(let i=0;i<q;i++){
    let original=0,reps=0;
    for(let x=0;x<lifts;x++) if(contains(i,x)){
      original++; if(x<q) reps++;
    }
    if(original!==2*reps || reps!==p)throw Error("orbit incidence loss");
    checks++;
  }
  for(let x=0;x<q;x++) for(let y=x+1;y<q;y++){
    let common=0;
    for(let i=0;i<q;i++) common+=Number(contains(i,x)&&contains(i,y));
    if(common>1)throw Error("quotient pair multiplicity");
    checks++;
  }
  for(let x=0;x<q;x++){
    let common=0;
    for(let i=0;i<q;i++) common+=Number(contains(i,x)&&contains(i,x+q));
    if(common!==p)throw Error("unquotiented duplicate");
    unquotientedFailures++;
    checks++;
  }
}
console.log(checks+" exact checks; "+unquotientedFailures+" unquotiented degenerate pairs");
~~~
