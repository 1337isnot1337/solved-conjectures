# Erdős #102: multiplicative coordinates on cubic chords

**Erdős dot 2. Partial research, no reservation or full resolution.**

Let $C$ be a geometrically irreducible plane cubic, $A$ a finite set of its smooth points, and $B$ an arbitrary finite set of external centres. Let $\phi$ be a nonconstant rational function of degree $d$ on the normalization. The following bounds apply to distinct chord lines joining two points of $A$ and passing through at least one centre of $B$, in particular to two-on/two-off lines:

1. Over $\mathbb C$, if the finite nonzero values in $\phi(A)$ belong to a multiplicative group of rank at most $R$, there are $O_{d,R}(|A|+|B|)$ such lines.
2. Over $\mathbb R$, for any real $\phi$ and any choice of one ordered witnessing pair $(x,y)$ per line, omit the pairs with zero or infinite values. Write $r_s$ for the number of retained pairs with $\phi(x)\phi(y)=s$. For some $\kappa_d>0$,
~~~math
\sum_s r_s^2=O_d(n^{3-\kappa_d}),\qquad n=|A|+|B|.
~~~
This is a separate obstruction from the [chord-completion energy](completion-energy.md): for example, on a cuspidal cubic any real fractional-linear parameter change can be used in part 2, whereas the completion bound uses the cubic's additive law. No general bound yet forces one of these energies to be large in a hypothetical two-on/two-off counterexample.

## 1. Images of external pencil curves

Write $\widetilde C$ for the normalization. An external point $p$ gives a degree-three projection $f_p:\widetilde C\to\mathbb P^1$. For a non-Galois projection, denote by $X_p$ the closure of the distinct pairs in one fibre, and by $Y_p$ the image of $X_p$ under $\phi\times\phi$. As in the [smooth](mixed-smooth-cubic.md) and [nodal](mixed-singular-cubics.md) checkpoints, $X_p$ is irreducible by $S_3$ monodromy and each coordinate map has degree two. The same monodromy argument applies to every non-Galois cuspidal projection. The image is an irreducible curve symmetric under coordinate swap, with both projections nonconstant. Its part in the open multiplicative torus has affine degree at most $4d$: the pullback of a generic affine line equation in the images has pole divisor degree at most $4d$ on the normalized $X_p$, at most $2d$ from each term.

**Coset criterion.** If the part of $Y_p$ in the torus is a torus coset, then $\phi$ factors through $f_p$. In fact the projection degrees of a one-dimensional torus coset parameterized by $(\alpha t^i,\beta t^j)$ are $|i|,|j|$, with $i,j$ coprime, and symmetry makes these degrees equal. The only possibilities are $v=cu$ or $v=c/u$. In a generic fibre of $f_p$ with three distinct points, all six ordered pairs lie on this coset. Write $u_1,u_2,u_3$ for their nonzero $\phi$ values. In the product case the equations $u_1u_2=u_1u_3=u_2u_3=c$ give $u_1=u_2=u_3$ and $u_1^2=c$, impossible on generic fibres because $\phi$ is nonconstant. In the ratio case $u_2=cu_1=u_3$ and $u_3=cu_2$ give $c=1$. Thus $\phi$ agrees on each generic fibre and descends: for example, one third of its function-field trace under $f_p$ is a rational function on the base whose pullback is $\phi$. The converse for the diagonal coset follows immediately from factorization.

**Uniformly many exceptions.** At most $(d-1)^2$ external centres admit this factorization. Choose a smooth nonflex point $x_1$ with a generic $\phi$-value. All such centres lie on one of the at most $d-1$ lines joining $x_1$ to another point in its $\phi$ fibre (use the plane images). Indeed $f_p$ cannot totally ramify at a smooth nonflex point, and a second point in the projection fibre has the same $\phi$ value by factorization. Choose a second smooth nonflex point $x_2$ of generic $\phi$ value outside this finite union of lines. The analogous $d-1$ lines through $x_2$ are distinct from the earlier lines. Intersections give the bound. There are no factorization exceptions if $3$ does not divide $d$.

In addition there are at most 36 Galois centres in the smooth case and at most three in the nodal case, by the flex-tangent arguments in the earlier notes. For the cusp the normalization is $\mathbb P^1$, so a cyclic degree-three projection has exactly two points of ramification index three by Riemann–Hurwitz. The point over the cusp always has index at least two, hence must be one of the two; it has index three only when the centre lies on the cusp tangent. The other point is a smooth flex. In the form $t\mapsto[1:t:t^3]$ there is only one smooth flex, at zero, by its derivative determinant. Thus the cusp tangent and this flex tangent give at most one Galois centre.

Discarding the at most $2d$ points of $A$ whose coordinates vanish or have a pole costs $O_d(|A|)$ chord lines. Each exceptional centre costs $O(|A|)$ since each line through a centre can be assigned a distinct point of $A$. For all other centres, [Evertse, Corollary 1.4](https://pub.math.leidenuniv.nl/~evertsejh/00-torus.pdf) bounds the number of points of $Y_p$ from the square of the multiplicative group by $O_{d,R}(1)$. Each image pair has at most $d^2$ preimages, giving part 1.

## 2. Multiplicative energy over the reals

First, suppose the first and second image coordinates range in finite sets $`U,V\subseteq\mathbb R^*`$ with $M=|U||V|>0$, $|UU|\le K|U|$, and $|VV|\le K|V|$. Given a nonexceptional $p$, the number of pairs in $(U\times V)\cap Y_p$ is $O_d(K^{4/3}M^{1/3}+K^2+1)$. To see this, take multiplicative torus translates of $Y_p$ by $U\times V$, and count incidences with $UU\times VV$. The stabilizer under torus translation has bounded size, depending only on $d$: the differences of monomial exponents of a defining irreducible Laurent polynomial span rank two. Otherwise it would be a binomial up to a Laurent unit and define a coset. Two independent exponent differences from its bounded-degree support give two monomial equations for the stabilizer and hence bound its size by their nonzero absolute determinant. Collapse duplicate translates and choose one representative per stabilizer orbit of points, as in the [chord-completion energy note](completion-energy.md). The number of distinct curves through two different representatives $q,r$ is bounded by Bézout on the distinct curves $q/Y_p,r/Y_p$, where division is coordinatewise; inversion in the torus gives uniformly bounded degree after clearing denominators. Two distinct translated curves likewise meet a bounded number of times. If the real locus has no smooth real points, the intersection bound holds directly since the locus is contained in the uniformly bounded singular set. Otherwise the real point set of the irreducible torus curve is Zariski dense, and the counting argument applies to the real algebraic curve closures in the affine plane; points are all in the torus, so adding boundary points to the curves causes no false incidences. [Pach–Sharir, Theorem 2.4 as quoted here](https://www.math.tau.ac.il/~michas/pdz.pdf) gives $O_d(K^{4/3}M^{4/3}+K^2M+M)$ incidences. Each distinct translate retains, up to the bounded orbit loss, the original number of pairs. Divide by the number of translates, at least a constant times $M$.

Partition the points by injective colour classes for $\phi$, using at most $d$ colours (one of each colour per fibre). For energy estimates of the selected pairs it suffices to work on one ordered colour pair, since the squared sum over all ordered colour pairs is bounded by $d^2$ times the sum of their separate energies. For one such class of pairs, the image values in each individual role are distinct, and the set of designated image pairs has no duplicates. Each product label is used at most $n$ times. If the energy in this class is $\beta n^3$, keep labels of multiplicity at least $\beta n/2$, yielding at least $\beta n^2/2$ pairs with at most $2n/\beta$ products. Apply the polynomial two-round multiplicative energy extraction of [the completion note, same Cauchy–Schwarz and Balog–Szemerédi–Gowers proof](completion-energy.md). It keeps $\Omega(\beta^D n^2)$ pairs on coordinate sets of multiplicative doubling $O(\beta^{-D})$ for an absolute $D$, with constants independent of $d$. The pencil bound above (and the bounded cost of the exceptional pencils) gives $O_d(\beta^{-2D}n^{5/3})$ lines, so $\beta=O_d(n^{-1/(9D)})$. Restore all colour classes to obtain part 2.

## 3. What the second exterior witness changes, and what it does not

These bounds do not use the second external witness: they also apply to a single external point of $B$ on each designated line. One might hope to deduce bounded multiplicative rank directly from the second witness, but the product relation comes from a freely chosen rational coordinate, not from the off-cubic pair. The exact rank argument eliminates the group-structured case only. The least controlled situation is a family with low energy in the chord-completion labels and in the products for every tested coordinate. The two-witness step would need an inverse theorem or a new way to exploit the off-cubic pairs. The recent [four-rich pencil paper](https://link.springer.com/article/10.1007/s00454-026-00884-0) treats four specified one-dimensional families; it does not place the two arbitrary exterior slots here into such families. [Green's Problems 69 and 71](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf) give the wider cubic-extraction context. Direct catalogue and discussion access returned HTTP 403; this is not a complete priority audit.

The script checks the two algebraic obstructions used above: a symmetric nontrivial ratio cannot hold for all ordered pairs of a triple, and a constant product can hold only with equal values. It also verifies a true degree-three factorization exception on the cusp: if $\phi(t)=(t^3-c)/(t-b)$, it is projection from $[1:b:c]$. These checks are illustrative, not a proof of the algebraic incidence bound.

~~~javascript
let checks=0;
for(let x=-12n;x<=12n;x++) if(x)
for(let y=-12n;y<=12n;y++) if(y)
for(let z=-12n;z<=12n;z++) if(z){
  if(x*y===x*z && x*y===y*z && !(x===y && y===z))
    throw Error("product triple");
  if(y===z && y*y===x*z
      && !(x===y && y===z)) throw Error("ratio triple");
  checks+=2;
}
for(let b=-5n;b<=5n;b++) for(let c=-5n;c<=5n;c++) if(c!==b**3n)
for(let u=-9n;u<=9n;u++) for(let v=-9n;v<=9n;v++)
  if(u!==v && u!==b && v!==b){
    const f=(u**3n-c)*(v-b)-(v**3n-c)*(u-b);
    const g=u*v*(u+v)-b*(u*u+u*v+v*v)+c;
    if(f!==(u-v)*g) throw Error("projection factorization");
    checks++;
  }
console.log(checks+" exact checks");
~~~
