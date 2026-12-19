# Independent bisection signs at a private zero of a cubic five-flow

Let $`G`$ be a connected simple cubic graph of girth at least eleven. Suppose $`e=uv`$ is not a bridge and admits an $`\mathbb F_5`$ circulation with exact zero set $`\{e\}`$. Write $`h=|V(G)|-2`$. Among the circulations with this same zero there are **more than $`\exp(0.006h)`$ distinct sign bisections on the other $`h`$ vertices**. There is a single set of more than $`h/1500`$ of those vertices on which **every** assignment of signs extends. The signs are the actual signs of the integer divergences obtained from the odd representatives $`\{-3,-1,1,3\}`$ of the nonzero residues. Each sign occurs $`h/2`$ times in a bisection.

Consequently, in a hypothetical smallest five-flow counterexample, fix *any* edge $`e`$, a private flow there, and any other edge $`g`$. On more than $`(|V(G)|-2)/1500-2`$ original vertices, one can prescribe independently where a private flow at $`g`$ should agree or disagree with that fixed flow at $`e`$. Apply the theorem at $`g`$ and discard the two ends of $`e`$ if present. Both circulations live on the original graph. The remaining compatibility needed to fill a zero involves the currents on edges, beyond these vertex signs. The critical graph hypotheses used here are the known girth bound and the private witness at each edge. [Smallest-counterexample reductions](FULL-FOUR-PORT-RESPONSE.md). [Earlier fixed-bisection obstruction](ALL-PRIVATE-PUNCTURES-OF-A-FIVE-FLOW-BISECTION.md).

## Counting all lifts of an attained boundary

More generally, consider a connected fragment with $`s`$ cubic vertices, $`p`$ incident ports with prescribed nonzero values, and $`m=(3s-p)/2`$ ordinary edges. Suppose the trace is attained. Ordinary currents satisfying conservation form an affine space of dimension $`k=m-s+1`$. Impose further affine equations of rank $`r`$ on this space, preserving at least one nowhere-zero solution. There are at least

```math
              4^{(4(k-r)-m)/3}=4^{(s-3p+8-8r)/6}
              \tag{BS1}
```

physical solutions. Choose $`k-r`$ ordinary edge coordinates giving an affine isomorphism to the parameter space. Vary them over the four nonzero residues. The product of the other $`m-k+r`$ affine edge forms is nonzero somewhere on this grid. Reduce in each variable modulo $`X^4-1`$. The leading monomial in lexicographic order has exponents $`a_i\le3`$ and $`\sum a_i\le m-k+r`$. Induction on the variables, applying the root bound wherever the leading coefficient is nonzero, gives at least $`\prod_i(4-a_i)\ge4^{k-r-\sum a_i/3}`$ nonzero evaluations. This proves (BS1), including cases with no free coordinates. Disjoint patches can be varied independently after fixing the currents on their common boundary edges. [Alon and Füredi, *Covering the cube by affine hyperplanes*](https://doi.org/10.1006/eujc.1993.1011).

Delete $`e`$ and suppress its two degree-two ends. The resulting connected cubic graph $`K`$ has $`h`$ vertices and the same nowhere-zero circulations as the private sector, by putting the current of each new edge along the corresponding path. At most two edges of $`K`$ are new. In particular (BS1) gives at least $`4^{(h+8)/6}`$ such circulations. The old edges of $`K`$ belong to the original girth-eleven graph.

## How two bisections determine the remaining matching problem

At any cubic site of a nowhere-zero circulation $`f`$, the outward residues are two copies of $`a`$ and one of $`-2a`$. Indeed three distinct nonzero residues cannot sum to zero in $`\mathbb F_5`$, and three equal nonzero residues cannot sum to zero either. With odd integer representatives the sum is $`+5`$ or $`-5`$. The two signs recover the repeated value exactly.

| $`a`$ | $`1`$ | $`2`$ | $`3`$ | $`4`$ |
| --- | --- | --- | --- | --- |
| $`\sigma(f)`$ | $`+`$ | $`-`$ | $`+`$ | $`-`$ |
| $`\sigma(2f)`$ | $`-`$ | $`-`$ | $`+`$ | $`+`$ |

Both $`f`$ and $`2f`$ are in the same private sector. Across an edge with repeated values $`a,b`$, the outward contributions have to be opposites. If $`b=-a`$, its two incidences are either both ordinary or both exceptional. Otherwise at most one of the four pairs of choices is possible, as the two one-sided exceptions require the distinct ratios $`b/a=2`$ and $`b/a=1/2`$. Thus a complete repeated-value vector forces all exceptions on nonantipodal edges. A vertex without a forced exception still needs exactly one. Its available edges join it to other such vertices with the opposite repeated value. A perfect matching of this graph chooses both exceptional incidences on its edges and gives one actual circulation. This is a bijection, with parallel edges distinguished. The matching graph is bipartite, componentwise on the value pairs $`\{1,-1\}`$ and $`\{2,-2\}`$. [Physical magnitude and exceptional-incidence rule](ALL-CUBIC-FIVE-FLOWS-BY-MATCHINGS-ON-A-MAGNITUDE-CUT.md).

Condition on which of the at most two new edges of $`K`$ enter this matching. Delete those edges and the endpoints of the selected ones, excluding choices that are inconsistent. Each remaining graph is a subgraph of $`G`$, is bipartite, and hence has girth at least twelve. It has maximum degree at most three. The bound proved below gives at most $`4\exp(0.219h)`$ lifts for any fixed ordered pair of bisections. If $`B`$ is the number of bisections in the private sector, then

```math
              4^{(h+8)/6}\le 4 B^2 e^{0.219h},
              \qquad B>e^{0.006h}.
              \tag{BS2}
```

The strict inequality follows from $`\log(4)/6>0.231`$. For a closed flowable simple cubic graph of girth at least eleven, the same argument holds with $`h`$ the full order and with factor one in place of four on the right.

If a family of binary words on $`h`$ coordinates freely realizes all signs on at most $`d`$ coordinates, its size is at most $`\sum_{j=0}^d\binom hj`$. For completeness, project away the last coordinate. The union of the two fibers has dimension at most $`d`$, and their intersection has dimension at most $`d-1`$ since a shattered set there can be enlarged by the last coordinate. Induction gives the bound. At $`d\le h/1500`$ the binomial sum is at most $`(1+1/2048)^h\,2048^{h/1500}<e^{0.006h}`$. This contradicts (BS2).

The argument also applies to an arbitrary prescribed zero set that is attained. Delete its edges. Conservation leaves positive degrees two and three. Discard isolated vertices and components consisting entirely of degree-two vertices, whose currents can be fixed independently. After suppressing degree-two paths, let $`h>0`$ be the total number of cubic vertices, $`c`$ the number of their components, and $`a`$ the number of new edges representing paths with at least one suppressed site. Every circulation on these cubic components extends across its paths and the discarded components with the original zero set. Apply (BS1) componentwise, and condition on matching membership for the $`a`$ new edges. The number $`B`$ of bisections on the surviving cubic sites satisfies

```math
                    B^2\ge 4^{(h+8c)/6}\,2^{-a}e^{-0.219h}.
```

Each degree-two site is incident to exactly one deleted edge, so $`a`$ is at most twice the size of the zero set. In any sequence with $`h`$ growing and $`a=o(h)`$, more than $`h/1500`$ signs remain independently choosable for all sufficiently large $`h`$. This conclusion concerns every attained zero set in that range.

## A finite-girth upper bound on perfect matchings

A bipartite graph of maximum degree at most three and girth at least twelve, on $`N`$ vertices, has at most $`\exp(0.219N)`$ perfect matchings. First reduce to a cubic graph. Take two copies and join corresponding vertices by as many parallel edges as their degree deficits, calling the added edges new. In the resulting cubic multigraph, if the girth is less than twelve, take the regular binary-vector cover with one distinct unit voltage for every new edge and voltage zero on all old edges. Each shortest cycle meets a new edge and has nonzero voltage. A shortest cycle upstairs of the old girth would project to a cyclically nonbacktracking closed walk of that length, hence to a shortest cycle downstairs, including the case of a parallel pair. Therefore the girth increases. Repeat with all lifts of the new edges still designated as new and with fresh independent voltage labels. The resulting cubic graph is made of $`b`$ disjoint copies of the original graph together with extra edges. Its number of perfect matchings is at least the $`b`$th power of the original count, by taking matchings independently in the copies. This proves the reduction, including disconnected graphs and the empty matching graph.

In a cubic graph of girth at least twelve, let $`x`$ have the uniform distribution on the real roots of its matching polynomial, with multiplicity. Its moment of degree $`2j`$ is the mean number of closed walks of length $`2j`$ from the root in the tree of self-avoiding paths. The path tree agrees with the infinite cubic tree to depth eleven because a nonbacktracking walk of length at most eleven cannot repeat a vertex. Every closed walk of length at most twenty-two in the path tree stays within this depth. Hence the moments $`m_j=\mathbb E x^{2j}`$ for $`0\le j\le11`$ are

```math
  1,\ 3,\ 15,\ 87,\ 543,\ 3543,\ 23823,\ 163719,\ 1143999,
  8099511,\ 57959535,\ 418441191 .
```

The constant term of the matching polynomial has absolute value equal to the perfect matching count. A zero root gives count zero. Otherwise the logarithm of the count divided by the number of vertices is $`\tfrac12\mathbb E\log(x^2)`$. [Abért, Csikvári and Hubai, Theorems 2.1 and 2.2](https://users.renyi.hu/~abert/monomerdimer.pdf#page=4).

Here is a rational certificate for the upper bound. At the six nodes $`z_i=(13,111,281,478,653,764)_i/100`$, let $`P`$ be the degree-at-most-eleven polynomial interpolating both $`\log t`$ and its derivative. The Hermite remainder has the sign of the twelfth derivative of $`\log t`$, which is negative for all $`t>0`$. Thus $`P(t)\ge\log t`$ for every positive $`t`$. Define $`\mathcal E(t^j)=m_j`$, and put

```math
 L_i(t)=\prod_{j\ne i}\frac{t-z_j}{z_i-z_j},\qquad
 K_i(t)=(t-z_i)L_i(t)^2,\qquad
 H_i(t)=L_i(t)^2-2L_i'(z_i)K_i(t).
```

Then $`\mathcal E(P)=\sum_i(\mathcal E(H_i)\log z_i+\mathcal E(K_i)/z_i)`$ lies between $`0.43763`$ and $`0.43765`$. In particular $`\tfrac12\mathbb E\log(x^2)<0.219`$. All coefficients and moment evaluations in this certificate are rational. The linked verifier encloses each logarithm by summing forty terms of $`2\sum_{j\ge0}u^{2j+1}/(2j+1)`$ with $`u=(z_i-1)/(z_i+1)`$ and bounding the geometric remainder. It also checks the table and the matching bijection by direct enumeration. [Exact numerical and physical verification](verify_private_bisection_entropy.py).
