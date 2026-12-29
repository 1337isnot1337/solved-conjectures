# Binary shift sets and Ramsey size linearity

**Different restrictions.** [Yi Yu’s preprint](https://zenodo.org/records/24701922/files/ext_erdosproblems_567_ii_sc_ext2.pdf#page=1) proves linearity for target graphs with a partition and a mixed bound on earlier neighbours in an ordering. Here the restriction is on the binary shift construction of the red graph. Both results concern [Erdős 567(ii)](https://www.erdosproblems.com/567).

[Issue 1574](https://github.com/1337isnot1337/solved-conjectures/issues/1574)
tracks [Erdős 567(ii)](https://www.erdosproblems.com/567). Does a
constant $`C`$ satisfy $`R(K_{3,3},G)\le C e(G)`$ for every nonempty
simple graph $`G`$ without isolated vertices? See
[Erdős, p. 177, following (15)](https://revistas.usp.br/resenhasimeusp/article/download/74798/78366/0#page=13)
and [Erdős, Faudree, Rousseau and Schelp, Question 2](https://doi.org/10.1017/S096354830000078X).

**Partial result.** A natural way to make a dense red graph is to take
a union of algebraic incidence graphs, then restrict the vertices or
edges to eliminate $`K_{3,3}`$. On a set of $`N`$ points over a binary
field of size $`q`$, use any edges satisfying
$`u+v+xy\in R`$ between $`(x,u)`$ and $`(y,v)`$, with $`|R|=r`$.
If $`N\ge qr^2`$ and $`r\le q^{1/5}`$, the complement always contains
every opponent as above with at most $`N/65536`$ edges. For fourth
powers the range extends to $`2r\le q^{1/4}`$.

[Proof and explicit constants](PROOF.md) · [Finite checks](check_shifts.py)

## Projective norm graphs

A [second argument](NORM.md) concerns a different family of
$`K_{3,3}`$-free graphs, the projective norm graphs $`G_{q,3}`$.
A cover by sets inducing matchings and isolated vertices gives
independent sets even after vertex deletions. For any prime power
$`q`$ it rules out counterexamples coming from arbitrary subgraphs
on $`N\ge q^2`$ vertices. A trace identity gives the order requested
in the $`t=3`$, even-field case of Mubayi and Williford's problem.

## Shifted norm graphs

The [shifted construction](SHIFTED.md) changes the norm equation by one and removes two exceptional layers. Over every odd field of order $`q\ge5`$ it gives a $`K_{3,3}`$-free graph with about $q^3$ vertices and degree about $q^2$. Every independent set in an affine hyperplane of its four-dimensional representation has size $`O(q^{15/8})`$. In particular the preceding cover method cannot work with these sections. The [sparse opponents](SHIFTED.md#6-sparse-opponents-forcing-dispersed-images) have $`o(q^3)`$ edges and force each blue embedding, if one exists, to spread over a growing number of sections. See the [finite checks](check_shifted.py). This still leaves the unrestricted question open.

## Why these graphs are relevant

Let $`R`$ be a transversal of an additive subgroup $`H`$ of index $`r`$.
On $`F\times H`$ use all the permitted edges. For each pair of first
coordinates the rule pairs the two fibers bijectively, ignoring loops.
The graph therefore has degree $`q`$ or $`q-1`$ on $`q^2/r`$ vertices.
The following sufficient condition rules out $`K_{3,3}`$. Form

```math
U=\{(b+a,c+a):a,b,c\in R\}.
```

Require that every affine line of slope other than zero, one or infinity
contains at most two points of $`U`$. Indeed, the three first coordinates
$`x_1,x_2,x_3`$ on one side of a putative copy must be distinct by
the pairing property, as must the three $`y_j`$ on the other side.
Writing the offsets on the first side as $`u_i`$, the three points

```math
\bigl(u_2+u_1+(x_2+x_1)y_j,\ u_3+u_1+(x_3+x_1)y_j\bigr)
```

belong to $`U`$ by adding the first adjacency equation in each column
to the other two. They are distinct and lie on a forbidden line.

There are even examples in which the transversal affinely spans the
entire field over the binary field. Choose a representative of each
coset independently and uniformly. For any assignment of the $`r`$
labels to a three-by-three array, write $`c_{ij}`$ for the corresponding
indeterminates, reusing one indeterminate per label. Put

```math
D_{ij}=c_{ij}+c_{1j}+c_{i1}+c_{11}\qquad(i,j\in\{2,3\}).
```

If an assignment gives a copy then after evaluation
$`D_{ij}=(x_i+x_1)(y_j+y_1)`$. In particular the four forms are
nonzero, distinct along rows and columns, and the determinant vanishes.
Under the nonzero and distinctness conditions the determinant is a
**nonzero polynomial**. Otherwise the linear form $`D_{22}`$ divides
$`D_{23}D_{32}`$, so it divides one of these forms. Proportional
nonzero forms with coefficients zero and one are equal here, a
contradiction. The polynomial zero bound on a product of sets of size
$`q/r`$ gives failure probability at most $`2r/q`$ per array. This
bound follows by induction on the number of variables, conditioning
first on whether the leading coefficient in the last variable vanishes.
Thus the probability of any copy is at most $`2r^{10}/q`$.

Any nonzero binary functional vanishing on $`H`$ is nonconstant on
the transversal. For a functional nonzero on $`H`$, constancy has
probability $`2^{1-r}`$. Hence the probability of failure of either
requirement is at most $`2r^{10}/q+q2^{1-r}`$, which tends to zero,
for instance when $`q=2^{11j}`$ and $`r=2^j`$ with $`j\to\infty`$.
Consequently one cannot dispose of all these examples by finding a
nonzero functional constant on $`R`$. The independent sets in the
proof instead use small product sets and a translating term depending
on the first coordinate.

## Checks and scope

Run `python3 check_shifts.py`. At field order 16 the script checks
independence and pointwise coverage across 2,112 and 1,920 retained
samples for two choices of subspaces. It checks the line criterion
at order 64 and counts 39,378,496 distinct triples of points with
a common neighbor in the corresponding graph on 1,024 vertices,
checking multiplicity at most two. That finite transversal is
nonlinear. The spanning assertion above is asymptotic.

The [issue](https://github.com/1337isnot1337/solved-conjectures/issues/1574)
records the source search and its limitations. Background includes
[Mubayi and Williford](https://doi.org/10.1002/jgt.20251) on large
independent sets in polarity and norm graphs, and
[Hng, Ji and Lamaison, Question 3](https://arxiv.org/abs/2603.25453)
on Ramsey size linearity. A December 11, 2026 search on binary shifts,
Sidon spaces, transversals and independence bounds found no matching
multiple-shift embedding statement. The single-shift scale is classical.
This research note has been self-checked only. There is no Lean proof
or independent review. The unrestricted question remains open here.
