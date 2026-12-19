# How binary dissociation controls the size of every wider digit box

Fix an indexed list $`a_1,\ldots,a_n`$ in an abelian group. Let $`Y`$ be its number of ordinary binary subset sums, and $`b`$ the maximum number of sites with all binary sums distinct. For integers $`Q_i\ge2`$ let $`S(\mathbf Q)`$ be the sums with digit $`i`$ in $`\{0,\ldots,Q_i-1\}`$. There is a **single** downward-closed family $`\mathcal D`$ of exactly $`Y`$ sets of sites, all dissociated, for which

```math
             |S(\mathbf Q)|\le \sum_{D\in\mathcal D}\prod_{i\in D}(Q_i-1) .     \tag{1}
```

Consequently a common alphabet of size $`Q\ge2`$ gives

```math
 |S(Q)|\le \min\!\left(Y(Q-1)^b,\ \sum_{j=0}^b\binom nj (Q-1)^j\right).           \tag{2}
```

In particular enlarging every binary alphabet to width $`Q`$ adds at most $`b\ln(Q-1)`$ to the log support. The exponent is uniform in the ambient prime, the order of the multiplier, and the number of sites. The rank bound can be used alongside the earlier comparison $`|S(Q)|\le Y^{\log_2 Q}`$.

## Counting the binary faces of a representative family

Take the lexicographically first binary word at every binary sum. Let $`\mathcal B`$ be the family of these $`Y`$ words. Choose the same lexicographic rule in every wider box. To a chosen wider word $`u`$ assign a binary face. Fix coordinate $`i`$ to zero when $`u_i=0`$, fix it to one when $`u_i=Q_i-1`$, and free it otherwise. Every binary vertex $`v`$ of the face belongs to $`\mathcal B`$. Indeed if a smaller binary word $`v'`$ has the same sum then $`u-v+v'`$ is feasible in the wider box, lexicographically smaller, and has the same sum as $`u`$.

For a family $`B`$ write $`c_I(B)`$ for the number of complete binary faces in it with free coordinates exactly $`I`$. A given face can account for at most $`\prod_{i\in I}(Q_i-2)`$ wider words. We may simultaneously increase all the $`c_I`$ by compressing downwards in the coordinates. To check this, let $`B_0,B_1`$ be the two slices in a coordinate. Compression replaces them by their union and intersection, respectively. The count for a face free in that coordinate is unchanged, since it depends only on the intersection. For a direction set omitting that coordinate, each face in either old slice lies in the union, and each face counted in both also lies in the intersection. This proves the increase. Compress once in each coordinate in any fixed order. Previously acquired downward closure persists, and the final downset $`\mathcal D`$ has size $`Y`$.

Compression cannot increase the number of projected words on any given coordinates. For projection forgetting the compressed coordinate there is no change. A projection retaining it has zero slice equal to the union of its two former slices and one slice contained in their intersection. Consequently if $`D\in\mathcal D`$, then the projection of $`\mathcal B`$ on $`D`$ must already have been the full cube. Such a set is dissociated. Two different equal-sum patterns on it would allow the later pattern to be replaced by the earlier one in any representative that exhibits it.

In a downset every face is determined by its greatest vertex $`D`$ and its free set $`I\subseteq D`$. Summing the face weights over $`I\subseteq D`$ gives $`\prod_{i\in D}(1+(Q_i-2))`$. This proves (1), including binary sides, and (2) follows by counting or by bounding the weight of each member. As an example, take several copies of each independent coordinate vector in $`\mathbb Z^b`$. The downset consisting of choices of at most one site in each coordinate class gives equality in (1) for every choice of widths, and the degree $`b`$ of (2) is attained as $`Q`$ grows.

The cardinality-only comparison also follows from (1). If the two slices of a downset have sizes $`a\ge c`$, induction bounds its weighted sum by $`a^v+(Q-1)c^v`$ with $`v=\log_2 Q`$. This is at most $`(a+c)^v`$ since $`((1+t)^v-1)/t^v`$ decreases to $`2^v-1=Q-1`$ on $`0<t\le1`$. The empty-slice case is immediate.

The restriction $`Q_i\ge2`$ matters for a single family valid for all boxes. If width one were allowed, putting width two precisely on a dissociated set would force that set into the downset. For the integer list $`1,2,3,4`$ there are eleven binary sums and thirteen dissociated sets, counting the empty set. Any erased coordinates can instead be omitted before applying (1).

## A vector with controlled support and translation energies

At site $`i`$ give digit $`j`$ mass $`2\sin^2(\pi(j+1)/(Q_i+1))/(Q_i+1)`$ for $`0\le j\lt Q_i`$. Push the product measure forward by addition and let $`f`$ be the square root of the resulting law. It is a unit vector supported on the set in (1). The affinity with translation by $`a_i`$ satisfies

```math
        1-\langle f,\tau_{a_i}f\rangle
               \le 1-\cos(\pi/(Q_i+1))\le \frac{\pi^2}{2(Q_i+1)^2}.                \tag{3}
```

Before projection the affinity equals the cosine, by the sine eigenvector on the digit path. Pushing the measures forward can only increase their affinity by Cauchy–Schwarz on each fiber. Similarly uniform digits give total variation defect at most $`1/Q_i`$ at each jump, by comparing with a unit shift before projection.

For the symmetric walk giving equal weight to the $`2n`$ signed jumps write $`\lambda_*(k)`$ for the least Dirichlet Rayleigh quotient on vectors supported on at most $`k`$ sites, and $`\Phi_*(k)`$ for the least conductance of sets of that size or smaller. For $`Y\le k`$ and $`b\ge1`$ choose $`Q=1+\lfloor(k/Y)^{1/b}\rfloor`$. By (2) the support has size at most $`k`$, so

```math
      \lambda_*(k)\le\frac{\pi^2}{2}(Y/k)^{2/b},\qquad
      \Phi_*(k)\le (Y/k)^{1/b}.                                                   \tag{4}
```

For conductance, average the directional translation defects of the uniform digit law and integrate the boundaries of its level sets. One nonempty level has conductance at most $`1/Q`$. This explains how ordinary binary rank bounds the cost of producing almost invariant vectors at an individual multiplier. In particular, at $`n\asymp\ln p`$, a sublinear rank $`b=o(n)`$ implies $`\ln Y=o(n)`$ by the binary Sauer bound. For every fixed $`0<\eta<1`$ the corresponding bounds at size $`\lfloor p^\eta\rfloor`$ are $`p^{-(2\eta-o(1))/b}`$ and $`p^{-(\eta-o(1))/b}`$ up to absolute constant factors. Since $`b=o(\ln p)`$, both tend to zero. A uniform linear lower bound on the binary rank at the required prime multipliers remains open.

## Starting with any smaller digit box

Fix initial widths $`h_i\ge2`$, and let $`Y_{\mathbf h}`$ be the number of their sums. There is a downward-closed family $`B'`$ of $`Y_{\mathbf h}`$ smaller words such that for **all** integers $`Q_i\ge h_i`$,

```math
 |S(\mathbf Q)|\le \sum_{v\in B'}\prod_{i:v_i=h_i-1}(Q_i-h_i+1).                \tag{5}
```

For each $`v`$ in this family all smaller-alphabet sums on its top coordinates $`\{i:v_i=h_i-1\}`$ are distinct. In particular, for common widths $`Q\ge h`$, if $`b_h`$ is the largest number of sites supporting distinct $`h`$-digit sums and $`Y_h`$ is their full-window support size, then $`|S(Q)|\le Y_h(Q-h+1)^{b_h}`$.

For a canonical wide word $`u`$, every smaller word in the product of the intervals $`I_{u_i}=[\max(0,u_i-Q_i+h_i),\min(u_i,h_i-1)]\cap\mathbb Z`$ must be canonical. Replacing it by an earlier representative would again lower $`u`$. In coordinate $`i`$, replace each section of the smaller family by the initial segment of the same size. Fix the other wide digits and intersect the smaller sections obtained over their required intervals. If this intersection $`A`$ is proper, it contains at most $`|A|`$ of the intervals $`I_t`$ counted by their labels. Indeed, choose a missing digit $`e`$. The intervals below it inject into $`A`$ by $`t\mapsto t`$; those above it inject by $`t\mapsto t-Q_i+h_i`$ with image above $`e`$. A full intersection admits all $`Q_i`$ labels. After compression the intersection is an initial segment of size at least $`|A|`$, attaining the appropriate one-dimensional count. Thus compression never decreases the number of admissible wider words. After every coordinate has been compressed, admissibility just asks whether the vertex with coordinates $`\min(u_i,h_i-1)`$ belongs to the downset. Counting its preimages proves (5). Compression cannot increase any coordinate projection size, since unions of sections become unions of initial segments of the same respective sizes. A full projection on the top sites must therefore have been full in the original canonical family, which proves the injectivity assertion there.

## Independent sites for wide digits at the original prime

Take $`n=\lceil\log_2p\rceil`$, powers of $`x`$ of order with $`\varphi(\mathrm{ord}_p x)\gg n`$, and write $`E`$ for the negative logarithm of the largest ordinary fair binary atom. If $`E=o(n)`$, then for every integer alphabet $`h\ge2`$ with $`\ln h=o(n/E)`$, a single nontorsion algebraic unit $`\alpha`$ reducing to $`x`$ satisfies

```math
      \deg(\alpha)\le(1+o(1))b_h,\qquad \ln M(\alpha)\le(1+o(1))E/n .          \tag{6}
```

The sites and the modular quantities in this statement all belong to the original window. In particular there exist at least $`\exp(c(n/E)^{1/3}\ln(2+n/E))`$ sites on which **all** $`h`$-digit sums are distinct, by Dobrowolski's lower bound and (6). [Dobrowolski's theorem](https://doi.org/10.4064/aa-34-4-391-401)

Here is the proof, valid more generally whenever $`E=o(n)`$ and $`S_h=\ln Y_h=o(\ln p)`$. The binary rank $`b_2`$ satisfies $`b_h\le b_2\le E/\ln2`$ by conditioning off a dissociated set. The binary Sauer bound gives $`\ln Y_2=o(n)`$ and (2) gives $`S_h\le\ln Y_2+b_2\ln(h-1)`$, so the displayed hypothesis on $`h`$ suffices. Put $`L=\ln p`$, $`G=(L-S_h)/b_h`$ and $`\theta=\max(\sqrt{S_h/L},G^{-1/2})`$. Here $`b_h\ge1`$ since $`h<p`$ whenever $`Y_h<p`$, and $`G\to\infty`$. Take $`Q=h-1+\lfloor e^{\theta G}\rfloor`$. Equations (3) and (5) give a unit vector with entropy at most $`s=S_h+\theta(L-S_h)\sim\theta L`$ and energy at most $`\lambda=K e^{-2\theta G}`$ for an absolute $`K`$. Thus $`\ln(s/(n\lambda))\sim2\theta G`$. The degree bound from the entropy and energy estimate gives $`d\le(1+o(1))L/G=(1+o(1))b_h`$. Its marked factor is a nontorsion unit under the order assumption here. [Joint degree and measure bound](what-an-almost-invariant-vector-costs-in-degree-and-mahler-measure.md)

For this same factor the projection lattice has cutoff $`w=\theta G-O(1)`$. Each modular binary fiber sees at most $`\exp(K'n(1+w)e^{-2w})`$ native values by Gaussian counting in the projected binary cube. Since $`n/b_h\asymp G`$ and $`w\ge\sqrt G-O(1)`$, this log multiplicity is $`o(E)`$. The largest native atom consequently has exponent at most $`(1+o(1))E`$. For its log measure $`H`$ the finite native atom bound has exponent at least $`nI(H)`$, with $`I`$ increasing and $`I(H)/H\to1`$ at zero. This proves the second assertion of (6) without changing the marked factor. [Projected cube count and native atom bound](binary-growth-from-the-order-or-a-moving-rational-return.md#lifting-with-the-observed-atom)
