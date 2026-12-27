# A local obstruction for the one-edge subdivision of the tetrahedron

Write $`F`$ for $`K_4`$ with one edge subdivided once. In a copy of $`F`$ an edge $`xy`$ has two distinct common neighbors $`b,c`$, and $`b,c`$ have a common neighbor other than $`x,y`$. Extra edges are allowed. Call $`xy`$ with the two pages $`b,c`$ a diamond. Call that diamond bad if it has such an extra common neighbor.

**Theorem.** For each integer $`g\ge4`$ there is a constant $`\epsilon>0`$ and there are $`F`$-free graphs of arbitrarily large order $`n`$ in which every vertex $`v`$ satisfies

```math
 d(v)\ge n^\epsilon,\qquad
 \alpha(G[N(v)])\le n^{-\epsilon} d(v),\qquad
 \operatorname{girth}(G[N(v)])>g.
```

Here $`N(v)`$ is the open neighborhood. In particular every neighborhood has chromatic number at least $`n^\epsilon`$. The examples can be taken with maximum degree at most three times the minimum degree.

For [Erdős 567(iii)](https://www.erdosproblems.com/567), one way to get a linear Ramsey bound would be to find in some large neighborhood an independent set of size comparable to the maximum degree. See the [local argument](https://github.com/1337isnot1337/solved-conjectures/blob/aa7ce3130f60ae8e3998bd921b0de29f742655de/research/erdos-567-ramsey-subdivision/local.md). The theorem rules out that property for general $`F`$-free graphs, even when the neighborhood graphs have large girth. It gives **no upper bound of the required order on the independence number of the whole graph**. The [Ramsey problem](https://github.com/1337isnot1337/solved-conjectures/issues/1390) remains open here.

We first make the graph induced on a neighborhood have many edges on each moderately large subset. A product of reflections ensures that two typical pages constrain *all* their possible common neighbors. One exceptional type of pair is unavoidable in this product. A random graph cover separates these pairs while retaining enough edges in every neighborhood.

## 1. Words and their products

Fix $`g`$. Let $`a`$ tend to infinity through powers of two, put $`K=2^a`$ and $`r=2048ga`$. Use the sixteen reflections

```math
 z\longmapsto b_i-z\quad\text{on }\mathbb Z/32768\mathbb Z,
 \qquad b_i=32i^2+i,\qquad 1\le i\le16 .
```

The ordered products of two different reflections are all distinct and are translations other than the identity. Indeed the differences $`b_i-b_j`$ lie between $`-8192`$ and $`8192`$. Modulo 32 a difference determines $`i-j`$, and then for $`i\ne j`$ it determines $`i+j`$. The group of maps $`z\mapsto\pm z+b`$ has order $`2^{16}`$.

Let $`\mathcal G`$ be the direct product of $`4r`$ copies of this group. Write $`\mathcal V`$ for the set of words with exactly $`2r`$ nonidentity positions, each one of our sixteen reflections. All words in $`\mathcal V`$ are involutions. Put

```math
 N=|\mathcal V|=\binom{4r}{2r}16^{2r},\qquad
 D=\binom{2r}r^2 16^r .
```

The graph $`\Gamma`$ on $`\mathcal V`$ joins $`b,c`$ if $`bc\in\mathcal V`$. This requires the supports to meet in exactly $`r`$ places and the words to agree there. These conditions suffice, and then $`bc=cb`$. The degree is $`D`$. Color such an edge by $`u=bc`$. Each color $`u`$ gives a matching with $`D/2`$ edges, pairing each $`b\in N_\Gamma(u)`$ with $`ub`$.

For $`A\subseteq\mathcal V`$ form the Cayley graph on $`\mathcal G`$ with edges $`x,xu`$ for $`u\in A`$. Its neighborhood at the identity induces precisely the graph $`L`$ on $`A`$ formed from $`\Gamma[A]`$ by keeping just the edges whose color is in $`A`$. All other neighborhoods are translates. In particular $`\deg_L(u)`$ counts the pages at $`1,u`$.

## 2. Many edges in moderately large subsets

Set $`\delta=K^{-1/8}`$. We first show that for all sufficiently large $`a`$ every $`W\subseteq\mathcal V`$ of size at least $`\delta N/16`$ spans at least $`K^{-5}ND`$ edges of $`\Gamma`$.

Partition the $`4r`$ positions into $`2a`$ pairs of blocks of size $`r/a`$. Fix a reflection at each position. For every $`a`$-element subset $`I`$ of $`[2a]`$ take the word supported by the first block of each pair indexed by $`I`$ and the second block of each other pair, using the prescribed reflections. Two such words are adjacent if $`|I\cap J|=a/2`$. Indeed they agree in the block choice on $`2|I\cap J|`$ pairs.

An independent family of these subsets has size at most

```math
 2\sum_{i=0}^{a/2-1}\binom{2a}i .
```

To see this, at least half of the family contain some fixed element. For each of those sets $`I`$, take the multilinear polynomial over $`\mathbb F_2`$ that sums all squarefree monomials of degrees $`0,\ldots,a/2-1`$ in the variables indexed by $`I`$. At the indicator of $`J`$ its value is

```math
 \sum_{i=0}^{a/2-1}\binom{|I\cap J|}i
 \equiv\binom{|I\cap J|-1}{a/2-1}\pmod2 .
```

This follows by Pascal's identity since the intersection is nonempty. The value is one precisely when $`a/2`$ divides $`|I\cap J|`$. Indeed use $`(1+X)^{a/2}=1+X^{a/2}`$ in characteristic two and reduce the exponent $`|I\cap J|-1`$ modulo $`a/2`$ to find the coefficient of $`X^{a/2-1}`$. Thus the evaluation matrix on the subfamily is the identity. Counting the available monomials proves the bound.

The sum without the factor two is at most $`3^{a/2}(1+1/3)^{2a}`$, by weighting its terms by $`(1/3)^i`$. Since $`\binom{2a}a\ge4^a/(2a+1)`$, the independent fraction is $`o(\delta)`$. Now randomize the partition by a uniform permutation of positions and randomize the reflections independently and uniformly. Each word is uniform on $`\mathcal V`$, and each specified edge is uniform on the edges of $`\Gamma`$, by the support and agreement description. The expected fraction in $`W`$ is at least $`\delta/16`$. With probability at least $`\delta/32`$ the fraction exceeds the independent fraction. There are at most $`2^{4a}=K^4`$ possible edges in the sample. The union bound gives

```math
 \frac{\delta}{32}\le K^4\frac{2e_\Gamma(W)}{ND},
```

which implies the assertion.

## 3. Sampling both endpoints and colors

Put

```math
 \lambda=K^{128g},\quad p=\sqrt{\lambda/D},\quad
 d=pN,\quad h=K^{16},\quad p_0=p/h.
```

The binomial formulas give $`D\ge 2^{8r}/(2r+1)^2`$ and $`N\ge 2^{12r}/(4r+1)`$. In particular $`p=o(1)`$, $`d\ge 2^{7r}`$ for large $`a`$, and $`\log N=O_g(a)`$. Independently for each word, assign it to any specified one of $`h`$ classes with probability $`p_0`$ each, and otherwise leave it out. Let $`A`$ be the union of the classes. We claim that with probability tending to one,

```math
 \begin{gathered}
 |A|=(1+o(1))d,\qquad \Delta(L)\le 2\lambda,
 \\ e_L(S)\ge K^{-41}d\lambda
 \qquad(S\subseteq A,\ |S|\ge\delta d).
 \end{gathered}
 \tag{1}
```

The size follows from binomial concentration. At each possible color $`u`$ the number of retained pairs in its matching, testing just the endpoints in $`A`$, has distribution $`\operatorname{Bin}(D/2,p^2)`$. Twice that count bounds the degree in $`L`$ at $`u`$ if selected. Similarly for any single class $`B`$, the count of pairs of a given color inside $`B`$ has distribution $`\operatorname{Bin}(D/2,p_0^2)`$. The Chernoff bound and a union bound suffice for the degree claim and give simultaneously

```math
 |B|\le 2p_0N,\qquad
 \text{at most } p_0^2D\text{ pairs of any one color in } B.
 \tag{2}
```

Here $`p_0^2D=\lambda/h^2`$ grows faster than $`\log(Nh)`$.

We next show that, with probability tending to one, in every class $`B`$,

```math
 e_\Gamma(U)\ge K^{-8}p_0^2ND
 \qquad(U\subseteq B,\ |U|\ge\delta p_0N).
 \tag{3}
```

Otherwise discard from a violating $`U`$ vertices of induced degree greater than $`K^{-7}p_0D`$. Their number is at most $`2K^{-1}p_0 N`$. The remaining set $`R`$ has at least $`\delta p_0N/2`$ points and maximum induced degree at most $`K^{-7}p_0D`$.

Start with $`W=\mathcal V`$. While $`|W|\ge\delta N/16`$, remove a maximum-degree vertex of $`\Gamma[W]`$, breaking ties in a fixed order. If it is in $`R`$, record it and remove its remaining neighbors as well. By Section 2 each recorded vertex removes at least $`K^{-5}D`$ neighbors. Hence at most $`K^5N/D`$ vertices are recorded and at most

```math
 (K^5N/D)(1+K^{-7}p_0D)=o(\delta p_0N)
```

members of $`R`$ are removed in all. The final $`W`$ is determined by the set of recorded vertices, since one can replay the rule. It contains at least $`\delta p_0N/4`$ points of $`B`$.

For a fixed final $`W`$ the expected number of class members is at most $`\delta p_0N/16`$. The probability of the preceding excess is at most $`\exp(-c\delta p_0N)`$ for some absolute $`c>0`$, by the binomial tail bound. The logarithm of the number of possible records is $`O((1+K^5N/D)\log N)=o(\delta p_0N)`$ since $`p_0D=\sqrt{\lambda D}/h`$. This also absorbs the union over $`h`$ classes, proving (3).

Fix a class and reveal only its membership set $`B`$, with (2) and (3) for that class. Conditional on $`B`$, the words outside belong to $`A`$ independently with probability $`(p-p_0)/(1-p_0)\ge p/2`$ for large $`a`$. For a fixed $`U`$ as in (3), weight each color by the number of its pairs in $`U`$, so that the weights are bounded by $`p_0^2D`$. Colors in $`B`$ are already kept. The weight of kept colors has expectation at least $`p e_\Gamma(U)/2`$. The probability that the weight is below $`p e_\Gamma(U)/4`$ is at most

```math
 \exp\!\left(-c\,\frac{p e_\Gamma(U)}{p_0^2D}\right)
 \le\exp(-c K^{-8}d)
```

for an absolute $`c>0`$, by the lower tail bound for independent variables scaled to $`[0,1]`$. There are at most $`2^{2d/h}`$ choices of $`U`$. The union bound still tends to zero over all classes. Any $`S`$ in (1) has such an intersection $`U`$ with some class. Its retained edges number at least

```math
 \tfrac14 p K^{-8}p_0^2ND
 =\frac{K^{-8}}{4h^2}d\lambda \ge K^{-41}d\lambda,
```

as claimed.

## 4. Controlling the other common neighbors

Consider a diamond in the Cayley graph with central edge $`1,u`$. The pages $`b,c`$ are distinct neighbors of $`u`$ in $`L`$. We call them partners if $`c=ub`$. In this case their product is $`u`$, which can have many factorizations into words from $`A`$. We treat these pairs in the next section.

For all other diamonds the five words $`u,b,ub,c,uc`$ are distinct and must all be selected. Also, the common neighbors of $`b,c`$ in the Cayley graph correspond bijectively to the ordered factorizations

```math
 bc=vw,\qquad v,w\in A .
```

Indeed the common neighbor is $`bv=cw`$. The given neighbors $`1,u`$ correspond to the pairs $`(b,c)`$ and $`(ub,uc)`$.

For a fixed $`u\in\mathcal V`$, take $`b,c`$ independently uniformly in $`N_\Gamma(u)`$ before sampling any words. Each uses $`r`$ positions of the support of $`u`$ with its prescribed reflections, and $`r`$ positions outside with independent uniform reflections. Let $`x`$ and $`y`$ be the respective sizes of the overlaps inside and outside the support. They are independent and each has probabilities

```math
 \Pr(x=i)=\frac{\binom ri^2}{\binom{2r}r}.
```

Among the $`y`$ outside overlaps let $`j`$ count agreements. Given the supports this count has distribution $`\operatorname{Bin}(y,1/16)`$. We have

```math
 \Pr(j=y)=\mathbb E 16^{-y}\le (2r+1)(25/64)^r .
 \tag{4}
```

Indeed $`\sum_i\binom ri^2 16^{-i}\le(1+1/4)^{2r}`$. When $`j<y`$, at one position $`u`$ has identity and $`b,c`$ have different reflections. Every factorization in $`\mathcal V`$ must have that very ordered pair there, by uniqueness of the nonidentity translation. Among the five already selected words, only $`b,ub`$ can thus be a first factor and only $`c,uc`$ a second. Using even one of them fixes the other, giving just the two known factorizations. Any further one uses two fresh distinct words, since $`bc\ne1`$.

Write $`M`$ for the number of factorizations in the full $`\mathcal V`$. There are $`4r-2x-2y`$ positions with a single reflection in the product, which can be assigned to either factor. At $`y-j`$ positions the two reflection labels are forced. At the other $`2x+y+j`$ positions the factors coincide. They must have a common reflection in exactly $`x+j`$ of these, by counting their total support sizes. Thus

```math
 M\le 2^{4r-y+j}16^{x+j}.
```

Averaging, and using $`\mathbb E(32^j\mid x,y)=(2+15/16)^y\le3^y`$, gives

```math
 \frac{\mathbb E M}D
 \le (2r+1)^2\mathbb E[16^{x-r}(3/2)^y]
 \le (2r+1)^3 (75/128)^r .
 \tag{5}
```

Here $`r-x`$ has the same law as $`y`$.

Count bad diamonds at the identity with nonpartner pages, allowing an ordering of the pages. For each candidate we pay $`p^5`$ for the five words, then bound the conditional probability of an extra common neighbor by one when $`j=y`$, and by $`p^2M`$ otherwise. We can average these nonnegative bounds over *all* choices of $`b,c`$ for each $`u`$. By (4) and (5) the expected count is at most

```math
 ND^2p^5\big(\Pr(j=y)+p^2\mathbb E M\big)
 \le d\lambda^2(1+\lambda)2^{-r/2}
 =o(K^{-200}d)
```

for large $`a`$. Both exponential bases in (4) and (5) are below $`2^{-1/2}`$. Choose a realization satisfying (1) and with at most $`K^{-150}d`$ such bad diamonds at the identity, by Markov's inequality. Translation gives the same bound at each vertex.

## 5. Separating the partner pages

Take a random $`t`$-sheeted graph cover of this Cayley graph, where

```math
 t=K^{128g-64},\qquad \ell=\lambda/t=K^{64}.
```

Replace each vertex by $`t`$ vertices and each base edge by a uniform perfect matching between the two fibers, independently across base edges. Write $`n_0=t|\mathcal G|`$ for the order. The degree is $`|A|`$ and $`\log n_0=O_g(a)`$.

Fix a lifted vertex and expose the matchings at its base vertex. This identifies its neighbors with the vertices of $`L`$. The edges between them now form an independent $`1/t`$-sample of $`L`$, since they use distinct unexposed matchings. Consequently with probability tending to one the following hold at every vertex.

* The induced neighborhood has maximum degree at most $`4\ell`$.
* Each subset of at least $`\delta d`$ neighbors spans at least $`K^{-41}d\ell/2`$ edges.

For the first assertion use the Chernoff upper tail at twice the upper bound $`2\ell`$ for the mean, then sum over at most $`n_0|A|`$ degrees. For the second use (1) and the lower tail at half the mean, summing over at most $`n_0 2^{|A|}`$ subsets. The exponent in the latter tail is at least a constant times $`K^{23}d`$.

We mark edges for deletion as follows, testing all conditions in the original lift.

1. Mark the lifts of all central edges of bad nonpartner diamonds. The number marked this way is at most $`n_0 K^{-150}d`$.
2. Mark the central edge of each surviving partner diamond, regardless of extra common neighbors. At a lifted vertex there are at most $`|A|\lambda`$ candidate pairs with a specified central neighbor, summed over that neighbor. Indeed each of at most $`|A|`$ choices has at most $`2\lambda`$ pages and these come in pairs. Given the matchings at the vertex, both edges from the lifted central neighbor to these two pages must survive the sample of $`L`$. The expected number of marks is at most $`n_0|A|\lambda/t^2`$.
3. For every cycle of length $`3\le j\le g`$ in an induced neighborhood, mark one of its cycle edges. The expected number of marks is at most
   $`n_0|A|\sum_{j=3}^g(2\lambda)^{j-1}t^{-j}`$.
   Indeed, in $`L`$ we can choose a starting point and at most $`2\lambda`$ choices for each of the next $`j-1`$ steps. All $`j`$ different edges of a cycle must survive.

Since $`\lambda/t^2=K^{128-128g}`$ and $`\ell^g/\lambda=K^{-64g}`$, the total expectation is $`o(n_0dK^{-100})`$. We can satisfy the two neighborhood estimates and have at most $`n_0 d K^{-100}`$ marked edges simultaneously.

Deleting those edges destroys every $`F`$. Indeed a copy in a cover projects injectively on its five vertices, because they are pairwise at distance at most two in the copy and the projection is injective on each closed neighborhood. Its central edge would be marked by rule 1 or 2. Each remaining neighborhood is a subgraph of the original one and has no cycle of length at most $`g`$.

## 6. Discarding the few damaged neighborhoods

Each marked edge lies in at most $`4\ell`$ original triangles by the first neighborhood estimate. Thus at most $`4\ell n_0 d K^{-100}`$ incidences of a marked edge *inside* an original neighborhood occur in total. Discard every vertex with at least $`K^{-41}d\ell/2`$ marked edges inside its original neighborhood. There are at most $`8n_0 K^{-59}`$ such vertices.

Any independent subset of a remaining neighborhood was a subset of the original neighbors. All its original internal edges must have been marked, since discarding other vertices cannot remove any of these edges. The second neighborhood estimate therefore bounds its size by $`\delta d`$.

The graph still has $`(1-o(1))n_0d/2`$ edges and maximum degree $`(1+o(1))d`$. Repeatedly discard vertices of current degree less than $`2d/5`$. This removes at most $`2n_0d/5`$ further edges, leaving a nonempty graph of minimum degree at least $`2d/5`$ and maximum degree at most three times its minimum. All the upper bounds on neighborhood independence numbers persist under induced subgraphs. The order $`n`$ lies between $`2d/5`$ and $`n_0=K^{O_g(1)}`$, and the independence ratio in each neighborhood is at most $`(5/2)K^{-1/8}`$. This proves the theorem for some $`\epsilon=\epsilon(g)>0`$.
