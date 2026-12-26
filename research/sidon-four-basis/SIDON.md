# A minimal Sidon basis of order four with few missing triple sums

OpenAI Codex and Cinna Davis · 26 December 2026

## 1. The result and the open question

For a set $`A`$ of nonnegative integers let $`hA`$ consist of the sums of exactly $`h`$ members of $`A`$, allowing repetitions. Its least order $`G(A)`$ is the least positive $`h`$ for which $`hA`$ contains all sufficiently large integers, or infinity if there is no such $`h`$. A basis of order $`h`$ is minimal at that order if deleting any one member leaves infinitely many integers outside the $`h`$-fold sumset. A set is Sidon if every pair sum determines its unordered pair, including multiplicities.

Can $`3A`$ be cofinite while $`A`$ is minimal at order four? A positive answer would give minimality at both three and four, since any cofinite sumset stays cofinite on adding another copy of a nonempty set. **Three-sum cofiniteness under this minimality condition remains open.** We obtain a single example in which the exceptions have exponent $`1/2`$ and occupy a vanishing proportion of every interval of any fixed positive power length, even after finite deletions.

**Theorem.** There is an infinite Sidon set $`A\subseteq\mathbb Z_{\ge0}`$ containing zero with

```math
|A\cap[0,X]|=X^{1/3+o(1)},\qquad G(A)=4,\qquad
G(A\setminus F)=5
\quad\text{for every nonempty finite }F\subset A.
```

For each finite $`F\subset A`$, now including the empty set, put $`E_F=\mathbb Z_{\ge1}\setminus 3(A\setminus F)`$. Then

```math
|E_F\cap[1,X]|=X^{1/2+o(1)}.
```

For every $`0<\gamma<1`$ there is a $`\delta_\gamma>0`$ such that for all real intervals $`I\subset[Y,2Y]`$ of length $`|I|\ge Y^\gamma`$,

```math
|E_F\cap I|\ll_{F,\gamma} |I|Y^{-\delta_\gamma}.
```

In particular the gaps in each of these triple sumsets are at most $`Y^{o(1)}`$ at height $`Y`$. The matching lower bound for $`|E_F\cap[1,X]|`$ concerns this example alone.

### Background

Erdős and Nathanson asked about simultaneous minimality at two different orders and singled out orders two and three in *Minimal asymptotic bases for the natural numbers*, pp. 154–155, <https://www.theoryofnumbers.com/melnathanson/pdfs/nath1980-42.pdf#page=2>. The general existence question already has a positive answer from AAdityaisme's order-five construction, <https://github.com/AAdityaisme/open-math-problem/blob/54ad63b49fad50ca91f5117bcb874172e3512e50/erdos-881/order5-proof.tex>. For the deduction, see <https://github.com/1337isnot1337/solved-conjectures/blob/908bd177e8197ddb1bd4b648e1edae4bc946c231/results/erdos-nathanson-simultaneous-orders/REVIEW.md#L20>. For the construction for consecutive orders starting at any $`h\ge4`$, see <https://github.com/1337isnot1337/solved-conjectures/blob/908bd177e8197ddb1bd4b648e1edae4bc946c231/results/erdos-nathanson-simultaneous-orders/README.md>.

For two and three, the manuscript *Infinite deletions from strongly minimal additive bases* posted by Svyable states the negative answer in Proposition 12, pp. 15–16, <https://www.overleaf.com/read/dckvqtggbjzn>, indexed at <https://erdosproblems.ai/wiki/library/additive_bases/svyable_2026_infinite_deletions_strongly_minimal_additive_bases/proposition_12>. Bruce Lee proved the stronger result that some infinite deletion from any two-basis preserves order three, <https://github.com/BruceLoveLee000/erdos-lean-proofs/blob/10a88193254999351c81476a304e673291ce1e76/ErdosProofs/Erdos881/K2.lean#L690-L700>.

The remaining consecutive pair is the subject of <https://github.com/1337isnot1337/solved-conjectures/issues/1713>. In Grekos's notation $`N(3)`$ maximizes, over sets with cofinite triple sumset, the minimum finite order after a single deletion. See *Extremal problems about asymptotic bases: a survey*, Section 6, p. 5, <https://zenodo.org/records/8346384/files/a16int2005.pdf#page=5>. Since $`4\le N(3)\le S(3)=5`$, the question asks whether $`N(3)=5`$. For the typical order $`S(3)`$ see <https://github.com/1337isnot1337/solved-conjectures/blob/908bd177e8197ddb1bd4b648e1edae4bc946c231/results/grekos-typical-order/README.md>. The starting order in our theorem is four.

Yan's *Infinite deletions from asymptotic bases*, Lemma 3.2, pp. 6–7, gives a set $`S`$ with $`3S=[3,\infty)\cap\mathbb Z`$ such that every infinite subset of $`S`$ contains a **three-element** set whose deletion destroys order four, <https://arxiv.org/pdf/2612.11282v1#page=6>. The question above requires this loss for **each singleton**.

Pilatte proved that a Sidon set can be an asymptotic basis of order three. We use his method of encoding polynomial residues and separating summands by additional digits. See *A solution to the Erdős–Sárközy–Sós problem on asymptotic Sidon bases of order 3*, p. 2, <https://arxiv.org/pdf/2303.09659#page=2>, Lemma 3.1 on pp. 4–5, <https://arxiv.org/pdf/2303.09659#page=4>, Lemma 4.1 on p. 6, <https://arxiv.org/pdf/2303.09659#page=6>, and Lemma 5.1 on p. 8, <https://arxiv.org/pdf/2303.09659#page=8>. His proof of Lemma 5.3 on pp. 9–10 uses many disjoint triples for each integer, <https://arxiv.org/pdf/2303.09659#page=9>.

An earlier construction in this project gave upper density one for triple sums and gaps of order at most $`X^{0.65}`$. For each element it also gave arbitrarily large $`N`$ lost at order four on deleting that element, with every integer in $`[N^{1-10^{-7}},N]`$ represented at order three before deletion. See <https://github.com/1337isnot1337/solved-conjectures/blob/030cb0a505a98e5eebdeb2ef70fa3c87491f86e5/research/grekos-minimum-order/bridge.md>. We use the idea of differences along graph edges. An unproved proposal for density one and a rise from order four to five suggested reserving two summands at a target and choosing a shift later, <https://github.com/1337isnot1337/solved-conjectures/issues/1713#issuecomment-7717193292>.

### How the proof works

We give each edge of a bipartite graph an integer whose digits encode a quotient of two prime polynomials. A nontrivial pair equality at full precision would force a four-cycle in the graph, which we forbid. To control equalities between different levels we delete a summand in each offending equation. We also reserve a sparse sequence of integers at which a particular four-term representation must be unique.

At a typical integer there are many triples before these deletions. A bound obtained by counting all pairs that could accompany each deleted summand would lose too many integers. Instead we count lists of triples at the **same integer**, each with an equation that would cause a deletion. The list estimate in Section 8 shows that the deletions cannot exhaust the supply. A random triangular change of digits enters twice, in that estimate and in distributing the exceptional integers over short intervals. Independent extra summands then complete the fourfold sumset away from the reserved integers.

## 2. Two finite sets of digits

### Tags

We need an odd modulus $`m`$, a set $`U`$ of nonzero residues with $`U\cup\{0\}`$ Sidon modulo $`m`$, and for each residue $`r`$ a set $`V(r)\subset U`$ such that

* every residue is a sum of three distinct members of $`V(r)`$,
* for all $`u,v\in V(r)`$ and $`w\in U\cup\{0\}`$ we have $`2u+v+w\notin\{0,r\}`$, even when $`u=v`$.

Take a large prime $`Q>3`$ and identify $`\mathbb F_{Q^3}^{\,*}/\mathbb F_Q^{\,*}`$ with the additive cyclic group of order $`m=Q^2+Q+1`$. Let $`\theta`$ generate $`\mathbb F_{Q^3}^{\,*}`$ and have monic minimal cubic $`g`$. Start with the Singer tags $`T`$ represented by $`\theta-x`$ for $`x\in\mathbb F_Q`$. The residue zero is represented by 1. For this construction see K. O'Bryant, *A complete annotated bibliography of work related to Sidon sequences*, Section 3.4, pp. 6–7, <https://arxiv.org/pdf/math/0407117#page=7>. A pair equality in $`T\cup\{0\}`$ is a proportionality at $`\theta`$ between monic products of at most two linear factors. Their degrees are below three, so they are equal as polynomials and determine the pair.

Every residue has $`\gg Q`$ disjoint triples of distinct members of $`T`$. To prove this, represent it by $`f(\theta)`$ with $`0\ne f\in\mathbb F_Q[Z]`$ of degree at most two. For $`f(x)\ne0`$, the polynomial

```math
g(Z)-g(x)f(Z)/f(x)
```

has root $`x`$ and gives the desired triple when it splits into three distinct linear factors. Divide $`g(Z)f(x)-g(x)f(Z)`$ by $`Z-x`$. This gives a quadratic in $`Z`$ whose coefficients have degree at most two in $`x`$, by division in either variable. Its discriminant $`D(x)`$ has degree at most four and

```math
D(\theta)=f(\theta)^2(\theta^Q-\theta^{Q^2})^2\ne0.
```

If $`D`$ is a square over the algebraic closure it is a square over the ground field, since a nonsquare constant remains nonsquare in the cubic extension. Otherwise $`Y^2-D(x)`$ is absolutely irreducible. The Weil bound gives $`Q+O(\sqrt Q)`$ affine points in this case, hence $`Q/2+O(\sqrt Q)`$ arguments with nonzero square value. We use Theorem 1, p. 1 of S. Kopparty, *The Weil bounds*, <https://sites.math.rutgers.edu/~sk1233/courses/finitefields-F13/weil.pdf#page=1>. Exclude the boundedly many roots of $`f`$ and $`g'f-gf'`$. The latter is nonzero by coprimality and $`g'\ne0`$ and excludes a repeated root at $`x`$. Each triple arises for at most three choices of $`x`$, and triples sharing a tag agree by the pair property.

For $`h=2,3`$, the equation $`hu+v=t`$ has only $`O(1)`$ solutions with $`u\in T`$, $`v\in T\cup\{0\}`$, uniformly in $`Q,t`$. The case $`v=0`$ costs at most $`h`$. For the others represent $`t`$ by $`R_0`$ and write $`R_i,\theta_i`$ for the three corresponding conjugates. The element $`R_0/(\theta-x)^h`$ must be in the span of $`1,\theta`$. The quadratic coefficient in its Lagrange interpolation polynomial must vanish, so

```math
\sum_{i=1}^3\frac{R_i}{g'(\theta_i)(\theta_i-x)^h}=0.
```

The poles are distinct with nonzero leading coefficients. Clearing denominators gives a nonzero polynomial of bounded degree, and each $`x`$ determines $`v`$.

Retain each tag independently with probability $`1/2`$ to form $`U`$. Fix $`r`$ and a desired sum $`s`$. For each of the disjoint triples for $`s`$, consider every ordered choice $`u,v`$ in it, allowing repetition, and each $`t\in\{0,r\}`$. We want the three tags retained and $`w=t-2u-v`$ absent from $`U\cup\{0\}`$. Only $`O(1)`$ triples have an unavoidable obstruction $`w=0`$ or $`w`$ in that triple. For $`u=v`$ use the bound on $`3u+w`$. For $`u\ne v`$ the cases $`w=0,u,v`$ use the bounds for $`2u+v`$, $`3u+v`$ and the uniqueness of the pair with $`2(u+v)=t`$, respectively. If $`w`$ is the third tag then $`u=t-s`$.

For each other triple the requirements involve boundedly many independent bits and have probability bounded below. Each outside tag occurs in only boundedly many requirements by the bound on $`2u+v=t-w`$. Greedy selection therefore gives $`\gg Q`$ trials on disjoint sets of bits. By the binomial lower tail and a union bound over $`m^2`$ choices, some $`U`$ leaves $`\gg Q`$ such triples for every $`r,s`$.

For fixed $`r`$ join $`u,v\in U`$ if either ordering violates the required exclusion for some $`w\in U\cup\{0\}`$. Allow loops. This graph has bounded degree, by fixing the doubled tag and using pair uniqueness, or fixing the other tag and using the bound on $`2u+w`$. The triples just obtained contain no edge or loop. Sample vertices with probability $`1/2`$ and remove both ends of every fully sampled edge. Each of these triples survives if sampled with all its outside neighbors absent. Bounded degree and disjointness again give $`\gg Q`$ independent trials for each $`s`$. A union bound gives the required independent set $`V(r)`$ for each $`r`$.

### Markers

Choose a sufficiently large prime $`p`$ and a set of integers

```math
R\subset[0.01p,0.405p],\qquad
R\cap(R+R+\{0,1\})=\varnothing,\qquad
[0.05p,1.17p]\cap\mathbb Z\subset 3R.
```

Here is a proof with these endpoints. In the sampling interval, every required $`t`$ has $`\gg p^2`$ unordered triples of distinct entries summing to $`t`$, by choosing two entries sufficiently close to $`t/3`$. Sample independently with probability $`p^{-0.65}`$. For each $`t`$ the mean number is $`\asymp p^{0.05}`$ and the variance is at most the mean plus $`O(p^3p^{-3.25})`$, since different intersecting triples share just one point. Thus with probability at least half we get $`\gg p^{0.05}`$ triples. Take the union of $`\lceil 10\log p\rceil`$ independent samples. With probability tending to one all $`t`$ have this supply, and the union still has independent membership with probability $`O(p^{-0.65}\log p)`$.

In the union all sums and nonzero differences have boundedly many representations with probability tending to one. Indeed the pairs of distinct entries for a fixed sum or difference form a graph of degree at most two, so sufficiently many yield ten disjoint pairs. The expected number of such lists summed over targets is $`O(p^{11}(p^{-0.65}\log p)^{20})=o(1)`$. Doubles add at most one pair. Each point thus occurs in boundedly many triples for fixed $`t`$ and in boundedly many forbidden equations $`x+y+e=z`$, $`e=0,1`$, by fixing its role.

Delete all points of forbidden equations. A triple meeting one such equation has a union of $`j=3,4`$ or $`5`$ points with it. The two linear conditions on these points are independent, since the forbidden equation has opposite signs and the triple has only positive signs. Here $`z`$ differs from both addends. For fixed $`t`$ the expected number of such configurations is

```math
O\left(\sum_{j=3}^5 p^{j-2}(p^{-0.65}\log p)^j\right)
=O(p^{-0.25}\log^5 p).
```

The expected number of ten ordered configurations with disjoint supports is bounded by the tenth power of this bound. Summing over $`t`$ gives $`o(1)`$. On the bounded-degree event each point meets only boundedly many configurations for fixed $`t`$, so the absence of ten disjoint ones costs only boundedly many triples per $`t`$. The survivors give $`R`$.

## 3. Levels, digits and ordinary summands

All unmarked logarithms are natural. Fix a sufficiently large prime power $`q`$. The polynomial ring will be $`\mathbb F_q[Z]`$. A prime polynomial means a monic irreducible. The number of primes of degree $`D`$ is $`q^D/D+O(q^{D/2})`$, by counting elements of $`\mathbb F_{q^D}`$ outside the proper subfields and dividing by $`D`$.

### The digit positions

Choose distinct primes $`g_i`$ of odd degrees $`e(i)`$. For $`2^j\le i<2^{j+1}`$, $`j\ge2`$, cycle through the odd integers in $`[4j,8j]`$ in increasing order, restarting in each dyadic range. Use degree one for the first three positions. There are enough primes since a degree $`e>1`$ occurs only at indices below $`2^{e/4+1}`$. Write

```math
S_k=\sum_{i\le k}e(i),\quad X_k=q^{S_k},\quad L_i=q^{e(i)}-1,\quad
P_k=m\prod_{i\le k}pL_i,\quad
G_k=\prod_{i\le k}\mathbb Z/L_i\mathbb Z .
```

Choose a generator of the multiplicative group modulo each $`g_i`$. For a rational function $`f`$ with numerator and denominator prime to all the moduli in question, write $`\ell_k(f)`$ for the vector of logarithms in these generators. Thus addition corresponds to multiplication, and equality on a set of positions means congruence modulo the product of the corresponding $`g_i`$.

The mixed radix, starting at the units, is $`m,L_1,p,L_2,p,\ldots`$. We call the first digit the tag, the next two digits column 1, and so on. A column consists of a logarithm digit and a marker. The part above column $`k`$ is multiplied by $`P_k`$.

We have $`S_k\sim6k\log_2 k`$ by averaging the cycles. Also $`|G_k|\asymp X_k`$ since $`\sum_i q^{-e(i)}<\infty`$, and $`\log P_k/\log X_k=1+O(1/\log k)`$. We need the following more uniform consequence of cycling. For arbitrary real weights $`0\le w_e\le e`$ and $`0\le l\le k`$,

```math
\sum_{i\le l}w_{e(i)}
=\frac{S_l}{S_k}\sum_{i\le k}w_{e(i)}
 +O\left(S_k\frac{\log\log k}{\log k}\right).
\tag{1}
```

Indeed put $`C=\lceil 3\log_2\log k\rceil`$. The indices below $`k/2^C`$ cost $`O(2^{-C} S_k)`$. Each remaining dyadic range has a cycle differing from the last by $`O(C+1)`$ entries at the ends, out of $`\asymp\log k`$ entries of size $`O(\log k)`$. The means differ by $`O(C+1)`$, and incomplete cycles cost $`O((C+1)(\log k)^2)`$ altogether. This proves (1) first with $`l/k`$ as coefficient, and using $`w_e=e`$ gives the stated form.

For each $`i>j`$ with $`e(i)=e(j)`$ choose an independent uniform coefficient $`t_{ij}`$ modulo $`L_i`$. From now on $`T`$ denotes the triangular automorphism, restricted to prefixes as needed,

```math
(Tx)_i=x_i+\sum_{\substack{j\lt i\\ e(j)=e(i)}} t_{ij}x_j\pmod {L_i}.
```

It is invertible on each prefix, separately for every degree. In particular a comparison that omits initial positions may still be inverted on every degree **all** of whose positions in the prefix were kept.

### Scales and error terms

At level $`k`$ abbreviate $`S=S_k`$, $`X=X_k`$ and use

```math
u=u_k=(\log k)^{-1/4},\quad d=d_k=1/4-u,\quad
a=a_k=1/3+0.01u,\quad c=c_k=1/3+0.001u,\quad
\beta=\beta_k=0.0001u .
```

Start sufficiently far out that $`u<10^{-4}`$. Let $`D_k`$ be the largest even integer at most $`dS`$. These degrees strictly increase eventually, since $`d_k`$ increases and $`e(k)\to\infty`$. For physical magnitude $`Y`$ use

```math
v(Y)=(\log\log Y)^{-1/4},\quad
a_Y^*=1/3+0.01v(Y),\quad c_Y^*=1/3+0.001v(Y),\quad
\tau(Y)=0.004v(Y).
```

If $`S_l/S_k`$ stays between fixed positive constants, then $`l\asymp k`$ and $`u_l=u+O(u/\log k)`$. Similarly $`v(Y)=u+o(u)`$ when $`\log Y\asymp\log X`$. Throughout, $`\exp(O(k))=X^{o(u)}`$, and the error in (1) is $`o(uS)`$. Changing a level by a bounded number of columns changes $`S`$ and $`dS`$ by $`O(\log k)`$. Any fixed power of $`k`$ is negligible even beside $`X^\beta`$.

For cumulative bounds we use that $`Y^{A+Bv(Y)}`$ is eventually increasing for each fixed $`A>0`$ and real $`B`$, as is $`Y^{v(Y)}`$. This follows by differentiating their logarithms. One can absorb any $`o(v)`$ exponent into $`\varepsilon v`$ past a fixed cutoff and then let $`\varepsilon`$ decrease to zero. This justifies summing over smaller levels or dyadic ranges, whose number is $`O(\log Y)`$.

### Target positions and the choice of tags

For $`j\ge1`$ choose $`h_j=10^{6(j+j_0)}`$ with $`j_0`$ large. Define $`M_j`$ by tag zero, logarithms zero and all markers $`p-1`$ through $`h_j`$, with zero above. Put $`b_j=\nu_2(j)`$, the exponent of 2 in $`j`$. The two candidates at stage $`j`$ are

```math
M_j,\qquad M_j+b_j.
```

Equal candidates count once. We have $`(1-1/p)P_{h_j}\le M_j<P_{h_j}`$ and may suppose $`M_{j+1}>M_j^{100}`$. At level $`k`$ use the tags in $`V(b_j\bmod m)`$ if $`X_k^{0.9}\le M_j\le X_k^{1.1}`$ and those in $`V(0)`$ otherwise. The ranges do not overlap. In particular every level $`h_j+O(1)`$ uses the same allowed set for all large $`j`$.

### Graphs and sampling

Use one disjoint graph per allowed tag at level $`k`$. Over a field of size $`t`$, a power of two, join the $`t^2`$ points of the affine plane to the $`t^2`$ nonvertical lines by incidence, directing every edge from point to line. The degree is $`t`$ and two vertices on the same side have at most one common neighbor. In particular there is no four-cycle.

Let $`\mathcal P_k`$ be the primes of degree $`D_k`$. Take the largest $`t`$ with $`4|U|t^2\le|\mathcal P_k|`$. Then $`t=X^{d/2+o(u)}`$. Label all vertices at this level by one uniform injection into $`\mathcal P_k`$, independent between levels and independent of $`T`$. At most half the pool is used. All labels are distinct globally and coprime to every modulus.

For an edge with labels $`f\to g`$ in the graph of tag $`r`$, use the integer with tag $`r`$ in $`[0,m)`$, logarithm digits the least representatives of $`T\ell_k(f/g)`$, and markers chosen independently and uniformly from $`R`$. The part above column $`k`$ is uniform in

```math
[1,H_k]\cap\mathbb Z,\qquad H_k=10p\,q^{\lceil12\log_2 k\rceil}.
```

All these extra choices are independent across edges. Each value lies in $`[P_k,(H_k+1)P_k)`$, hence is $`X^{1+o(u)}`$. The upper part occupies at most a fixed number of additional columns, since every nearby $`L_i`$ grows at least as a fixed positive power of $`k`$. Edges of comparable magnitudes have levels differing by $`O(1)`$. Also an edge no larger than a level $`k`$ edge has level at most $`k+O(1)`$.

Give each edge two independent coins, independent also of everything else, with success probabilities

```math
X^{a-3d/2},\qquad X^{c-a}.
```

Call an edge passing the first coin a first edge and one passing both a test edge. We identify edges with their integers, as justified below. Each graph has $`t^3`$ edges. Thus almost surely the numbers of first and test edges through $`Y`$ are at most

```math
Y^{a_Y^*+o(v(Y))},\qquad Y^{c_Y^*+o(v(Y))},
\tag{2}
```

respectively, by binomial concentration at each level followed by the cumulative estimate above. Here and below summable failure probabilities imply almost sure eventual success by the first Borel–Cantelli lemma. In particular $`X^{-C u}`$ is summable over $`k`$ for any fixed $`C>0`$, as is $`Y^{-C v(Y)}`$ over dyadic $`Y`$.

### Reading equalities

A prescribed signed integer sum of at most four terms prescribes their signed sum of logarithm vectors on common columns up to $`\exp(O(k))`$ possibilities. Indeed each incoming signed carry is bounded, so the residue at each logarithm is one of boundedly many choices. The same bound applies to a portion of columns where all other terms have ended, allowing an arbitrary bounded initial carry. Inversion on a full prefix gives the corresponding list of original vectors.

For two equal pair sums of ordinary edges the tag multisets agree modulo $`m`$ by Section 2, hence the tag sums agree as integers. There is no carry beyond any common marker, since $`2\max R+1<p`$. The two products of quotients therefore agree modulo every common prime modulus. At one level $`4D_k<S_k`$, so cross multiplication gives equality of rational functions. Prime factorization recovers the two point labels and the two line labels with multiplicities, since no point label is ever a line label. A different pairing would require a four-cycle. This argument for a rational identity holds across graphs and levels as well. Thus each level is Sidon even before the coins. Distinct edges cannot give equal integers across levels either. Their levels would differ by $`O(1)`$, the same argument for a single quotient would have degree at most $`2dS+O(\log k)`$ on a common prefix of degree $`S-O(\log k)`$, and the labels would agree.

## 4. Auxiliary summands and the deletion rules

Include zero, and at each stage include the two special integers

```math
s_j=P_{h_j-1}\left\lfloor\frac{0.36M_j}{P_{h_j-1}}\right\rfloor,
\qquad t_j=M_j-s_j .
```

They have tag zero. Their ratios to $`M_j`$ tend to $`9/25`$ and $`16/25`$, respectively. Below column $`h_j`$ the markers of $`s_j`$ vanish and those of $`t_j`$ are $`p-1`$. Call the set of these integers and zero $`\mathcal S`$. It is Sidon. After canceling any common terms in a pair equality, at the largest index a nonzero combination of 9 and 16 with coefficients of absolute value at most two cannot vanish. Earlier terms and the rounding errors are $`o(M_j)`$. Start the stages sufficiently late for this separation to hold throughout.

At either candidate of stage $`j`$ exempt from deletion every four-sum containing **both** $`s_j,t_j`$. Among combinations of at most four terms at that index only one of each has leading coefficient one, since $`9x+16y=25`$ has just that nonnegative solution. Later specials overshoot the target. Consequently every four-sum from $`\mathcal S`$ at a candidate is exempt. In any other candidate sum or nontrivial pair equality involving special and nonspecial terms, some nonspecial term is comparable to the largest magnitude $`L`$ in the equation, counting the target. This follows from the same finite separation of coefficients, or directly by size if the largest special is $`o(L)`$. We always cancel common terms in comparing pairs.

The remaining auxiliary summands are random shifts. In every sufficiently large dyadic block $`[Y,2Y)`$, with $`Y`$ a power of two, choose

```math
K_Y=\lceil10^6/v(Y)\rceil
```

independent uniform samples with replacement among the integers in the block with tag zero and all markers through $`l`$ zero, where $`l`$ is largest with $`P_l\le Y/4`$. Denote the provisional samples by $`W`$. These choices are independent over blocks and independent of everything above. Whole periods of length $`P_l`$ give $`\gg Y/(mp^l)`$ choices. Since $`l=O(\log Y/\log\log Y)`$, every point has probability at most $`Y^{-1+o(v(Y))}`$. Above column $`l+2`$ all digits vanish since $`2Y<8P_{l+1}<P_{l+2}`$ eventually. The total number of auxiliary values or sample indices through $`Y`$ is bounded by a fixed power of $`\log Y`$.

Here are the operations, in order. A conflict means a nontrivial pair equality or a nonexempt four-sum at a candidate. Whenever we charge an equation to a summand we delete that summand. We charge a largest **ordinary** summand, resolving ties by a fixed rule. At each step all charges use the lists before that step, so removing other equations can only reduce the deletions.

1. On the first edges charge all ordinary conflicts, using both candidates at every stage. The result $`\mathcal B`$ is Sidon and independent of the second coins. Keep its test edges, denoting the set by $`\mathcal C`$.
2. Add $`\mathcal S`$ and charge conflicts involving it, again at both candidates. Write $`\mathcal D`$ for the ordinary survivors.
3. Discard a finite initial segment of the dyadic blocks of $`W`$ as specified below. On $`\mathcal D`$, $`\mathcal S`$ and the retained shifts, prepare all charges involving a shift. Apply the pair charges. Apply four-sum charges only for the candidate selected at each stage. These charges always refer to the same lists, even after earlier charges have taken effect.

Only ordinary summands can be deleted in these steps. To justify step 3, condition on the ordinary construction satisfying (2). Almost surely after the truncation the shifts are distinct and avoid $`\mathcal S`$, by their point probabilities and the polylogarithmic counts. All ordinary tags are nonzero. Moreover every conflict involving a retained shift has an ordinary summand at least

```math
L^{1-\tau(L)}.
\tag{3}
```

Indeed if this fails, including when no ordinary occurs, the special coefficient argument forces a shift comparable to $`L`$. Its coefficient is nonzero after cancellations, grouping repeated uses of the same index. At dyadic scale $`Z\le L<2Z`$, fix the indices of the shifts, specials and possible target in polylogarithmically many ways. The other ordinary slots have at most

```math
Z^{3c_Z^*(1-\tau(Z))+o(v(Z))}
=Z^{1-0.001v(Z)+o(v(Z))}
```

choices by (2). Conditional on the other shifts the chosen comparable sample has probability at most $`Z^{-1+o(v(Z))}`$ of giving the equation. Summation proves (3) eventually, so discarding enough initial blocks suffices. This argument uses both candidates and the full provisional samples.

Choose the candidate $`M_j+b_j`$ if $`b_j`$ belongs to the set after the pair charges and the earlier selected target charges, and $`M_j`$ otherwise. This is well defined since (3) for stage $`j`$ or later exceeds $`j\ge b_j`$, by increasing $`j_0`$ at the outset. Call the resulting set of survivors, including the auxiliaries, $`A`$. At this point $`A`$ is Sidon and every selected integer has just the four-multiset

```math
\{s_j,t_j,0,e_j\},\qquad e_j\in\{0,b_j\},
\tag{4}
```

where $`M_j+e_j`$ was selected. Indeed the two special terms must occur, and Sidon uniqueness fixes the remaining pair. The definition of the selection guarantees that $`e_j\in A`$. It remains to show that the deletions left enough ordinary triples and that the shifts complete the fourfold coverage.

## 5. Counting polynomial labels and conditioning on earlier images

### Full congruences

For a fixed invertible residue modulo a polynomial of degree $`N`$, the number of reduced fractions with monic numerator and denominator of specified degrees $`A_1,A_2`$ in this residue is at most

```math
q^{\max(0,A_1+A_2-N)+O(1)}.
\tag{5}
```

Fix one such pair $`(f_0,g_0)`$ if it exists. Each determinant $`fg_0-f_0g`$ is a multiple of the modulus of degree at most $`A_1+A_2`$. Two pairs with the same determinant differ by a polynomial multiple of $`(f_0,g_0)`$ by coprimality. The exact degrees force the multiplier to be constant. If $`A_1+A_2<N`$ there is at most one fraction.

We apply this to a bounded number of fresh prime labels after removing known factors and canceling common factors. At levels with $`S_l/S_k`$ between fixed positive constants, each specified assignment to the fresh vertices has probability $`q^{-\sum D_l}X^{o(u)}`$, counting each distinct fresh vertex once. This remains true as an upper bound after revealing $`O(1/u)`$ labels, or for uniform sampling from any remaining fixed positive proportion of a pool. Factorization gives boundedly many assignments per reduced fraction. Thus for distinct labels occurring just once, of total degree $`A_1+A_2`$, a full prescription saves a factor of at least $`q^{\min(N,A_1+A_2)}X^{-o(u)}`$ in the count. If a label occurs twice with the same sign it contributes twice to the degree in (5), but only once to the number of independent labels.

### Character estimates

If $`\chi`$ is a nonprincipal character of the unit group modulo a polynomial of degree $`N`$, then

```math
\left|\sum_{\deg f=D,\ f\ {\rm prime}}\chi(f)\right|
\ll (N+D^2)q^{D/2}.
\tag{6}
```

We use the function field Riemann hypothesis in the form given by A. Bhowmick, T. H. Lê and Y.-R. Liu, *A note on character sums in finite fields*, pp. 3–4, equation (8), <https://home.olemiss.edu/~leth/papers/charsum7.pdf#page=4>. The polynomial $`L(z,\chi)`$ has at most $`N-1`$ reciprocal roots, each of modulus at most $`\sqrt q`$, including for imprimitive characters. Thus the coefficient of $`z^D`$ in $`zL'/L`$ has modulus at most $`Nq^{D/2}`$. By the Euler product it is the sum over prime powers of degree $`D`$ weighted by the degree of the prime and the character on the power. Proper powers cost $`O(D^2q^{D/2})`$, giving (6). By the Chinese remainder theorem this applies to any nonprincipal character of $`G_l`$, and to those lifted from its quotients.

### A rectangular array of random coefficients

Split the first $`k`$ columns after $`l`$, put $`\alpha=S_l/S_k`$, and call the two pieces low and high. Freeze the changes within each piece. The high image of an original vector $`(x,y)`$ is

```math
T_H y+Jx,
```

where $`T_H`$ is fixed and invertible. For each degree $`e`$ the corresponding rectangle of $`J`$ consists of independent uniform entries in $`\mathbb Z/L(e)\mathbb Z`$, $`L(e)=q^e-1`$. Entries between different degrees are zero.

Suppose the original vectors and high images of $`j=O(1/u)`$ earlier vectors have been specified. Each row of $`J`$ is now uniform on the solutions to its own evaluations on the earlier low vectors, independently of the other rows. For a new original low vector $`x`$ write $`x_e`$ for the part of degree $`e`$. Let $`r_e`$ divide $`L(e)`$ and generate the ideal of all values $`\lambda x_e`$ for rows $`\lambda`$ annihilating the earlier low vectors of that degree. Take $`r_e=L(e)`$ for the zero ideal. Put

```math
s=\frac1S\sum_{i\le k}\log_q r_{e(i)}\in[0,1].
```

For each choice of $`r_e`$ there are at most $`L(e)^j`$ possible residues of $`x_e`$ modulo $`r_e`$. Indeed apply integer Smith normal form to lifts of the matrix of the earlier low columns. The invertible row and column operations stay invertible modulo $`L(e)`$. In the new coordinates all but at most $`j`$ coordinate projections annihilate the earlier columns, so all those coordinates of $`x_e`$ vanish modulo $`r_e`$. The lists of divisors and possible residues over all degrees therefore number at most $`\exp(O((j+1)(\log k)^2))=X^{o(u)}`$. This enumeration needs only the old low vectors.

By (1), applied to $`w_e=\log_q r_e`$, the corresponding quotient of the low group has size $`X^{\alpha s+o(u)}`$. Thus for each list there are at most $`X^{\alpha(1-s)+o(u)}`$ possible low vectors. For fixed original $`(x,y)`$, each high row evaluation on $`x`$ is uniform on a coset of the ideal just defined. The probability of a prescribed high image is consequently at most

```math
X^{-(1-\alpha)(1-s)+o(u)}.
\tag{7}
```

Indeed multiply the probabilities $`r_{e(i)}/L_i`$ over high rows and apply (1) again. Omitting a bounded number of high rows changes only the error. These estimates have absolute $`o(u)`$ errors even for short high parts.

We will also require a bound for a fixed class in the low quotient. Suppose $`1\le f\le4`$ distinct fresh labels at levels $`l+O(1)`$ occur once each with either sign, where $`\alpha\ge0.01`$. For the vector of their signed product to lie in that class the probability is at most

```math
X^{-\alpha D_f(s)+o(u)},\qquad
D_f(s)=\max\{\min(s,fd/2),\ s-1+fd\},\qquad D_0(s)=0.
\tag{8}
```

First sample with replacement from the full pools. Each nonprincipal Fourier coefficient of a single label's probability measure on this quotient has modulus at most $`X^{-\alpha d/2+o(u)}`$ by (6), for either sign. Orthogonality gives the sum of the reciprocal quotient size and $`X^{-\alpha fd/2+o(u)}`$. Conditioning to avoid collisions and the $`O(1/u)`$ previously exposed labels in the appropriate pools costs a factor $`1+o(1)`$ in an upper bound. Second, the class has $`X^{\alpha(1-s)+o(u)}`$ full lifts. For each lift (5) determines the reduced quotient since $`fd\le4d=1-4u`$ and the degree errors are $`o(uS_l)`$. Count the injective assignments for each lift. This gives the other saving in (8).

## 6. Many triples at a prescribed integer

Choose the level of $`n`$ by $`4P_k\le n<4P_{k+1}`$. Choose deterministically an ordered triple of distinct allowed tags with sum congruent to $`n`$ modulo $`m`$. Subtract their actual sum and divide by $`m`$. In the remaining bases take each logarithm digit canonically and each marker in

```math
[\lceil0.05p\rceil+2,\ \lceil0.05p\rceil+p+1]
```

in its required residue class, subtracting the chosen digit before dividing by the base. This prescribes a transformed logarithm vector $`z'`$, marker digits $`y_i`$ and a final upper integer. The lower part including tags is nonnegative and less than $`1.5P_k`$ eventually. Indeed the top marker contributes at most $`1.06P_k`$, its logarithm less than $`P_k/p`$, and the earlier columns together are $`O(P_{k-1})`$. The upper integer lies between 3 and $`4pL_{k+1}`$ and is a sum of three integers from $`[1,H_k]`$.

Let $`z=T^{-1}z'`$ on the prefix. For edges of these tags summing to $`z`$ in original coordinates, the sum of logarithm digits at column $`i`$ is the prescribed digit plus $`\kappa_i L_i`$ with $`\kappa_i\in\{0,1,2\}`$. The three markers there can sum to $`y_i-\kappa_i`$ by Section 2. This gives the exact integer equality, since in this expansion the marker sum absorbs the carry as an integer, even for noncanonical markers. Conditional on the labels and change, these choices and the upper parts succeed with probability at least $`|R|^{-3k}H_k^{-3}=X^{-o(u)}`$. We count only triples of test edges satisfying this expansion and the block restriction below, and call them successful triples. For fixed tags and full vector, even allowing all marker choices and upper integers gives at most $`X^{o(u)}`$ possible $`n`$.

### Blocks and the exceptional vectors

In each graph partition the vertices in advance into $`B_k=\lfloor X^\beta\rfloor`$ blocks so that each block contains $`X^{3d/2-2\beta+o(u)}`$ edges with both ends in it. To see this, independently assign each vertex to a uniform block. For a given block the edge count has mean $`t^3/B_k^2`$ and variance at most the mean plus $`O(t^4/B_k^3)`$ from incidence pairs. Chebyshev's inequality and a union bound over the blocks and tags give the assertion, since $`B_k^3/t^3+B_k^2/t^2=o(1)`$. These blocks only restrict the triples being counted. All edges remain eligible for sampling and for conflicts. Use one edge from each of the three tag graphs, all six vertices in the same block.

Expose the level's labels block by block over all graphs together. Immediately before a block the unused pool $`V`$ contains at least half of $`\mathcal P_k`$. Call it regular if all nonprincipal character sums on it have modulus at most $`k^{10}X^{d/2}`$. Almost surely every boundary at all sufficiently large levels is regular. At a deterministic boundary $`V`$ is a uniform subset of the given size. Its expected character sum satisfies (6) up to the sampling fraction. Revealing a uniform sample successively gives a martingale for each real or imaginary part of the conditional expected sum. Two choices for the next label can be coupled by transposing them in the permutation, so the increments are bounded by 4. Azuma's inequality gives failure probability $`O(\exp(-\Omega(k^4)))`$ already for deviations $`k^2\sqrt{|\mathcal P_k|}`$. This allows the $`\exp(O(k\log k))`$ characters and boundaries.

For each regular $`V`$ let $`r_V(z)`$ count ordered sextuples of distinct members with product of the three quotients giving $`z\in G_k`$. Its mean is

```math
\mu_V=\frac{(|V|)_6}{|G_k|}=X^{6d-1+o(u)},
```

where the numerator is the falling factorial. The unnormalized Fourier coefficient at each nonprincipal character has modulus at most $`X^{3d+o(u)}`$. Indeed impose distinctness by inclusion-exclusion on equalities between positions. Each singleton contributes at most $`X^{d/2+o(u)}`$ by regularity. A block of two or more positions contributes at most $`|V|`$, within the same allowance per position. Parseval thus gives

```math
\sum_{z\in G_k}|r_V(z)-\mu_V|^2\le X^{6d+o(u)}.
```

Call $`z`$ poor at a regular boundary if $`r_V(z)<\mu_V/2`$. At most $`X^{2-6d+o(u)}`$ vectors are poor there. Count irregular boundaries as poor for every vector. Let $`E_k`$ consist of vectors poor at more than half the boundaries. Summing incidences and dividing by $`B_k/2`$ gives almost surely eventually

```math
|E_k|\le X^{2-6d+o(u)}=X^{1/2+6u+o(u)}.
\tag{9}
```

This random set is independent of $`T`$, since it uses only original labels. The common ordering of the blocks works for every tag triple.

### Conditional supply and overlap

Fix $`T`$ and $`n`$. A block is good if its starting boundary is regular and $`z`$ is not poor there. This is known before exposing the block. On that history any candidate triple has probability at least $`1/(2|G_k|)`$ of giving $`z`$. For the number $`Z`$ of successful triples in the block, the conditional mean therefore satisfies

```math
\mathbb E Z\ge X^{3c-6\beta-1-o(u)}=X^{0.0024u-o(u)}.
```

For disjoint vertex sets the joint success probability is at most $`1+O(1/|V|)`$ times the product. Indeed two independent ordered injective sextuples conditioned on avoiding each other give the joint label law, and their conditioning event has probability $`1-O(1/|V|)`$. Digits and coins on distinct edges are independent.

For overlaps fix the labels, digits and coins of a first successful triple. A further triple with $`i`$ edges having two fresh vertices and $`j`$ edges having one fresh vertex costs at most

```math
X^{ic+j(c-d)-\min((2i+j)d,1)+o(u)}
\tag{10}
```

in conditional expected count. Indeed a free edge costs $`t^3`$ choices, an edge at a known vertex at most $`t`$, and both require the test coins. An edge with both vertices given costs at most one choice. The $`2i+j`$ fresh labels occur once each since the graphs are disjoint. Their product is prescribed after removing known factors, so (5) gives the saving. The same estimate holds with up to $`O(1/u)`$ vertices already exposed, allowing a factor polynomial in their number for the identified vertices.

With at least one old vertex, the choice exponents for one through five fresh labels are at most

```math
c-d,\quad c,\quad 2c-d,\quad 2c,\quad 3c-d,
```

respectively, each strictly below the corresponding saving in (10) by a fixed margin. With zero fresh vertices the exponent is at most zero. Thus the overlap contribution is at most $`X^{o(u)}\mathbb E Z`$. This proves $`\mathop{\mathrm{Var}} Z=o((\mathbb E Z)^2)`$ on every good history. In a good block the conditional probability of at least $`X^{0.002u}`$ successes is at least half eventually.

The probability of at least half the blocks being good but no block reaching that threshold is at most $`2^{-\lfloor B_k/2\rfloor}`$. Indeed the indicator of failure so far multiplied by 2 to the number of good blocks so far has nonincreasing expectation. This uses only the decision made before each block. We never condition a trial on the future set $`E_k`$. A union bound over $`X^{1+o(u)}`$ integers and summation over levels now give the supply whenever $`z\notin E_k`$.

We also have almost surely eventually, for every $`n`$ and every vertex, at most $`X^{0.0001u}`$ successful triples at $`n`$ through that vertex. Expose the specified vertex and expand a moment of order $`\lceil10^5/u\rceil`$ by ordered triples, allowing repetitions. Each extension meets an exposed vertex, so (10) bounds its conditional expected count by $`X^{o(u)}`$. Here one uses the full injection without block history, keeping $`T`$ fixed. The moment is at most $`X^{o(1)}`$. Markov's inequality costs $`X^{-10+o(1)}`$ at the stated threshold, enough for the union over integers and vertices and summation over levels.

## 7. Which equations can destroy a triple?

Fix a successful triple at $`n`$ of level $`k`$. A witness to the loss of one of its edges $`x`$ is a conflict charged to $`x`$. In counting potential witnesses we use first edges, even when actual deletions require both coins, and allow either candidate at every stage. We use all provisional shifts. This lets us count specified equations without conditioning on any deletion decision.

### Ordinary pairs

Write an ordinary pair equality as $`x+y=x'+y'`$ with $`x`$ a largest term and $`x'`$ largest on the opposite side. Then $`x'`$ has level $`k+O(1)`$ by size. The levels of $`y,y'`$ are $`l,l+O(1)`$, taking $`l`$ to be the smaller. To see this, order the levels on each side. If the smaller levels differ by more than a fixed constant, there are two consecutive columns in which both summands are active on one side and only one is active on the other, the shorter term having ended even with its upper part. On the latter side the first of the columns clears any carry into the next logarithm. In the second column its marker is in $`R`$ while the two-term side has marker in $`R+R+\{0,1\}`$, impossible. Ordering by magnitude instead of level can exchange only levels within $`O(1)`$.

Put $`\alpha=S_l/S_k`$. If $`\alpha\ge0.01`$, the product comparison through the common prefix has cross-multiplied degree at most $`(2d+2d\alpha+o(u))S`$. A rational identity would force the same pair of edges. Hence

```math
\alpha\le\frac{2d}{1-2d}+o(u)\le1-7.99u.
\tag{11}
```

The same bound is automatic for $`\alpha<0.01`$. Thus large and small levels are disjoint for large $`k`$, since $`u S\gg\log k`$. The four edges are distinct, by this separation and nontriviality. If $`y,y'`$ share an endpoint, its prime cancels and the cross degree decreases by $`(d\alpha+o(u))S`$ in the comparable range. Then

```math
\alpha\le\frac{2d}{1-d}+o(u)\le 2/3+o(u).
\tag{12}
```

Almost surely there are eventually no such pair witnesses with $`\alpha<0.01`$, even without specifying a test triple. Each smaller integer is below $`X^{0.011}`$ eventually, including its upper part, by $`S_l<0.01S`$ and the bounded level discrepancy. Guess both. The prescribed large difference gives $`X^{o(u)}`$ possible original vectors at precision $`S-O(\log k)`$. If the large edges have four different endpoints, (5) determines four labels up to bounded permutations since $`4d<1`$. If they share an endpoint only two labels are determined, but the two incident edges have at most $`O(t^4)`$ choices, saving $`X^{d+o(u)}`$ against the unrestricted count. Including the first coins, the expected counts over all levels in question are bounded by

```math
X^{2a+0.022-4d+o(u)}\quad\text{and}\quad
X^{2a+0.022-3d+o(u)}.
```

Both exponents are bounded away from zero on the negative side. This use of a larger set of possible small integers avoids any condition on the smaller pools.

### Ordinary four-sums

At a stage write $`h=h_j`$, $`M=M_j`$ and $`N=M+b'`$ with $`b'=0`$ or $`b_j`$. Apart from $`O(\log(j+2))`$ initial columns, the logarithm digits of $`N`$ through $`h`$ are zero and the markers are $`p-1`$. Indeed the perturbation fits within those columns and the next zero logarithm digit stops a carry. At least three occurrences in an ordinary four-sum at $`N`$ have levels $`h+O(1)`$. All levels are at most $`h+O(1)`$ by size. Take a fixed band of consecutive positions just below $`h`$, longer than the total possible lengths of the four upper parts. If the third highest level ended below the band, at a position avoiding all upper parts the marker sum including carry would be at most $`2\max R+3<p-1`$. This is impossible. Here and below we may lengthen this fixed band to avoid a bounded number of additional positions.

All three large occurrences have tags in $`V(b_j\bmod m)`$. Any repeated edge would itself be large, as there is room for only one occurrence outside the large range. Its doubled tag together with another large tag and the fourth tag would violate Section 2, since $`M`$ has tag zero. This also excludes higher multiplicities. In a witness charged to $`x`$ the level $`k`$ is $`h+O(1)`$.

Let $`l`$ be the least level of the four, and put $`\alpha=S_l/S_k`$. At each unperturbed common marker through $`h`$ the sum including carry is less than $`2p-1`$. It must equal $`p-1`$, so it sends no carry to the next logarithm. Omit the initial perturbed columns and one extra column, and omit **every occurrence of their degrees**. These degrees are $`O(1+\log\log(j+3))`$ and their last occurrences are at indices at most a fixed power of $`\log(j+3)`$. The total omitted degree is $`o(uS)`$. We may also shorten the common prefix by boundedly many terminal columns if necessary. On the remaining degree classes the transformed logarithm sum is zero and inverting $`T`$ gives original sum zero. The product of the four quotients cannot be identically one since all numerator primes are disjoint from all denominator primes. The comparison of the product with one has degree at most $`(3d+d\alpha+o(u))S`$ for $`\alpha\ge0.01`$. Thus

```math
\alpha\le\frac{3d}{1-d}+o(u)\le1-5.33u,
\tag{13}
```

again automatic for smaller $`\alpha`$. In particular exactly three levels are large.

### Conflicts using auxiliaries

By the Sidon property of the tags together with zero, every mixed pair equality uses one ordinary and one auxiliary on each side. Its two auxiliary values fix a nonzero ordinary difference. In $`\mathcal B`$ this determines at most one ordered pair. For a charge at level $`k`$ both auxiliaries are at most $`X^2`$ eventually, by the special coefficient comparison or (3). Thus actual mixed pair charges remove at most a fixed power of $`\log X`$ edges at that level. At fixed $`n`$ an edge occurs in at most one successful triple by the single-level Sidon property and the fixed tag ordering. We may set aside these losses.

Consider a nonexempt mixed four-sum at $`N`$ with at least one ordinary term. With at least two auxiliary occurrences and a shift of size $`\ge M^{0.99}`$, such a sum almost surely never occurs for large $`j`$. Indeed condition on the first sample satisfying (2), and use all shift indices in the possible blocks. Group repeated uses of a chosen large shift. It has nonzero coefficient and point probability at most $`M^{-0.99+o(1)}`$ given the other shifts. There are only $`M^{2/3+o(1)}`$ possibilities for at most two ordinary terms and polylogarithmically many auxiliary specifications. The resulting bound is summable over stages.

For the remaining cases use a fixed band below $`h`$ as above. Earlier specials and shifts below $`M^{0.99}`$ end before the band eventually. If a single auxiliary is a larger shift, its markers vanish except in at most two positions, which we avoid. With no current special the marker $`p-1`$ forces three large ordinary occurrences. With one or two copies of $`s_j`$ subtract them first. The residual has the same markers below $`h`$ since $`s_j`$ is a multiple of $`P_{h-1}`$. Three copies of $`s_j`$ or two of $`t_j`$ overshoot, and the simultaneous presence of $`s_j,t_j`$ is exempt.

With a single $`t_j`$ the residual is $`s_j+b'`$ with zero markers in the band. Now at least one ordinary term is comparable to $`M`$ by size, since any remaining auxiliaries are small. Take the band far enough below $`h`$ for that term to be active throughout. At a position avoiding all upper parts, one or two active ordinary markers plus the incoming carry give a number strictly between 0 and $`p`$. This again forces three large ordinary occurrences.

Consequently the only mixed four-sums to count eventually have the form

```math
x+y+z=N-w
\tag{14}
```

with three large ordinary terms and one auxiliary $`w`$. The three edges are distinct by the tag exclusion with fourth tag zero. For the estimates below we may fix all provisional shifts independently of the ordinary process and allow all equations (14) at the relevant stages. Their right sides have only $`X^{o(u)}`$ choices for a given level $`k`$, since $`h_j=k+O(1)`$.

### Reflected integers

At level $`k`$ set aside integers $`n=N-w`$ for either candidate at any stage $`h_j=k+O(1)`$ in the preceding comparisons, with $`w`$ any first edge or auxiliary value, including provisional shifts. Use the fixed bound on the level discrepancy from the band and size arguments. There are at most $`X^{1/3+o(1)}`$ such integers by (2) and the auxiliary counts. In any interval of length $`L\ge1`$ their number is at most

```math
O\big((1+\sqrt L)(\log X)^{C_0}\big)
\tag{15}
```

for some fixed $`C_0`$. Indeed a Sidon level has at most $`1+\sqrt{2L}`$ elements in any such interval since all positive differences are distinct. Reflect the interval in the candidate and sum over the polylogarithmically many levels, candidates and auxiliary choices.

The point of this exclusion is that a four-sum witness at an integer still under consideration cannot contain the whole successful triple. In the probability calculation we simply omit such witness patterns. We do not condition on absence of reflections.

## 8. Counting triples together with their deletion witnesses

Fix $`n`$ of level $`k`$. Count ordered lists of successful triples at $`n`$, each accompanied by an ordinary pair witness with $`\alpha\ge0.01`$, an ordinary four-sum witness, or (14). Use the necessary level and distinctness conditions of Section 7. Omit four-sums containing the whole tested triple. Insist that the six vertices of each new triple avoid every vertex in earlier triples **and their witnesses**. Its own witness may meet any of those vertices. We prove that almost surely eventually, for every $`n`$, no such list has length $`\lceil100/u\rceil`$.

### What is exposed

For any specified list expose the vertex labels, the digits and coins used in it, and the transformed logarithms of each of its prime labels through a common level $`K=k+C`$, with $`C`$ a fixed constant covering every possible witness level. A short edge's labels have logarithms through $`K`$ too since all moduli have odd degrees. These data decide the listed equations. Given the original labels, the exposed images impose only linear equations separately on the rows of $`T`$. The unassigned labels at each level are still a uniform injection from the remaining pool. We sum over specified lists, without exposing whether some other triple or witness was available.

Given any such history, the expected number of ways to choose the next successful triple is at most

```math
X^{3c-1+o(u)}=X^{0.003u+o(u)}.
\tag{16}
```

Indeed even fixing the whole change of coordinates, the six distinct fresh labels must give the prescribed vector, costing $`X^{-1+o(u)}`$ by (5), since $`6d>1`$. The three edges and their coins cost $`X^{3c+o(u)}`$. First consider witnesses with further effective fresh labels, exposing this triple as above before estimating the additional cost. For the cases without such labels we will count the triple and its witness jointly.

### Choices of further edges

Here a fresh vertex is one not exposed even by the new triple. The expected number of choices of one or two further distinct first edges with $`i`$ fresh vertices, at levels $`k+O(1)`$, is at most $`X^{H(i)+o(u)}`$, where

```math
(H(0),H(1),H(2),H(3),H(4))=(0,a-d,a,2a-d,2a).
\tag{17}
```

This includes the cost of the first coins of edges using fresh vertices. An unrestricted edge costs exponent $`a`$, one at an exposed endpoint costs $`a-d`$, and an edge on exposed vertices costs only the choices among them. For two incident edges with three fresh vertices, choosing a root and two neighbors costs $`2d`$ before coins, hence $`2a-d`$ afterwards. With two fresh vertices in such a path, starting from the exposed vertex costs at most $`d`$ before two coins. With one fresh vertex a single neighborhood and one coin suffice for an upper bound. This proves (17), including instances in which one vertex occurs twice. The analogous exponents for levels $`l+O(1)`$ are multiplied by $`\alpha`$ if $`\alpha\ge0.01`$.

For the smaller two edges in a pair equality, if the center of a two-edge path cancels, count only the fresh **outer** vertices. The exponents before multiplication by $`\alpha`$ can then be taken to be

```math
(H'(0),H'(1),H'(2))=(0,2a-2d,2a-d).
\tag{18}
```

Two fixed outer vertices have at most one common neighbor. With one fixed outer vertex, growing a path of length two costs $`d`$ before the two coins. If the center was already exposed, a single new edge costs only $`a-d`$. With both outer vertices fresh use the unrestricted incident pair bound. A new center that cancels need not be given a prescribed prime value in the probability estimates.

### Two bounds for the same witnesses

Take $`\alpha\ge0.01`$. In a pair, let $`B`$ count fresh vertices on $`x'`$ and $`f`$ fresh small vertices after cancellation. In an ordinary four-sum, let $`B`$ count distinct fresh vertices on the two large edges other than $`x`$, and $`f`$ those on the one small edge. Thus the choice exponent is at most

```math
C_1=H(B)+\alpha H(f),
```

with $`H'(f)`$ in place of $`H(f)`$ for a canceled small center. The large and small pools are disjoint by (11) and (13).

If $`B=0`$ and $`f>0`$, the large terms are known, allowing $`X^{o(u)}`$ choices for digits of edges between exposed vertices. Their integer prescription for the small terms determines at most $`X^{o(u)}`$ original vectors through $`l`$. The $`f`$ effective labels cost $`X^{-\alpha df+o(u)}`$ by (5) since $`fd\le4d<1`$. The saving beyond choices is at least

```math
\alpha\min(2d-a,3d-2a)>0.0007
```

in the exponent, before the $`o(u)`$ error. This includes the possibility that $`x'`$ is another edge of the tested triple.

Suppose $`B\ge1`$. Form the original vector of the signed large terms, taking $`x-x'`$ in a pair and the sum of all three large terms in a four-sum, where these operations denote the corresponding operations on logarithms. Through column $`l`$ this vector equals the appropriately signed small vector up to a translate from a list of size $`X^{o(u)}`$. For a pair this is exact by the tag and carry comparison. For a four-sum it follows by allowing all values on the discarded degree classes of Section 7. In particular the list may be made **before** any fresh labels or rectangular rows are chosen. Above $`l`$, after allowing boundedly many columns for small upper parts and the discrepancy of the large levels, the transformed large sum is prescribed up to $`X^{o(u)}`$ choices by the integer equation. Bounded carries may be enumerated without knowing the labels.

Split after $`l`$ as in Section 5. Freeze the within-piece changes, including the high part through $`K`$. The old transformed images, now including the tested triple, specify row evaluations on the old low vectors. Rows above those used in the prescription do not restrict the others. For the low part of the signed large vector use the list $`(r_e)`$ and its parameter $`s`$ of Section 5. Write $`\epsilon=d`$ if a fresh large vertex occurs twice on the other two large edges of an ordinary four-sum and $`\epsilon=0`$ otherwise. There can be at most one such repeated vertex. No fresh label cancels on the large side. On the small side a canceled center has already been removed.

For witnesses with a given divisor list we have two upper bounds for their conditional expected count. Either bound has the form $`X^{C_1-\sigma+o(u)}`$, with $`\sigma=P`$ or $`\sigma=R_*`$ given by

```math
\begin{aligned}
P&=\min\{\alpha-\epsilon,\ dB+\alpha df\}+(1-\alpha)(1-s),
\\ R_*&=dB+\alpha D_f(s).
\end{aligned}
\tag{19}
```

For $`P`$ count assignments satisfying the original low equality by (5). The degree counting multiplicities of the fresh factors is $`(dB+\alpha df+\epsilon+o(u))S`$, while only $`(dB+\alpha df+o(u))S`$ degrees contribute to the count of independent labels. This gives the minimum in (19), even if the bound is trivial. For each such assignment use (7) for the high rows. The low comparison used no unexposed rectangular row.

For $`R_*`$ enumerate the possible lists of divisors and residues using only the old low vectors. Projecting the low equality to the corresponding quotient prescribes a class for the small vector. Use (8) on the effective small labels. **Drop the exact divisor condition** once this class has been imposed. Now fix the change and all small data. The integer equation prescribes the full vector of the other large terms, up to $`X^{o(u)}`$ possibilities at precision $`S-O(\log k)`$. The degree counting multiplicity of their fresh factors is at most $`4dS+o(uS)<S-O(\log k)`$, so (5) determines them up to bounded permutations for each vector. Their labels are in separate pools from the small ones and give the saving $`dB`$ uniformly. Thus the two costs in $`R_*`$ can be added. There is no multiplication of the two alternative estimates in (19).

### Numerical margins

We compare the savings to $`C_1`$. For $`1\le B\le4`$, $`dB-H(B)\ge2d-a>0.16`$. Also $`df`$ covers either applicable small choice exponent before multiplication by $`\alpha`$. Thus whenever the minimum in $`P`$ takes its second entry we have a fixed margin.

For pairs with $`s\le0.6`$, in the other branch of $`P`$ the margin is at least

```math
0.4+0.6\alpha-a(1+2\alpha)
=\frac{1-\alpha}{15}-0.01u(1+2\alpha)>0.49u
```

by (11). For $`s\ge0.6`$ use $`R_*`$. The values of $`D_f(0.6)`$ for $`f=0,\ldots,4`$ are

```math
0,\quad d/2,\quad d,\quad 3d/2,\quad 4d-0.4 .
```

Thus $`H(f)-D_f(0.6)<0.084`$ in every case. In particular the value at $`f=2`$ is $`a-d=1/12+1.01u`$, and at $`f=4`$ it is $`2a-0.6+4u<0.068`$. With a canceled center the deficits $`H'(f)-D_f(0.6)`$ are below $`0.168`$ and are multiplied by $`\alpha\le2/3+o(u)`$ by (12). Both bounds leave a fixed positive margin against $`2d-a`$.

For four-sums with $`f\le1`$, fixing the small edge and using the full large comparison alone suffices since $`H(1)=a-d<0.084`$. For $`f=2`$ and $`s\ge0.25`$ use $`D_2(0.25)=d`$ in $`R_*`$. The margin is at least $`2d-a-(a-d)>0.07`$. For $`s\le0.25`$, when the first entry of the minimum in $`P`$ applies, the margin is at least

```math
0.75+0.25\alpha-a(2+\alpha)
=\frac{1-\alpha}{12}-0.01u(2+\alpha)>0.4u
```

by (13). Indeed if $`\epsilon=d`$, the two large edges have at most three fresh vertices and their choice exponent drops from $`2a`$ to at most $`2a-d`$. This pays for the repeated factor.

For an ordinary four-sum with $`\alpha<0.01`$ guess its smaller integer at cost at most $`X^{0.011}`$. If $`B\ge1`$, the full large comparison still leaves at least $`2d-a-0.011`$. For (14) use the same large comparison with no cost for the fixed auxiliary.

### When the witness has no further effective labels

It remains to count $`B=f=0`$, taking $`f=0`$ also for a guessed small integer or fixed auxiliary. Count the tested triple jointly with its witness from the start of the step, temporarily fixing the entire change. The possible guess costs at most $`X^{0.011}`$ throughout.

If an additional edge joins a newly tested vertex to a vertex from earlier in the list, the tested edge in this graph has only $`X^{d+o(u)}`$ choices. Choose a neighbor of the earlier vertex, then a neighbor of that neighbor. This saves $`d/2`$ compared to unrestricted choices. Paying only the three test coins and imposing the full tested prescription as in (16) gives exponent at most $`3c-1-d/2+0.011+o(u)`$.

Otherwise an edge whose two endpoints are newly tested must be one of the tested edges, since they are in three different graphs. All other effective labels are known before selecting this triple. In a small pair with fixed outer endpoints and an unexposed canceled center, the center is unique in the graph. Its prime cancels from the group difference. Each logarithm difference has at most two integer lifts from its residue, and all marker and upper choices together cost $`X^{o(u)}`$. Thus the integer difference is known up to that many possibilities without prescribing the center's prime.

In a four-sum a nonempty proper subset of the tested triple now has prescribed sum up to $`X^{o(u)}`$ choices. This also applies to a pair with only one tested edge. The complementary sum follows from $`n`$. Each group has at most two edges, so (5) with $`4D_k<S`$ determines all six labels up to $`X^{o(u)}`$ choices. If a pair uses two tested edges on opposite sides, their **difference** is prescribed. Their quotient has four distinct prime labels, since their graphs differ. It determines those four labels by the same degree comparison, and the tested sum determines the remaining two. Thus in all these cases the joint exponent is at most $`3c-6d+0.011+o(u)`$.

### Summing the lists

All choices of roles, nearby levels and old vertices cost only powers of $`k`$ and $`1/u`$ per step. The estimates allow $`O(1/u)`$ old images per step. In particular the divisor enumeration costs $`\exp(O((\log k)^2/u))`$, and all digit and carry lists cost $`\exp(O(k))`$. These are $`X^{o(u)}`$ per step, uniformly over the histories. The cumulative exponent error in $`O(1/u)`$ steps is $`o(1)`$.

Combining (16) with the margins above, or using the joint count in the last cases, gives an eventual conditional expected number of extensions at most $`X^{-0.3u}`$. Summing this bound for every specified prefix of a list and iterating gives expectation at most $`X^{-30}`$ for lists of length $`\lceil100/u\rceil`$ at a given $`n`$. This is summable over all $`n`$ and levels. The estimate is uniform in the fixed provisional shift values in (14) and so holds after averaging over them.

Outside (9) and (15) there are at least $`X^{0.002u}`$ successful triples. Only polylogarithmically many at this $`n`$ can have been lost to mixed pair charges. If all the others were destroyed, choose one of them with a witness and continue greedily, avoiding earlier vertices. At every step at most $`O(X^{0.0001u}/u)`$ triples are excluded by the vertex estimate of Section 6. This would produce a forbidden list. Consequently a triple survives, with all its terms at level $`k`$, simultaneously for any selection of candidates in step 3 of Section 4.

The same argument using only the first two steps, omitting shifts throughout, gives this conclusion for $`\mathcal D`$ independently of $`W`$. In either case the number of missing integers at level $`k`$ is at most $`X^{1/2+6u+o(u)}`$ by (9), the number of expansions per vector and the total reflected count. In particular at most $`Y^{1/2+o(1)}`$ integers through $`Y`$ lack such a triple in $`\mathcal D`$. For each available integer fix one of these triples using only the ordinary construction and $`\mathcal S`$.

## 9. Completing the fourfold sumset

We prove that every sufficiently large integer other than the selected targets is a sum of four surviving terms, all tending to infinity with the integer. Sparse exceptions at order three alone would not ensure this after the charges involving the shifts.

### Uniform counts after the second coins

Write $`v=v(Y)`$ and $`h_Y^*=2c_Y^*-a_Y^*=1/3-0.008v`$. Almost surely for all large $`Y`$, among terms of $`\mathcal C`$ through $`Y`$, uniformly in the prescribed integer,

* each signed three-term sum, allowing repetitions but excluding cancellation of equal terms of opposite signs, has at most $`Y^{h_Y^*+o(v)}`$ ordered representations,
* each nonzero difference of two pair sums has at most $`Y^{c_Y^*+h_Y^*+o(v)}`$ ordered representations.

For the first bound condition on the first-corrected set $`\mathcal B`$, which is Sidon and satisfies the first bound in (2). In triples of three distinct terms, fixing any one term leaves a prescribed sum or a nonzero difference. There are boundedly many solutions through any one term. If two like signs coincide, the two remaining distinct variables have fixed nonzero coefficients, again giving boundedly many solutions through a term. One distinct variable costs at most one choice. For each sign and repetition pattern with two or three distinct variables restrict them to dyadic boxes up to $`Y`$. Greedily color the solutions with boundedly many colors so that within each color the sets of variables are disjoint. This is possible because each solution intersects only boundedly many others.

For smallest box scale $`Z`$, fixing a term there bounds the size of each color class by $`Z^{a_Z^*+o(v(Z))}`$. For every term of size at least $`Z`$ the second coin probability is at most $`Z^{-0.009v(Z)+o(v(Z))}`$ by Section 3 and monotonicity of $`Z^{v(Z)}`$. The expected surviving counts therefore have exponents in $`Z`$ at most $`1/3-0.008v(Z)`$ for two variables and $`1/3-0.017v(Z)`$ for three, up to $`o(v(Z))`$. Within a color the survivals are independent. The elementary Chernoff bound gives at most twice the mean plus $`O(\log^2 Y)`$ except with probability $`\exp(-\Omega(\log^2 Y))`$. This suffices for all boxes and $`O(Y)`$ targets at every large dyadic $`Y`$. Sum using Section 3, with bounded small boxes counted directly. This proves the first bound. For a nonzero difference of pair sums fix the first variable and apply the triple bound if there is no opposite cancellation. A cancellation leaves a nonzero difference, determining the remaining ordered pair and costing only the choice of the canceled value. This proves the second bound. Both estimates pass to $`\mathcal D`$.

### Losses involving shifts

Fix an ordinary realization with these bounds and the triples of Section 8 for $`\mathcal D`$. For large dyadic $`Y`$ and $`8Y\le n<16Y`$ try each of the $`K_Y`$ shifts $`w`$ in $`[Y,2Y)`$ together with the fixed triple for $`n-w`$. For this $`n`$ consider all provisional shift charges on the lists of step 3, with both candidate constraints **except** a candidate equal to $`n`$. Count only genuine conflicts on distinct sample values disjoint from $`\mathcal S`$, allowing repeated uses of one index, and only charges satisfying (3). This includes all actual charges relevant to a nonselected $`n`$ once the truncation has been made.

Take any subset $`I`$ of the indices of this block. Condition on all sample values outside $`I`$, including those of other blocks. Call $`i\in I`$ bad if its value $`w`$ has no fixed triple for $`n-w`$, or if a member of that triple receives a charge using indices outside $`I`$ and possibly $`i`$ itself, with the preceding conventions. Within each proposed equation check distinctness at different indices and avoidance of $`\mathcal S`$ only for the values used in that equation. Every repetition uses the same index. We do not condition on the global truncation or on samples at other indices of $`I`$. Given the outside values each event depends only on that index's sample. We show its conditional probability is at most $`Y^{-0.0005v}`$, uniformly in the outside values for all sufficiently large $`Y`$.

If a term through $`16Y`$ is charged, (3) implies that every magnitude in the equation is at most

```math
Z_Y=Y^{1+0.004v+o(v)}.
```

Indeed monotonicity first gives the crude cutoff $`Y^2`$, then $`v(L)=v+o(v)`$ on $`[Y,Y^2]`$ gives the claim. Take a deterministic upper bound of this form. There are only polylogarithmically many possible auxiliary indices and targets in range.

The number of values $`w`$ without a fixed triple is at most $`Y^{1/2+o(1)}`$ by Section 8.

For charges using only outside indices, at most $`Z_Y^{h_{Z_Y}^*+o(v)}`$ ordinary terms through $`16Y`$ are charged. Indeed a mixed pair fixes a nonzero difference and a four-sum with auxiliaries fixes a sum of at most three ordinary terms. The two-term sum has bounded multiplicity, and the three-term bound was just proved. For each charged value, the other two members of the fixed triple have at most $`Y^{2c_Y^*+o(v)}`$ choices, each determining $`w`$. The resulting exponent in $`Y`$ is at most

```math
\frac{h_Y^*}{1-\tau(Y)}+2c_Y^*+o(v)
=1-(0.008-0.004/3-0.002)v+o(v).
```

If the conflict uses $`i`$ and at most two ordinary terms, choosing those terms and the other auxiliary indices determines $`w`$ since its coefficient is nonzero. This costs at most $`Z_Y^{2c_{Z_Y}^*+o(v)}`$ values, with exponent in $`Y`$ below $`0.7`$ eventually.

With three ordinary terms the conflict using $`i`$ must be a target equation, since a mixed pair has two auxiliary occurrences. If $`x`$ is the charged member, write

```math
w+x+y+z=n,\qquad w+x+p'+q'=N .
```

Then $`y+z-p'-q'=n-N\ne0`$ because we omitted precisely the candidate equal to $`n`$, if any. The four-variable bound followed by the choice of $`x`$ bounds the number of values $`w`$ by $`Z_Y^{2c_{Z_Y}^*+h_{Z_Y}^*+o(v)}`$, including the possible targets. The exponent in $`Y`$ is

```math
\frac{2c_Y^*+h_Y^*}{1-\tau(Y)}+o(v)=1-0.002v+o(v).
```

Multiplication by the point probability $`Y^{-1+o(v)}`$ proves the claimed bound.

### Simultaneous success

If every shift in the block fails, assign to each index with a fixed triple one witnessing charge. Draw an arc to each other index of the block used by that equation. Indices with no triple have no outgoing arcs. Outdegree is at most three, hence every induced undirected subgraph has average degree at most six. Removing vertices of degree at most six and coloring in reverse order gives a seven-coloring. Some independent set $`I`$ has size at least $`K_Y/7`$, and its members must all be bad relative to that set.

For each fixed $`I`$ the bad events are conditionally independent as above. The probability of any such bad set is at most

```math
2^{K_Y}Y^{-0.0005v K_Y/7}.
```

This is summable over the $`O(Y)`$ integers and dyadic $`Y`$. This calculation concerned the full provisional samples, without conditioning on truncation, the choice of targets or any eventual success event for the shifts. Almost surely no shift in a sufficiently late block is discarded. For a nonselected $`n`$ every actual charge was allowed in the test, even if $`n`$ itself was the unselected candidate. Thus a shift and its triple survive. The shift is at least $`Y`$ and the three terms of the fixed triple are at a level tending uniformly to infinity. Together with (4) this proves cofiniteness of $`4A`$.

## 10. Global and local upper bounds for missing triples

At level $`k`$ the only eventual exceptions to the surviving triple conclusion are the vectors in (9) and the reflected integers in (15). All supplying terms are at least $`P_k`$. Hence the conclusion persists for every fixed finite $`F`$ once the level is sufficiently large. Using the cumulative estimates of Section 3 gives

```math
|E_F\cap[1,Y]|\le Y^{1/2+6v(Y)+o(v(Y))}.
\tag{20}
```

In detail, the count per level is at most $`X_k^{1/2+6u_k+o(u_k)}`$. For the levels meeting the range we have $`X_k\ll P_k\le Y`$, and the count of levels is logarithmic at most. Replace $`u_k`$ by $`v(X_k)+o(v(X_k))`$ and sum by monotonicity. By (2) and the auxiliary count $`|A\cap[0,Y]|\le Y^{1/3+o(1)}`$. Conversely the cube of this cardinality is at least $`\lfloor Y\rfloor-|E_\varnothing\cap[1,Y]|`$ since all summands are nonnegative. This proves the size assertion.

For local estimates fix a rational $`0<\rho<0.1`$ and put $`l=\lfloor\rho k\rfloor`$. Then $`\alpha=S_l/S_k=\rho+o(1)`$. We claim that almost surely eventually every prescribed transformed high vector has at most $`X^{0.9\rho}`$ preimages in $`E_k`$. To prove this condition on $`E_k`$, which is independent of $`T`$. We can replace it by the empty set when the deterministic bound from the regular-boundary calculation (9) fails, since that modification eventually does nothing almost surely.

Freeze the two within-piece changes of Section 5 and expand an integer moment of the preimage count. At each step condition on the images of the previously specified vectors. For $`s\le0.2`$, (7) bounds the conditional expected number of extensions by

```math
X^{1/2-0.8(1-\rho)+o(1)},
```

which tends to zero. For $`s>0.2`$ there are at most $`X^{0.8\rho+o(1)}`$ possible original low vectors by the divisor enumeration. For every realized change each low vector admits only one original high part giving the required output since $`T_H`$ is invertible. Hence for any fixed integer $`j`$ the moment is at most $`X^{0.8\rho j+o(1)}`$. Markov's inequality with $`j>20/\rho`$, followed by the union bound over at most $`X`$ high vectors and summation over levels, proves the claim.

In a window of length $`Y^\rho`$ in $`[Y,2Y]`$, at each contributing level we have $`X=Y^{1+o(1)}`$ and $`P_l=Y^{\rho+o(1)}`$. The part of the expansion through column $`l`$, including the tag sum, is bounded by $`O(P_l)`$. The possible integer quotients above that part thus number $`O(1+Y^\rho/P_l)=Y^{o(1)}`$. Each determines its high logarithm digits by the expansion rule. Each full vector yields at most $`Y^{o(1)}`$ integers, and the number of levels and tag choices is $`Y^{o(1)}`$. The exceptional vectors therefore cost at most $`Y^{0.9\rho+o(1)}`$ integers. Reflections cost $`Y^{\rho/2+o(1)}`$ by (15). The total is at most $`Y^{0.95\rho}`$ eventually, uniformly in the position of the window.

Take the countable intersection over these rational $`\rho`$. Given $`0<\gamma<1`$, choose one with $`\rho<\gamma`$ and cover any interval in the theorem by at most $`2|I|/Y^\rho`$ such windows, overlapping the last if necessary. This gives the assertion with $`\delta_\gamma=0.05\rho`$. The same realization works for every finite deletion because the chosen ordinary triples escape every fixed finite set. Applying the estimate at arbitrarily small fixed powers also gives the gap assertion.

## 11. Missing triples in this construction and the exact orders

For each sufficiently large $`k`$ let $`D'`$ be the largest even integer at most $`(1-3d-u^2)S`$. Use all ordered pairs $`f,g`$ of different prime polynomials of degree $`D'`$. Form an integer with **canonical** digits as follows. Its tag is zero, its logarithms through $`k`$ are $`T\ell_k(f/g)`$, every marker through $`k`$ is $`p-1`$ and the upper integer is 3. These integers belong to $`[3P_k,4P_k)`$. The search rule of Section 6 would assign them to the preceding level. Here we exclude representations from all levels directly.

The degree $`D'`$ exceeds the largest modulus degree through $`k`$, and $`2D'<S`$. Reading the integer, inverting $`T`$ and cross multiplying therefore distinguish the reduced fractions. The count is

```math
q^{2D'+O(\log S)}=X^{1/2+6u-2u^2+O(\log S/S)}.
\tag{21}
```

Suppose three ordinary edges give one of these integers. No level above $`k`$ is possible since $`P_{k+1}>4P_k`$. All three levels are $`k+O(1)`$ by the clear marker argument of Section 7. Otherwise in a fixed band below $`k`$, outside the upper parts, at most two ordinary markers and the carry would have to give $`p-1`$. At every common marker the sum including carry is below $`2p-1`$, so the outgoing carry is zero. The tag sum can affect the first logarithm. Omit all positions of its degree, a bounded cost. On the remaining common prefix, of total degree $`S-O(\log k)`$, inversion within each degree gives equality of the product of the three edge quotients with $`f/g`$ modulo the retained moduli.

Each edge degree is at most $`dS`$ by monotonicity and is $`dS+O(\log k)`$ at these levels. The cross-multiplied comparison has degree at most

```math
3dS+D'\le S-u^2 S,
```

strictly below the retained modulus degree since $`u^2S/\log k\to\infty`$. We therefore have a rational identity. The product of the three edge quotients is reduced even with repetitions because point and line labels are disjoint. Its numerator degree is $`3dS+O(\log k)>D'`$, a contradiction. This argument allows the primes $`f,g`$ themselves to be vertex labels.

Nor can one auxiliary and two ordinary terms represent such an integer. Zero, a shift or an $`s_j`$ has zero markers except in at most two columns. At a position in the band avoiding these and the ordinary upper parts the marker sum including carry is too small. For $`t_j`$, any special small enough to occur has $`h_j\le k`$ eventually, since specials at the next or higher level exceed $`4P_k`$. Thus $`t_j\le P_k`$ and at least one ordinary term is comparable to $`P_k`$. It is active throughout a fixed band sufficiently far below $`k`$. Choose a position there away from the ordinary upper parts and the top column of $`t_j`$. A zero marker of $`t_j`$ is impossible as before. A marker $`p-1`$ would require the active ordinary markers plus the carry to vanish modulo $`p`$, whereas their sum lies strictly between zero and $`p`$.

At least two auxiliary occurrences give at most $`X^{1/3+o(1)}`$ integers in all, by (2) and the polylogarithmic auxiliary count. This is negligible against (21). For any sufficiently large real $`Y`$ take the largest $`k`$ with $`4P_k\le Y`$. Since $`P_{k+1}/P_k=\exp(O(\log k))`$ and $`\log P_k/\log X_k=1+o(u_k)`$, (21) gives the matching lower bound in (20), even with exponent $`1/2+6v(Y)+o(v(Y))`$. Every deletion preserves these holes. This proves the asserted exponent for the example and shows $`G(A)=4`$ by Section 9.

Finally let $`F\subset A`$ be finite and nonempty and fix $`b\in F`$. Infinitely many $`j`$ satisfy $`b_j=b`$. Since $`b`$ survives in $`A`$, those stages select $`M_j+b`$ and (4) shows that deleting $`b`$ loses all those four-sums. Cofiniteness at any smaller order would imply cofiniteness at four by adding copies of a surviving constant, even if zero was deleted. Conversely take two distinct surviving constants and subtract each from a sufficiently large integer. The selected targets have gaps tending to infinity, so at least one difference is nonselected. Section 9 represents it by four terms all large enough to avoid $`F`$. Adding back the corresponding constant proves $`G(A\setminus F)=5`$.

The unique four-multisets also explain why this construction cannot give cofinite triple sums. For odd $`j`$ the selected value is $`M_j`$ with multiset $`\{s_j,t_j,0,0\}`$. For any fixed positive $`a\in A`$, a representation of $`M_j-a`$ by three terms for large odd $`j`$ would give another multiset on adjoining $`a`$. The question whether a different minimal basis of order four can have cofinite triple sums remains open.
