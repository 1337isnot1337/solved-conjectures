# Fourier entropy with a forbidden complete bipartite incidence graph

[Pair case and notation](README.md) · [Source and scope](AUDIT.md) · [ProofAtlas 305](https://www.proofatlas.ai/open-problems/#problem-fourier-entropy-influence-conjecture)

**Theorem.** Fix integers $`t\ge2`$ and $`D\ge1`$. Suppose each set of $`t`$ variables occurs together in at most $`D`$ monomials of the algebraic normal form of a Boolean sign. Then
```math
 H(f)\le C(t,D)I(f).
```
Equivalently the bipartite incidence graph between variables and monomials omits the complete bipartite graph with $`t`$ variables and $`D+1`$ monomials. This includes bounded algebraic degree, bounded read and bounded pair codegree under one condition. For example adjoin the same $`t-2`$ new vertices to every line of a projective plane and use these sets as monomials. Every $`t`$-set contains at least two old points so has codegree at most one. Some $`(t-1)`$-sets have unbounded codegree as the order grows.

The constants depend on both parameters. We will prove the theorem by modifying [the pair proof](README.md), whose equations are referenced by number. The main change is a different spectral cutoff for each anchor. It must work for all the other anchors with which it might be paired.

## 1. Loads and cliques

In this proof the constants in $`O(\cdot)`$ and polynomial bounds may depend on $`t,D`$ and constants fixed in terms of them. Use the restriction criterion and (1) unchanged. Write $`\delta`$ for an arbitrarily small fixed positive threshold and $`K`$ for a sufficiently large cutoff chosen last. An edge of size from $`t`$ through $`K`$ gives a coordinate of influence at least $`2^{-K-D}`$ by the same strict superset argument. Otherwise call edges of size greater than $`K`$ large. Smaller terms form a polynomial of degree below $`t`$. Only large edges enter the loads, paths and residual families below.

Here is the needed extension of (2). Take a family of residual sets of size at least $`K-t+s`$ with every $`s`$-set in at most $`D`$ members, $`1\le s\le t`$. To the parity of its all-one events add any binary polynomial of degree at most $`t`$. If the sum of event probabilities is at least $`\delta`$, each output occurs with probability bounded below by a positive constant depending only on $`t,D,\delta`$. For smaller load the same assertion holds with a factor of the load.

Prove this by induction on $`s`$. If a bit has incident load at least $`\delta`$, take its binary derivative. This case cannot arise for $`s=1`$. For larger orders the new family has the bound for $`s-1`$ and at least the original incident load (in fact twice). Each derivative lowers the minimum size by at most one, as allowed in the induction statement. A derivative equal to one with positive probability gives at least half that probability to each output.

Otherwise use the resampling proof of (2) with hit load $`u`$ between the smaller of total load and $`\delta`$, and $`2\delta`$. Each minimal hit set lies in at most $`D`$ members by fixing $`s`$ of its bits. At most $`O(1)`$ other members cover more than half its bits by counting $`s`$-subsets. Kill these exactly as in (2). Pairs sharing fewer than $`s`$ bits cost $`O(2^s u^2)`$ in the subtraction. For the remaining pairs, charge to the shorter set of size $`j`$, which meets at most $`D\binom js`$ others in at least $`s`$ places. The square-root saving in (2) beats this polynomial. Thus the hit parity changes with probability at least $`c u`$ and at most $`2u`$. If the low-degree part changes with positive probability, it does so with probability at least $`2^{-t}`$, being a nonzero polynomial of degree at most $`t`$ on the original and resampled bits. This minimum weight bound follows by fixing outside a highest-degree monomial. Subtract $`2u`$ in that case. This proves the assertion, including the possibility that the low-degree part never changes.

Apply this to the derivative at each bit. We can pay for one coordinate directly if any load is at least $`\delta`$. Otherwise if a nonconstant low-degree term remains, differentiate at one of its variables. The low-degree derivative is one with probability at least $`2^{-t}`$ and the large terms change it with probability at most $`\delta`$. Thus we may assume (3) with all edges large, by applying the small-load conclusion to the derivatives.

Retain (8) with a small positive $`\eta<1/4`$ chosen below. A set of length $`k`$ has at most $`d=d(t,D)`$ neighbours uniformly in $`\eta`$, by counting the $`t`$-subsets in its intersections of size above $`3k/4`$. Write $`h=d+1`$. Each clique union $`U`$ with longest anchor $`A`$ satisfies $`|U\setminus A|\le h\eta k`$. The squared approximation error remains $`O(\lambda^{1+\eta/2})`$. Indeed nonadjacent pairs with fewer than $`t`$ shared bits contribute at most $`2^t\lambda^2`$. For the others the number of choices charged to the shorter member grows at most polynomially in its size, as above.

We will use this counting fact repeatedly. For any set $`Z`$ of bits, at most $`O((1+|Z|)^t)`$ cliques have unions meeting $`Z`$ in more than $`q=ht`$ places. Some member must contain $`t`$ bits of $`Z`$ and belongs to only boundedly many cliques.

## 2. Short paths and activation probabilities

Set $`\beta=1/(64t)`$. For a residual set of length $`k`$ call an edge short if its size is below $`\beta k`$. Join vertices of the original edge $`e`$ whenever connected by one or two short edges as in the pair proof. Declare $`e`$ bad if a component on its vertices has at least $`t`$ vertices. Otherwise each component has fewer than $`t`$ vertices. Estimate (4) still holds. To count bad edges, grow a connected set of $`t`$ vertices. From a given initial vertex $`v`$ there are at most $`k^2 2^{2\beta k}\lambda_v`$ choices for the next vertex by (3), allowing repetition of an edge for a one-edge path. Each subsequent step has at most $`tk^2 2^{2\beta k}`$ choices. The resulting set determines at most $`D`$ edges, so summation with the same entropy charge converges.

Here are two probability estimates used for good sets. An exposed set $`Z`$ contains the anchor $`A`$, and an edge touching $`A`$ is active if every bit outside $`Z`$ in it is one. We bound the number of covered bits of $`A`$. Given any fixed small $`b>0`$, the following hold once $`\delta`$ is sufficiently small and $`K`$ sufficiently large.

1. For short edges with all their bits in $`Z`$ lying in $`A`$, the probability of covering at least $`bk`$ bits is $`O(2^{-2k})`$. Indeed the events at different components of the short-path graph use disjoint outside bits. Every such edge touches fewer than $`t`$ bits in $`A`$. The probability per component is at most $`t2^t\delta`$ by (3). Use $`2^k(t2^t\delta)^{bk/t}`$.
2. For nonshort edges meeting $`Z`$ in fewer than $`t`$ bits, the same conclusion holds. Their outside sizes exceed $`\beta k/2`$. Choose a fixed $`R`$ so large that for any $`R`$ such edges with minimum outside size $`d_0`$, their outside union size $`M`$ satisfies $`M\ge (32/\beta)d_0`$. This follows from $`D\binom Mt\ge R\binom{d_0}t`$ for large $`K`$.

For the second estimate join active edges sharing at least $`t`$ outside bits. A connected family of $`R`$ costs $`O(2^{-2k})`$ by the rooted count in Section 3 of the pair proof. Specifically with maximum outside size $`m`$ each further choice has at most $`D(Rm)^t`$ possibilities. Sum the root weights to at most $`2^t k\delta`$, and use $`M\ge d_0+6k+m/2`$.

If all components are smaller, coverage requires representatives from at least $`bk/(tR)`$ different components. Take $`j=\lceil bk/(tR)\rceil`$, reducing $`b`$ if necessary so $`jt\le\beta k/8`$. Order representatives by increasing outside size, with ties ordered in every possible way.

Let $`W_m`$ be the sum of the unconditional activation probabilities of candidates of outside size $`m`$, so $`\sum_m W_m\le 2^t k\delta`$. At a step of size $`m`$ the previous outside union has size at most $`jm`$. For candidates meeting it in fewer than $`t`$ bits the sum of conditional activation probabilities is at most $`2^t W_m`$. There are at most $`D(jm)^t`$ other candidates, each with at most $`jt`$ previously used outside bits by the pairwise condition. Thus a size-$`m`$ step costs at most
```math
 B_m=2^t W_m+D(jm)^t2^{-m/2}.
```
For a given multiset of sizes with multiplicities $`c_m`$ divide the bound on ordered lists by $`\prod_m c_m!`$. Summing gives $`(\sum_m B_m)^j/j!`$. Since $`m\ge\beta k/2`$, the sum of the second terms is exponentially small. As $`j`$ is proportional to $`k`$, the required estimate follows by making $`\delta`$ sufficiently small. This proves both probability estimates.

## 3. The comparison sign

Allow the density cutoff $`\theta_A`$ in the test $`|S\cap A|\ge\theta_A k`$ to vary in $`[a,2a]`$, with $`a>0`$ so small that binary entropy at $`2a`$ is less than $`\beta/32`$. Here $`a`$ is a numerical parameter, unrelated to the function in Section 1 of the pair proof. We prove (5) for any such cutoffs.

Take $`Z=A`$ and delete terms meeting $`A`$ in at least $`\epsilon k`$ vertices for $`\epsilon\lt\min(\beta/4,a/(4R))`$. The charge proof of (5) works with $`t`$-subsets in place of pairs and a polynomial $`D k^t`$ in place of $`Dk^2`$. The two estimates above limit each corresponding group to fewer than $`ak/4`$ covered vertices except with probability $`O(2^{-2k})`$. The remaining nonshort terms meet $`A`$ at least $`t`$ times, so there are at most $`Dk^t`$ of them and each has outside size at least $`\beta k/2`$. Any $`R`$ simultaneous activations cost at most $`2^{-16k}`$ by the union-size bound. A union bound and $`R\epsilon k\lt ak/4`$ complete the comparison argument.

## 4. Exceptional pairs and a uniform choice of cutoffs

Use (9) with $`\theta_A`$ in place of $`a_0`$, so $`N_k\le 2^{\beta k/32}`$. For two clique unions $`U,V`$ with anchors of lengths $`k\le l`$, dispose first of pairs with $`|U\cap V|>q`$. The number per clique is polynomial in its size by Section 1 here. Thus the diagonal and these pairs cost $`O(\lambda^{3/2})`$ together by (9).

Also exclude pairs for which more than $`q`$ bits of $`V`$ belong to edges of the comparison sign meeting $`U`$ of size below $`\beta l`$. Given $`U,l`$, these edges cover a set of size at most $`2kl 2^{\beta l}`$ by (3). There are at most $`O((1+kl)^t2^{t\beta l})`$ second cliques to exclude. The pointwise bound $`2^{-k-l}N_k N_l`$ still applies, so the same sum as in Section 4 of the pair proof costs $`O(\lambda^{3/2})`$ since $`t\beta=1/64`$.

We next establish a cutoff selection fact for any fixed integer $`H_0`$. For each good anchor $`A`$ of size $`k`$, one can choose $`\theta_A\in[a,2a]`$ at distance at least $`\gamma>0`$ from every number
```math
 \frac1{2k}\left|A\cap\bigcup_{h'\in\mathcal F}h'\right|,
 \qquad \mathcal F\subseteq\mathcal E,\quad |\mathcal F|\le H_0 .
 \tag{11}
```
Here $`\gamma`$ is independent of $`k`$ and the hypergraph. Start with an interval away from zero and proceed by induction on the number of edges in the union. If a closed interval of uniformly positive length has distance at least $`r>0`$ from all previous values, then any new value within $`r/2`$ of that interval needs every contributing edge to meet $`A`$ in at least $`rk`$ vertices. Otherwise deleting that edge would give a previous value too close to the interval. Counting $`t`$-sets bounds the number of such edges by a constant depending on $`r`$ for sufficiently large $`K`$. Thus only boundedly many new values have to be avoided. Take the middle half of a longest gap in the interval. Finitely many iterations give the assertion. Decrease $`\gamma`$ if necessary so $`\gamma\lt a/4`$.

## 5. The cross moment

Consider a pair that survived both exclusions. Fix the bits in $`(U\setminus A)\cup(V\setminus B)`$ to one as required by (9). Also condition on any as yet free bits in $`U\cap V`$. After this the two averages in (10) factor as before. For example the factor on $`A\setminus V`$ averages the kernel $`K_A`$ with the common bits fixed, times the comparison sign with **all** of $`V`$ forced to one and $`U\setminus A`$ forced to one. This last statement concerns the sign only. The kernel uses the actual conditioned common bits. Indeed in the product the factor containing $`K_A`$ uses the sign evaluated with $`A`$ set to one, which depends only on the other free block and the outside bits. The opposite factor gives the sign for the average over $`A\setminus V`$.

Write $`J`$ for either anchor of size $`s`$, $`W`$ for its own union, $`W'`$ for the opposite union, and $`L=\max(k,l)`$. Put $`Z=W\cup W'`$. The averaging bits are $`J'=J\setminus W'`$, the other bits of $`Z`$ are forced to one in the sign, and at most $`q`$ kernel bits have been fixed. The following decomposition holds after randomizing the outside bits. For any fixed $`\sigma>0`$, apart from probability $`O(2^{-\beta s/4})`$, the sign on $`J'`$ is a product of

* at most $`H_0`$ monomial signs restricted from the original family, and
* a sign depending on at most $`\sigma s`$ bits.

The bound $`H_0`$ depends only on $`t,D,\beta`$, in particular **before** the choices of $`\gamma,\sigma,\eta`$. We assume $`h\eta\lt1`$ here. To establish the decomposition consider only terms meeting $`J'`$.

**Short terms.** A short term for $`J`$ that touches $`W\setminus J`$ can reach only $`O(t h\eta s)`$ bits in all, since all vertices of $`J`$ reached through the same extra bit lie in one short-path component. Terms touching $`W'`$ reach only $`O(tq)`$ further bits. Indeed if $`J`$ is the larger anchor there are at most $`q`$ such reached vertices by the second exclusion. If it is the smaller one, at most $`q`$ vertices of $`W'`$ are used and each reaches fewer than $`t`$ vertices of $`J`$. Take $`\eta`$ small in terms of $`\sigma`$. The other short terms are controlled by the first activation estimate. Nonshort terms meeting $`Z`$ in fewer than $`t`$ bits are controlled by the second. Choose the coverage allowances in both estimates below $`\sigma/4`$.

**Other terms.** A term of size at least $`\beta L`$ meeting $`Z`$ at least $`t`$ times has at most $`D(4L)^t`$ possible choices. Keep as exceptional monomials those meeting $`Z`$ in at least $`\beta L/2`$ bits. Counting $`t`$-sets in $`Z`$ bounds their number by a constant. The rest activate with probability at most $`D(4L)^t2^{-\beta L/2}`$ in total. For sizes from $`\beta s`$ to strictly below $`\beta L`$ the anchor must be the smaller one. By the second exclusion the intersection with $`Z`$ is contained in $`W`$ together with at most $`q`$ designated vertices of $`W'`$, a set of size at most $`2s+q`$. Repeat the count with this set, using threshold $`\beta s/2`$. This proves the decomposition with a fixed $`H_0`$ and the stated error probability.

Choose the cutoff by (11) for this $`H_0`$, then choose $`\sigma`$ sufficiently small compared with $`\gamma^2`$. We show that the conditional kernel average is bounded on the decomposition event. Expand the exceptional signs into a bounded linear combination of indicators $`1_P`$ for unions $`P`$ of traces on $`J'`$. By (11), since only $`q`$ bits were removed,
```math
 \left|\frac{|P|}{2}-\theta_J s\right|\ge \gamma s-q .
```
The other sign has Fourier absolute sum at most $`2^{\sigma s/2}`$ by Cauchy–Schwarz, supported on sets of size at most $`\sigma s`$. Multiplication by $`1_P`$ shifts each such set by symmetric difference with a uniformly random subset of $`P`$, with signs of modulus one in the sum. This follows by expanding the all-ones indicator, whose coefficients have magnitude $`2^{-|P|}`$.

The restricted kernel sums over at most $`2^q`$ choices of frequency on fixed bits, each contributing a cutoff shifted by at most $`q`$ and evaluation at ones on the free bits, up to a sign. For each choice the random subset size differs from $`|P|/2`$ by at least $`\gamma s/2`$ with probability at most $`2\exp(-\gamma^2 s/2)`$ by Hoeffding's inequality (immediate also for empty $`P`$). Outside that tail, including the shift of at most $`\sigma s`$ from the other sign, the cutoff is either always passed or always failed, according to the side of the gap. Replacing it by this constant costs at most
```math
 2^{q+1} 2^{\sigma s/2}\exp(-\gamma^2 s/2)
```
per indicator. With no cutoff the evaluation has magnitude at most one per choice of fixed frequency. This bounds the average uniformly. On the exceptional event use $`N_s`$ as a trivial bound, whose square times the exceptional probability is bounded. Thus the two second moments in (10) are bounded even after fixing the common kernel bits. Cauchy–Schwarz gives (10), and the sum over both cliques costs $`O(\lambda^2)`$.

## 6. Quantifiers and conclusion

In order, choose $`\beta,h,q,R,H_0`$ in terms of $`t,D`$, then $`a,\epsilon`$, then the uniform gap $`\gamma`$, then $`\sigma,\eta`$, then the activation allowances, then $`\delta`$ small enough and $`K`$ large enough for all the estimates. The actual anchor cutoffs can be selected afresh at every restriction. We have established (3) through (7) with constants allowed to depend on $`t,D`$. The same final projection, entropy summation and restriction induction as in the pair proof finish the theorem.

The obstruction to the universal statement is explicit. With no incidence bound there need not be uniformly few large traces in (11), a bounded neighbourhood for the clique expansion, or a bound on the number of monomials through an exposed tuple. Increasing $`t`$ with the dimension does not produce an absolute constant.
