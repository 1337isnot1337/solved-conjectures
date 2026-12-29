# Repairs breaking at most one other colour

For every minimum proper edge colouring of $`K_{33}`$ or $`K_{34}`$, we can either win or find a layout with a single disconnected colour and **five distinct exchanges** each of which connects that colour and breaks at most one other. At order 34 the singleton can be prescribed. If there is no winning layout, at least **413 layouts per million** admit **nine** such exchanges each. In the latter case there are also [cycles of reversible repairs](#cycles-of-repairs-when-there-is-no-win), allowing a single isolated triple on intermediate layouts.

This is a written partial result on #155 ([tracking note](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7655134056)) and [Dawkins, Nappo, Tong and Zimbizi, Conjecture 6.1](https://arxiv.org/html/2610.22142v1#S6). A newly failed colour can replace the old one. Different exchanges can break the same colour. A win gives 22 wild edges by taking a tree on each triple. The argument leaves the unrestricted cases open.

## Precise statement

Use a one-factorization on 34 points with a prescribed root and take a uniform partition of the other 33 points into eleven triples. By [root completion](order-39/README.md#reduction-to-triples) this deals with both orders. A colour succeeds if its matching connects the layout after contracting the triples. Write $`W`$ for a win, when all colours succeed, and $`E`$ for an eligible layout, when one colour fails and it has exactly two components, each with at least two triples. A repair exchanges two ordinary points of different triples to make the failed colour succeed. Its cost counts the other colours it breaks.

On $`E`$ let $`L_0,L_1`$ count repairs costing exactly zero and one. For each integer $`q`$ in the table put

```math
E_q=E\cap\{2L_0+L_1>q\}.
```

| $`q`$ | Lower bound on $`2\Pr(W)+\Pr(E_q)`$ in ppm | Minimum number of repairs of cost at most one on $`E_q`$ | Minimum if there are no wins |
| ---: | ---: | ---: | ---: |
| 0 | 10,786 | 1 | 1 |
| 2 | 8,453 | 2 | 3 |
| 4 | 5,959 | 3 | 5 |
| 6 | 3,286 | 4 | 7 |
| 8 | 413 | 5 | 9 |

On $`E_q`$, the inequality $`2(L_0+L_1)\gt q`$ gives the third column. As $`W`$ and $`E_q`$ are disjoint, half the weighted bound is a lower bound on $`\Pr(W\cup E_q)`$. Thus at least 5,393 layouts per million win or admit a repair of cost at most one. A cost-zero repair wins, so in the absence of a win every repair costs at least one.

Krystian Boruszewski's [one-failure theorem](https://github.com/NOELOO6/wild-number/tree/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/two-triple-cuts/one-failure) gives starting layouts, and his [order-15 transfer](https://github.com/NOELOO6/wild-number/tree/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k15/swap-protection) uses prices to study exchanges.

At order 33 his [repair count](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/two-triple-cuts/repair-distribution.md#L40-L56) gives 144 exchanges fixing the only failed colour without bounding their cost. His [conditional repairs](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/two-triple-cuts/conditional-repairs.md#L29-L32) give 49 exchanges preserving all successful colours on a start which may have several failures. The present result controls both the start and the number of other colours broken by each exchange.

We build on [#3155](https://github.com/1337isnot1337/solved-conjectures/pull/3155), which gives the [order-33 starting count](avoidance.md) and the [crossing bound](repair.md). The latter gave cost two in general and cost one with at most 311 distinct rooted triples. The [single-failure example](switch33.md#two-examples) precludes a cost-one guarantee from every eligible layout.

Two refinements improve the starting count. We constrain the distribution of repeated rooted triples and count partitions in which one colour has several components. We then remove from the repair estimate contributions from layouts containing a forbidden triple.

## Counting starting layouts

A forbidden triple consists of a root mate and the ends of an ordinary matching edge of the same colour. Write $`m`$ for the number of distinct forbidden triples and $`Z`$ for avoidance of all of them as blocks. Use the [notation and recurrence for avoidance](avoidance.md#reduction-and-labels). In particular $`Y`$ counts colour-labelled closed unions of two to five blocks. We first improve the starting bound $`2\Pr(Z)-\mathbb E[Y1_Z]`$ on $`2\Pr(W)+\Pr(E)`$.

## Repeated triples and the first avoidance step

For the whole set of 33 ordinary points we can sharpen the [disjoint-pair estimate](avoidance.md#disjoint-pairs-inside-a-region). There are 528 rooted labels, with 48 through each point and three through each pair. Write $`r_T`$ for the number of labels on a forbidden triple $`T`$ and $`L=\sum_T(r_T-1)=528-m`$. Write $`d_v,t_P`$ for the numbers of **distinct** forbidden triples through a vertex and through a pair, respectively.

Give $`T`$ weight $`(r_T-1)/2`$ on each of its three pairs, adding contributions. The resulting weight on a pair $`P`$ is $`(3-t_P)/2\in[0,1]`$. The weighted degree of $`v`$ is

```math
\delta_v=\sum_{T\ni v}(r_T-1)=48-d_v.
```

Thus the 33 degrees are integers between 0 and 32 with sum $`3L`$. Sort them in nonincreasing order and write $`S_i`$ for the sum of the first $`i`$. Three restrictions suffice.

```math
\begin{aligned}
\lceil 3Li/33\rceil &\le S_i\le\min(32i,3L),
\\ S_i &\le L+i(i-1),
\\ S_i+S_j &\le 3L+i(j-1)\qquad(1\le i\le j\le33).
\end{aligned}
```

The first follows from the degree bounds and ordering. For the second, if $`T`$ has $`h`$ points in the prefix then $`h\le 1+\binom h2`$. Multiply by $`r_T-1`$ and sum. Each pair in the prefix contributes at most two to the binomial sum. For the third, edges from a point in the first $`i`$ to the first $`j`$ carry weight at most $`j-1`$. All edges to the outside together contribute at most $`3L-S_j`$.

The [checker](cost-one.cpp) uses the third restriction for $`i=j`$ and for pairs of indices including 3. It covers $`S_3`$ by consecutive bands $`[a,a+3]`$ starting at $`\lfloor 9L/33\rfloor`$. In each band impose the upper bound $`3L+\min(i,3)(\max(i,3)-1)-a`$ on $`S_i`$ and also enforce the band at $`i=3`$.

For each prefix length, sum $`s`$ and lower bound $`d`$ on the last entry, keep the maximum sum of squares. An empty prefix has value zero at sum zero for every $`d`$. To append exactly $`d`$, add $`d^2`$ to the preceding value at $`(s-d,d)`$. Discard unreachable states and sums outside the restrictions. Taking a running maximum in descending $`d`$ changes an exact last entry into a lower bound. Hence the largest final value at $`(3L,0)`$ across bands bounds $`\sum_v\delta_v^2`$ from above. This relaxation only needs to include all actual degree lists.

Let $`A=\sum_v d_v^2=33\cdot48^2-96\cdot3L+\sum_v\delta_v^2`$ and $`B=\sum_P t_P^2`$. The [Cauchy–Schwarz inequality for the incidence counts](avoidance.md#disjoint-pairs-inside-a-region) at $`q=33`$ gives

```math
A-B\le\frac{432A+9m^2}{496}.
```

Substitute the upper bound on $`A`$ and round the right side down. Subtract this from $`m(m-1)`$ for a lower bound on the ordered disjoint count. Use it alongside the original bounds at the top step of the [avoidance recurrence](avoidance.md#the-recurrence). All smaller regions use the original recurrence.

## Coarsenings of the components

On $`Z`$ a colour with $`t`$ components contributes $`2^{t-1}-1`$ to $`Y`$. Each complementary pair of nontrivial closed unions has one smaller member, and no component has fewer than two triples. Hence $`t\le5`$. Let $`N_j`$ count the coarsenings into $`j`$ closed parts of at least two triples each, summed over individual colours. A colour with $`t`$ components contributes the Stirling number of the second kind $`S(t,j)`$. For $`t=3,4,5`$,

```math
S(t,3)-S(t,4)-2S(t,5)=2^{t-1}-3
```

with values $`1,5,13`$. Thus on $`Z`$ when $`Y\ge2`$ the sum $`N_3-N_4-2N_5`$ is at most $`Y-2`$. It is zero for $`Y=0,1`$. We can therefore add

```math
\mathbb E[N_3 1_Z]-\mathbb E[N_4]-2\mathbb E[N_5]
```

to the starting bound. The last two terms allow all layouts, with the same minimum size of two triples per part.

For sizes $`k_i\ge2`$ summing to 11 there must be exactly one odd size, belonging to the part with the root. With $`b_j`$ sizes equal to $`j`$, the unconditioned expected number of such coarsenings is

```math
A(k_1,\ldots,k_s)
=\frac{33\cdot11!\cdot16!}{33!\prod_j b_j!}
  \prod_{i=1}^s\frac{(3k_i)!}{k_i!\lfloor3k_i/2\rfloor!}.
```

Indeed distribute the sixteen ordinary matching edges among the parts and give the root mate to the odd part. The probability that a fixed ordered division of points is realized by groups of triples is the multinomial count of divisions of blocks divided by that of points. Divide by the symmetries of equal sizes. Use this formula directly for the negative terms, with sizes $`(2,2,2,5),(2,2,3,4)`$ and $`(2,2,2,2,3)`$.

For the positive term the possible sizes are $`(2,2,7),(2,3,6),(2,4,5),(3,4,4)`$. Conditional on realizing the division, the three partitions are independent. If part $`i`$ has $`h_i`$ forbidden triples inside it, let $`v_i(h_i)`$ be the lower avoidance bound for its size. Each marginal mean $`\mu_m(k_i)`$ of $`h_i`$ is the [closed-support mean](avoidance.md#applying-the-tables), since each choice of matching edges for that part has the same number of extensions. For any fixed prices $`a_i`$ we may multiply $`A`$ by the following lower bound on the mean conditional avoidance probability,

```math
\min_{h_1,h_2,h_3}\left(\prod_i v_i(h_i)+\sum_i a_i h_i\right)
-\sum_i a_i\mu_m(k_i).
```

The minimum uses every possible table index, with the same restrictions for odd sizes and for size two as in the starting count. Take the better of zero and two such bounds. Write $`B_m`$ for the improved starting bound. Its minimum over $`176\le m\le528`$ is at least 76,171 ppm, giving at least 38,085 ppm for $`W\cup E`$.

## Which charges can be discarded?

Use the [All test](repair.md#a-bound-on-the-exceptional-layouts). Fix a colour $`c`$ and a closed support $`S`$ of $`3k`$ ordinary points, $`2\le k\le5`$. Condition on realizing $`S`$ as a union of blocks. Its ordinary complement $`P`$ has $`y=33-3k`$ points. Let $`H`$ be the number of forbidden triples inside $`P`$.

On an eligible layout with this failed cut, let $`R`$ count repairs and $`D_d`$ count exchanges across the cut breaking colour $`d\ne c`$. The nonnegative charges $`F_d`$, including $`F_c`$, from that test satisfy

```math
\sum_d F_d\ge \sigma_k+\sum_{d\ne c}D_d-2R
  \ge\sigma_k-2L_0-L_1,\qquad
72(\sigma_2,\sigma_3,\sigma_4,\sigma_5)=(4056,5364,5796,6232).
```

Indeed the costs of the repairs sum to at least $`2R-2L_0-L_1`$. Every layout in $`E\setminus E_q`$ therefore contributes at least $`\sigma_k-q`$. We may restrict all the charges to $`Z`$ since every eligible layout avoids forbidden triples.

Work with one charge $`F=F_d`$ at a time. Record $`z`$ indicating that the root mate of $`d`$ lies in $`S`$, and $`g`$ counting its internal ordinary edges there. In $`P`$ there are

```math
n_r=1-z,\qquad n_b=3k-z-2g,\qquad n_i=(y-n_r-n_b)/2
```

root mates, endpoints matched across the cut and internal pairs, respectively. With $`n_b=0`$, a colour other than $`c`$ cannot succeed and has charge zero. We use that signature to record the charge of $`c`$ itself.

For a triple in $`P`$ let its type $`t`$ record the numbers $`r,b,l`$ of root mates, cross endpoints and whole internal pairs it contains. It also has $`f=3-r-b-2l`$ single ends from internal pairs. For ordered disjoint triples of types $`t,u`$, let $`a`$ count matching edges joining them. The checker encodes $`t=8r+4l+b`$.

Permuting the points of $`P`$ while preserving these matching classes, with their partners in $`S`$ permuted correspondingly, acts transitively on triples of a given type and on ordered pairs of given types and link count. Indeed one can match up the root mates, cross endpoints, full pairs, linked pairs and then the remaining single ends. The charge depends only on the matching on positions and the two sides. For $`d=c`$ it uses the connected graph on each side. Hence each of the following weighted probabilities depends only on the indicated types. Put $`w=\mathbb E F`$, $`D=\binom{y-1}2`$ and $`D'=\binom{y-4}2`$. For $`w>0`$ use

```math
s_t=\frac D w\mathbb E[F\,1_{\{T\text{ is a block}\}}],
\qquad
j_{tua}=\frac{DD'}w\mathbb E[F\,1_{\{T,U\text{ are blocks}\}}].
```

Compute each expectation above by averaging $`F`$ times the number of such blocks or ordered block pairs, then dividing by the number of point triples or ordered disjoint point triples of those types. For a triple this denominator is

```math
\binom{n_r}r\binom{n_b}b\binom{n_i}l\binom{n_i-l}f2^f.
```

For the second triple choose $`a`$ of the first triple's $`f`$ unmatched partners, then use the same formula for its remaining entries with counts $`n_r-r,n_b-b,n_i-l-f`$ and with $`a`$ fewer single ends required. The matching counts and their weights are those of the [crossing checker](repair.md#replaying-the-checks).

## Two terms of inclusion and exclusion

Remove from the $`H`$ forbidden triples the $`n_r n_i`$ consisting of this root mate and a whole pair. Each is necessarily forbidden. Call the remaining family $`\mathcal H`$ and put $`h=H-n_r n_i`$. Independently retain each member of type $`t`$ with probability $`p_t=1/\max(1,s_t)`$. The probability that a retained member occurs as a block gives a lower bound on the probability of violating $`Z`$. With nonnegative weights $`F`$, the first two inclusion-exclusion terms give

```math
\mathbb E[F\,1_{Z^c}]
\ge\frac wD \left(
 \sum_{T\in\mathcal H}p_t s_t
 -\frac{1}{2D'}\sum_{T,U\in\mathcal H,\ T\cap U=\varnothing}p_tp_uj_{tua}
\right).
```

The second sum is ordered. We now bound the two terms together using only the signature and $`H`$. Use the [degree and disjointness bounds](avoidance.md#disjoint-pairs-inside-a-region). In the original forbidden family on $`P`$ every point has degree between $`y-17`$ and $`M=\lfloor3(y-1)/2\rfloor`$, and every pair has degree at most three.

* The number of ordered disjoint pairs in $`\mathcal H`$ is at most $`h(h+8)-\lceil9h^2/y\rceil`$ by the degree-square identity applied to this subfamily.
* For each $`T\in\mathcal H`$ the number of disjoint partners is at most $`H-3(y-17)+8`$ by inclusion and exclusion on its three points. If the root mate is in $`P`$ but outside $`T`$, subtract another $`n_i-3`$, since at most three removed triples could meet $`T`$.
* Over disjoint partners of $`T`$, the sum of $`a`$ is at most $`f(M-n_r)`$. Each of the $`f`$ available partners is in at most $`M`$ triples and loses one when the root mate is present. The sum of $`\binom a2`$ is at most $`3\binom f2`$ by the pair degree bound.
* For each type let $`C_t`$ be an upper bound on its population. Start with its point triple count. A root mate gives an upper bound $`M-n_rn_i`$, a full pair gives $`(3-n_r)n_i`$, and the two together give zero. For $`b\ge2`$ also use $`3\binom{n_b}2`$. For $`b=3`$ divide this last bound by three because each such triple uses three cross-endpoint pairs.

Here is how the [integer prices](cost-one.prices) apply these bounds. In units $`1/(2Q)`$, $`Q=10^5`$, charge each ordered pair a residual $`A`$ and a fee at each end. The fee at $`T`$ is

```math
b_t+c_t a+e_t\binom a2+v_{tu}
```

with nonnegative integer coefficients. Each price row begins with $`k,z,g`$. Subsequent entries give type, index and value. Indices $`-3,-2,-1`$ select $`b_t,c_t,e_t`$, and a nonnegative index $`u`$ selects $`v_{tu}`$. Missing entries are zero. Choose $`A`$ as the least nonnegative integer making the total at least $`2Qp_tp_uj_{tua}`$ for every possible pair. For fixed $`T`$ bound the sum of its fees by $`K_t`$ using the displayed partner bounds and $`\sum_u v_{tu} C_u`$ for the last term. Both endpoints have the same total over ordered pairs.

Thus a lower bound for the quantity in parentheses, in units $`1/(4QD')`$, is obtained by assigning each triple cost $`4D'\lfloor Qp_ts_t\rfloor-2K_t`$, filling the cheapest types first up to $`C_t`$ until there are $`h`$ triples, then subtracting $`A`$ times the ordered pair bound. Multiply by $`w/D`$ with the indicated scale and round down in units of $`10^{-9}`$, using zero if the bound is negative. Call the result $`R_{kzg}(H)`$. Infeasible counts may use zero.

## Combining the bounds

For $`d\ne c`$ write the upper bound on its remaining expected charge as

```math
\big(w_{kzg}-b_{kzg}\big)-\big(R_{kzg}(H)-b_{kzg}\big).
```

Here $`b_{kzg}`$ can be any fixed number for each signature. Use the value returned by the same calculation at $`H=261,177,120,0`$ respectively for $`k=2,3,4,5`$. Both terms are zero when $`n_b=0`$. The second term can have either sign.

For the first term use the [alternating cycle average](repair.md#averaging-the-signatures-by-alternating-cycles) over supports of $`c`$. For each pair of colours there are 176 possible lists of cycle lengths with the root cycle distinguished. A bit on each $`c`$-edge indicates selection. On the root cycle initialize the first bit to $`k\bmod2`$, count adjacent pairs of ones along the path and record its last bit as $`z`$. For each remaining cycle try both initial bits and include the wraparound pair. The sum of the adjacency counts is $`g`$. Keep selections with $`\lfloor3k/2\rfloor`$ ones outside the first bit of the root cycle. The checker combines counts by addition of the two statistics and multiplication of their multiplicities. Take the largest average over the lists and multiply by 32.

For the second term use that at each fixed support exactly $`3k-(k\bmod2)`$ of the 32 colours have $`z=1`$, and the sum of their $`g`$ values over all 32 is $`G=\binom{3k}2-\lfloor3k/2\rfloor`$. Subtract a trial slope times $`g`$ on each signature, take the minimum at each $`z`$, sum with these multiplicities, and add the slope times $`G`$ back. Each trial gives a lower bound at this $`H`$. The checker tries zero and rounded slopes between pairs of entries. Include the deduction $`R_{kzg}(H)`$ for $`d=c`$ separately, with its own $`n_b=0`$ signature.

Average this total deduction from below using its lower convex envelope at the known mean $`\mu_m(11-k)`$ of $`H`$. The [two-region bounds](avoidance.md#reduction-and-labels) apply with $`s=3k`$ and $`C=528-3sy/2`$. At most $`\binom s2`$ labels lie inside $`S`$, so we use

```math
\max\left(0,\frac{C-\binom s2}3,C-\binom s2-(528-m)\right)
\le H\le\min\left(C,m-\frac{528-C}3\right).
```

Adding the unadjusted expected charge for $`c`$ to the first-term bound and subtracting the averaged deduction gives an upper bound $`U_{mk}`$ on the average sum of charges restricted to $`Z`$. There are $`33\binom{16}{\lfloor3k/2\rfloor}`$ labelled supports, each realized with probability $`\binom{11}k/\binom{33}{3k}`$. Thus

```math
2\Pr(W)+\Pr(E_q)\ge
B_m-\sum_{k=2}^5 A_{mk}\frac{\sigma_k}{\sigma_k-q},
\qquad
A_{mk}=
\frac{33\binom{16}{\lfloor3k/2\rfloor}\binom{11}k}{\binom{33}{3k}}
\frac{U_{mk}}{\sigma_k}.
```

The checker evaluates this for all 353 integer values of $`m`$. The minima for all five rows occur at $`m=406`$ in this bound.

## Cycles of repairs when there is no win

Assume there is no winning layout. Include, alongside $`E`$, the layouts $`J`$ with one failed colour and exactly two components in it, one being a single triple with the root. Join layouts by repairs of cost one. Each such repair leads to another vertex. Indeed the newly failed colour has exactly two components since adding an edge between the exchanged positions reconnects it. Reversing the exchange repairs the new failure and restores the old one. Distinct exchanges give distinct neighbours, as each changed triple retains a pair from exactly one of the two original triples. The maximum degree is at most $`9\cdot5\cdot6=270`$ since any repair crosses the failed cut.

Let $`e=\Pr(E)`$ and $`j=\Pr(J)`$. There are $`N=33!/((3!)^{11}11!)=599606337852121600000`$ layouts. The isolated triple of a layout in $`J`$ has exactly one label, and all other blocks avoid forbidden triples. Of the $`m`$ forbidden triples at most $`\lfloor(3m-528)/2\rfloor`$ have just one label, since the other multiplicities are at most three. A fixed triple occurs with probability $`1/\binom{32}2=1/496`$. Among the remaining 30 points there are at least $`m-136`$ forbidden triples by the [intersection count](avoidance.md#the-recurrence). With $`V_m`$ the maximum upper avoidance bound on 30 points over this range of feasible counts, we get

```math
j\le J_m=\frac{\lfloor(3m-528)/2\rfloor V_m}{496}.
```

Write $`D_E`$ for the sum of degrees on $`E`$. Each layout in $`E`$ has a unique failed cut. The charge divided by $`\sigma_k`$ there is at least $`1-L_1/\sigma_k`$, and its expectation, extended by zero off $`E`$, is at most $`\sum_k A_{mk}`$. Since $`L_1`$ is the degree and $`\sigma_k\ge4056/72`$,

```math
D_E/N\ge\frac{4056}{72}\left(e-\sum_k A_{mk}\right).
```

The checker verifies for every $`m`$ that

```math
\frac{4056}{72}\left(B_m-\sum_k A_{mk}\right)-2B_m-J_m
\ge 0.089.
```

Since $`e\ge B_m`$, we have $`D_E-(2e+j)N\ge0.089N`$. An edge within $`E`$ contributes twice to $`D_E`$, and an edge between $`E`$ and $`J`$ contributes once. In a forest the former edges number at most $`eN`$ and all edges at most $`(e+j)N`$, contradicting the bound. In particular the graph has a nonempty 2-core.

For the quantitative assertion, prune vertices of degree at most one. The sum of degrees on the remaining $`E`$ minus twice their number and minus the number of remaining $`J`$ cannot decrease. Removing an $`E`$ vertex costs at most two in the sum, and removing a $`J`$ vertex costs at most one. For the resulting $`v`$ vertices and $`M`$ edges the expression is at most $`2(M-v)`$, since all remaining $`J`$ have degree at least two. Thus

```math
M-v\ge0.044N.
```

After removing the vertices of fewer than $`10^{13}`$ cycles of length at most $`2000`$ and pruning again, the excess $`M-v`$ has dropped by at most $`270\cdot2000\cdot10^{13}<0.010N`$. Writing $`M,v`$ for the new counts, the graph is nonempty and $`M-v\ge 0.034N\ge v/30`$ since $`v\le N`$.

For completeness we give the short walk argument for finding the next cycle, following [Alon, Hoory and Linial, *The Moore bound for irregular graphs*](https://web.math.princeton.edu/~nalon/PDFS/ahl1.pdf#page=2). Start with a uniform directed edge, and at every step choose uniformly among continuations without immediate reversal. The directed edge stays uniform, since each edge leaving a vertex of degree $`d`$ has $`d-1`$ equiprobable predecessors. For the degree $`d`$ at the end of a uniform directed edge,

```math
\mathbb E\log_2(d-1)
=\frac{\sum_x d_x\log_2(d_x-1)}{2M}
\ge\frac{3(M-v)}M\ge\frac3{31}.
```

Indeed $`(d-1)^d\ge 2^{3(d-2)}`$ by direct comparison for $`2\le d\le8`$ and by $`d-1\ge8`$ thereafter. For a sampled walk of length $`1000`$ the reciprocal of its probability is $`2M`$ times the product of $`d-1`$ at the $`999`$ intermediate visits. Its expectation is the number of possible walks. By convexity of the exponential it is at least $`2M\cdot2^{999\cdot3/31}>2M\cdot2^{70}>v^2`$, using $`v\le N<2^{70}`$. Without a cycle of length at most $`2000`$ each walk would be a simple path uniquely determined by its ordered endpoints, which is impossible. Iteration gives at least $`10^{13}`$ vertex-disjoint cycles of repairs, each of length at most $`2000`$.

## Steiner colourings

For a [Steiner colouring](repair.md#steiner-colourings), $`m=176`$ and $`q=42`$ gives at least 4,993 ppm in the weighted bound. If there is no win, at least that fraction of all layouts have at least **43 repairs of cost one** each.

Under this same hypothesis the graph of eligible layouts joined by repairs of cost one has a nonempty **20-core**. Indeed such a repair is reversible and leads to another eligible layout. A newly failed colour has exactly two components, since adding an edge between the exchanged positions reconnects it. An isolated triple with the root would break all three of its labelling colours. Distinct repairs give distinct neighbours since each replacement triple retains two points of exactly one original triple. Thus degree equals $`L_1`$. Each eligible start has a unique failed cut, and its normalized charge is at least $`1-L_1/\sigma_k`$. As $`\Pr(E)\ge B_{176}`$, the mean degree is at least

```math
\frac{4056}{72}\left(1-\frac{\sum_k A_{176,k}}{B_{176}}\right)>39.
```

Successively deleting vertices of degree at most 19 cannot empty a graph with more than 19 edges per vertex.

## Replay

From this directory, use Bash, Python 3.8 or later and a C++17 compiler with 128-bit integers.

```sh
set -o pipefail
g++ -std=c++17 -O3 -Wall -Wextra -Werror cost-one.cpp -o cost-one
./cost-one | python3 -I -B cost-one.py
```

The [C++ program](cost-one.cpp) reuses [the avoidance recurrence](avoidance.cpp) and [the graph enumeration](repair.cpp). It bounds the sorted degrees and prints the coarsening prices and lower bounds followed by integer sums of $`72F`$ for each signature, both alone and with one or two marked blocks. The [Python program](cost-one.py) uses the fixed prices, integers and exact fractions to check the inequalities and final bounds. The prices were selected by numerical optimization. Their validity is checked directly without assuming optimality. Clear1nsight used OpenAI Codex to develop the argument and checks. This is a written proof with finite arithmetic checks. No Lean verification is claimed.
