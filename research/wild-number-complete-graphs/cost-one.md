# Repairs breaking at most one other colour

For every minimum proper edge colouring of $`K_{33}`$ or $`K_{34}`$, we can either win or find a layout with a single disconnected colour and **seven distinct exchanges** each of which connects that colour and breaks at most one other. At order 34 the singleton can be prescribed. If there is no winning layout, at least **468 layouts per million** admit **thirteen** such exchanges each. In the latter case there are also [cycles of reversible repairs](#cycles-of-repairs-when-there-is-no-win), allowing a single isolated triple on intermediate layouts. For at most 331 distinct forbidden triples the cycles can be chosen [entirely within the eligible layouts](#cycles-entirely-within-the-eligible-layouts).

This is a written partial result on #155 ([tracking note](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7655134056)) and [Dawkins, Nappo, Tong and Zimbizi, Conjecture 6.1](https://arxiv.org/html/2610.22142v1#S6). A newly failed colour can replace the old one. Different exchanges can break the same colour. A win gives 22 wild edges by taking a tree on each triple. The argument leaves the unrestricted cases open.

## Precise statement

Use a one-factorization on 34 points with a prescribed root and take a uniform partition of the other 33 points into eleven triples. By [root completion](order-39/README.md#reduction-to-triples) this deals with both orders. A colour succeeds if its matching connects the layout after contracting the triples. Write $`W`$ for a win, when all colours succeed, and $`E`$ for an eligible layout, when one colour fails and it has exactly two components, each with at least two triples. A repair exchanges two ordinary points of different triples to make the failed colour succeed. Its cost counts the other colours it breaks.

On $`E`$ let $`L_0,L_1`$ count repairs costing exactly zero and one. For each integer $`q`$ in the table put

```math
E_q=E\cap\{2L_0+L_1>q\}.
```

| $`q`$ | Lower bound on $`2\Pr(W)+\Pr(E_q)`$ in ppm | Minimum number of repairs of cost at most one on $`E_q`$ | Minimum if there are no wins |
| ---: | ---: | ---: | ---: |
| 0 | 15,430 | 1 | 1 |
| 2 | 13,355 | 2 | 3 |
| 4 | 11,135 | 3 | 5 |
| 6 | 8,757 | 4 | 7 |
| 8 | 6,201 | 5 | 9 |
| 10 | 3,446 | 6 | 11 |
| 12 | 468 | 7 | 13 |

On $`E_q`$, the inequality $`2(L_0+L_1)\gt q`$ gives the third column. As $`W`$ and $`E_q`$ are disjoint, half the weighted bound is a lower bound on $`\Pr(W\cup E_q)`$. Thus at least 7,715 layouts per million win or admit a repair of cost at most one. A cost-zero repair wins, so in the absence of a win every repair costs at least one.

Krystian Boruszewski's [one-failure theorem](https://github.com/NOELOO6/wild-number/tree/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/two-triple-cuts/one-failure) gives starting layouts, and his [order-15 transfer](https://github.com/NOELOO6/wild-number/tree/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k15/swap-protection) uses prices to study exchanges.

At order 33 his [repair count](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/two-triple-cuts/repair-distribution.md#L40-L56) gives 144 exchanges fixing the only failed colour without bounding their cost. His [conditional repairs](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/two-triple-cuts/conditional-repairs.md#L29-L32) give 49 exchanges preserving all successful colours on a start which may have several failures. The present result controls both the start and the number of other colours broken by each exchange.

We build on [#3155](https://github.com/1337isnot1337/solved-conjectures/pull/3155), which gives the [order-33 starting count](avoidance.md) and the [crossing bound](repair.md). The latter gave cost two in general and cost one with at most 311 distinct rooted triples. The [single-failure example](switch33.md#two-examples) precludes a cost-one guarantee from every eligible layout.

We improve the starting count by controlling the degrees of repeated triples, bounding second moments on closed supports and counting partitions in which one colour has several components. We then remove from the repair estimate contributions from layouts containing a forbidden triple.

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

Substitute the upper bound on $`A`$ and round the right side down. Subtract this from $`m(m-1)`$ for a lower bound on the ordered disjoint count. Use it alongside the original bounds at the top step of the [avoidance recurrence](avoidance.md#the-recurrence). Recursive calls on smaller regions use the original recurrence.

## Second moments on closed supports

We sharpen the upper bound on $`\mathbb E[Y1_Z]`$ from [the cut calculation](avoidance.md#applying-the-tables). For either side of a cut use $`q=3k`$, $`2\le k\le9`$, $`b=\lfloor q/2\rfloor`$ and $`\epsilon=k\bmod2`$. For each colour $`c`$ choose $`b`$ of its 16 ordinary edges and include its root mate exactly when $`\epsilon=1`$. Write $`h`$ for the number of distinct forbidden triples in the resulting support.

If the support is odd, it contains $`b`$ mandatory forbidden triples, one per selected edge with the root mate. Each other forbidden triple is disjoint from at most $`b-2`$ of them, since it either meets the mate or uses points from at least two selected edges. The ordered disjoint count is therefore at most

```math
(h-b)(h-b-1)+2(h-b)(b-2)=(h-b)(h+b-5).
```

Use this at the first avoidance step on the odd side of each cut.

For a fixed $`c`$, discard all triples through the root mate when $`\epsilon=0`$. When $`\epsilon=1`$, set aside the 16 triples consisting of its root mate and an ordinary edge of $`c`$. They contribute exactly $`b`$ on every choice of edges. Each remaining forbidden triple meets two or three ordinary edges of $`c`$. Call this set of edges its footprint. Summed over $`c`$, the numbers with the two footprint sizes are

```math
a_2=(1+\epsilon)(3m-528),\qquad a_3=27m+528
```

by the [four incidence counts](avoidance.md#applying-the-tables). For a set $`J`$ of $`j`$ ordinary edges of $`c`$, let $`X_J`$ count remaining triples whose footprint contains $`J`$ and $`R_J`$ count those among them with footprint size two. Use the following upper bounds on the indicated sums over $`c,J`$.

| $`j`$ | $`\sum X_J^2`$ | $`\sum X_JR_J`$ | $`\sum R_J^2`$ |
| ---: | ---: | ---: | ---: |
| 0 | $`33(m-16)^2`$ if odd, $`27m^2+A`$ if even | $`(m-16)a_2`$ | $`32(1+\epsilon)a_2`$ |
| 1 | $`27A+9m^2-186m+528+B`$ | $`92\cdot2a_2`$ | $`(32+4\epsilon)2a_2`$ |
| 2 | $`12(a_2+3a_3)`$ | $`12a_2`$ | $`(4+4\epsilon)a_2`$ |
| 3 | $`8a_3`$ | 0 | 0 |

Here use the preceding bound on $`A`$ and $`B\le12m-3\cdot528`$, since $`t_P^2\le4t_P-3`$ and $`\sum_P t_P=3m`$. The linear sums of $`X_J,R_J`$ are $`\binom2j a_2+\binom3j a_3`$ and $`\binom2j a_2`$. The following counts give the entries.

* For $`j=0`$, the number remaining is $`m-16`$ if odd and $`m-d_v`$ if even, where $`v`$ runs once through all points as root mate. Each whole edge gives at most two remaining triples. The mate contributes at most $`48-16`$ more when included.
* For $`J=\{xy\}`$, $`X_J\le d_x+d_y-t_{xy}-1`$, removing the mandatory triple after counting the union. This is at most 92 since at most 45 labels through $`x`$ avoid $`y`$. Squaring the bound and summing once over each pair gives the displayed expression by $`\sum_v d_v=3m`$ and $`\sum_{P\ni v} t_P=2d_v`$. For $`R_J`$ there are at most two remaining triples using $`xy`$ and two per other whole edge. If odd, the pairs joining the mate to $`x,y`$ each give at most two more after removing the mandatory triple.
* For two edges, the four pairs across them give at most 12 triples. For a footprint of size two choose one whole edge and a point of the other, or in the odd case the mate and one point from each. For three edges choose one point per edge.

Write $`P_j,Q_j,T_j`$ for the three table entries. Sum over the $`n=33\binom{16}b`$ choices of colour and support. We have

```math
\sum (h-\epsilon b)^2\le
\sum_{j=0}^3\left(
P_j\binom{10}{b-6+j}
+2Q_j\binom{10}{b-5+j}
+T_j\binom{10}{b-4+j}
\right).
```

Indeed for an ordered pair of footprints of sizes $`u,v`$ meeting in $`r`$ edges, the number of choices containing both is

```math
\binom{16-u-v+r}{16-b}
=\sum_{j=0}^r\binom rj\sum_{i=0}^{6-u-v}
 \binom{6-u-v}i\binom{10}{b-6+j+i}.
```

The equality is Vandermonde’s identity for group sizes $`r,6-u-v,10`$, with out-of-range binomials zero. In the sum over pairs, $`\binom rj`$ counts common $`j`$-sets of edges, and $`6-u-v`$ counts the footprints of size two among the pair. Thus the three coefficients for $`i=0,1,2`$ sum over pairs to the three indicated products, with a factor of two for the middle one. Add $`\epsilon(2b\sum h-b^2 n)`$ to bound $`\sum h^2`$, using the known first moment.

Let $`h,h'`$ be the counts on the two sides, $`u(h),u'(h')`$ the upper avoidance bounds, $`\mu,\mu'`$ the means and $`V,V'`$ the upper bounds just proved on the mean squares. For new price variables $`a,b,c,d`$ with $`c,d\ge0`$ the mean conditional avoidance probability is at most

```math
\max_{h,h'}\big(u(h)u'(h')+a h+b h'-c h^2-d(h')^2\big)
-a\mu-b\mu'+cV+dV'.
```

This follows by taking expectations after bounding the expression inside the maximum. The function `corrected` in [the checker](cost-one.cpp) uses the same admissible count ranges as the linear bound and five price rows per cut size, in units of $`10^{-8}`$. It rounds upper bounds upwards and takes the best bound including the original linear one.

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

The minimum uses every possible table index, with the same restrictions for odd sizes and for size two as in the starting count. Take the better of zero and two such bounds. Write $`B_m`$ for the improved starting bound. Its minimum over $`176\le m\le528`$ is at least 79,442 ppm, giving at least 39,721 ppm for $`W\cup E`$.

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

The checker evaluates this for all 353 integer values of $`m`$. The minima for all seven rows occur at $`m=527`$ in this bound. At $`m=528`$ the expression is negative for $`q=13`$. This limits what the estimate proves.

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
\ge 0.320.
```

Since $`e\ge B_m`$, we have $`D_E-(2e+j)N\ge0.320N`$. An edge within $`E`$ contributes twice to $`D_E`$, and an edge between $`E`$ and $`J`$ contributes once. In a forest the former edges number at most $`eN`$ and all edges at most $`(e+j)N`$, contradicting the bound. In particular the graph has a nonempty 2-core.

For the quantitative assertion, prune vertices of degree at most one. The sum of degrees on the remaining $`E`$ minus twice their number and minus the number of remaining $`J`$ cannot decrease. Removing an $`E`$ vertex costs at most two in the sum, and removing a $`J`$ vertex costs at most one. For the resulting $`v`$ vertices and $`M`$ edges the expression is at most $`2(M-v)`$, since all remaining $`J`$ have degree at least two. Thus

```math
M-v\ge0.160N.
```

After removing the vertices of fewer than $`10^{14}`$ cycles of length at most $`500`$ and pruning again, the excess $`M-v`$ has dropped by at most $`270\cdot500\cdot10^{14}<0.023N`$. Writing $`M,v`$ for the new counts, the graph is nonempty and $`M-v\ge 0.137N\ge v/8`$ since $`v\le N`$.

For completeness we give the short walk argument for finding the next cycle, following [Alon, Hoory and Linial, *The Moore bound for irregular graphs*](https://web.math.princeton.edu/~nalon/PDFS/ahl1.pdf#page=2). Start with a uniform directed edge, and at every step choose uniformly among continuations without immediate reversal. The directed edge stays uniform, since each edge leaving a vertex of degree $`d`$ has $`d-1`$ equiprobable predecessors. For the degree $`d`$ at the end of a uniform directed edge,

```math
\mathbb E\log_2(d-1)
=\frac{\sum_x d_x\log_2(d_x-1)}{2M}
\ge\frac{3(M-v)}M\ge\frac3{9}.
```

Indeed $`(d-1)^d\ge 2^{3(d-2)}`$ by direct comparison for $`2\le d\le8`$ and by $`d-1\ge8`$ thereafter. For a sampled walk of length $`250`$ the reciprocal of its probability is $`2M`$ times the product of $`d-1`$ at the $`249`$ intermediate visits. Its expectation is the number of possible walks. By convexity of the exponential it is at least $`2M\cdot2^{249\cdot3/9}>2M\cdot2^{70}>v^2`$, using $`v\le N<2^{70}`$. Without a cycle of length at most $`500`$ each walk would be a simple path uniquely determined by its ordered endpoints, which is impossible. Iteration gives at least $`10^{14}`$ vertex-disjoint cycles of repairs, each of length at most $`500`$.

## Cycles entirely within the eligible layouts

Continue assuming no win. Let $`s`$ be the number of forbidden triples with exactly one label. If

```math
4m+s\le1556\qquad\text{or}\qquad s\le181,
```

there are at least $`10^{12}`$ vertex-disjoint cycles of length at most $`2500`$ **using only eligible layouts**. This includes every $`m\le331`$, since $`s\le\lfloor(3m-528)/2\rfloor`$. If $`n_3`$ counts triples of multiplicity three, then $`s=2m-528+n_3`$. Thus the second condition includes every $`m\le354`$ with $`n_3=0`$.

We give extra weight to a broken colour only when it can be the sole failure isolating a triple. Fix $`c,S`$ as before and a successful colour $`d\ne c`$. Of the $`D_d`$ damaging crossing exchanges let $`r`$ isolate a triple with the root and let $`r_1`$ of those isolate a singly labelled triple. Any repair of cost one leading to $`J`$ counts in $`r_1`$. Thus if $`L`$ is the degree within $`E`$,

```math
\sum_{d\ne c}(D_d+r_1)\ge 2R-L.
```

For each successful colour in the [All test](repair.md#a-bound-on-the-exceptional-layouts) write $`f(x)=(x-Q\cdot Z_d)_+`$. The increase in charge from using $`D_d+r_1`$ is at most $`r_1\lambda`$, by convexity, where

```math
\lambda=\frac{f(D_d+r)-f(D_d)}r
```

for positive $`r`$, and zero otherwise. Bound the old charge on $`Z`$ as before and the increase on all layouts.

### Counting the increase

Write $`T`$ for the root mate of $`d`$ together with the ends of an ordinary matching edge $`a`$ of $`d`$. An exchange isolating $`T`$ must have had two of its points in one block and the third across the cut. There is then exactly one such exchange. Thus the $`r`$ exchanges divide into two groups.

* Each loop in the side opposite the root mate contributes one. The corresponding $`a`$ lies wholly on that side.
* If $`a`$ crosses the cut it contributes one exactly when its end on the root mate's side shares the mate's block.

These are all possibilities. Each exchange isolates just one rooted triple. There are at most six loops by the cycle rank of the connected graph on 12 vertices with 17 edges, and at most two exchanges in the second group, so $`r\le8`$. The existing counts of all damaging exchanges and of those leaving at least two triples on both sides give $`r`$ by subtraction.

For a fixed signature $`k,z,g`$ let $`j`$ count ends of $`a`$ in $`S`$. Write $`u_{kzgj}`$ for the conditional expectation of $`\lambda`$ times the indicator that this particular edge contributes an exchange, using zero on unsuccessful matchings. The expectation is identical for each edge with the same $`j`$ by symmetry of the assignment to positions. For each group above sum $`\lambda`$ times the group size with the usual matching weights, normalize by the matching count and divide by the number of possible edges. For the first group the divisor is $`g`$ when $`z=0`$ and $`17-3k+g`$ when $`z=1`$. For the second it is $`3k-z-2g`$. Set absent contributions to zero. The C++ sums use scale $`72\cdot840`$ since every possible positive $`r`$ divides 840. The Python checker rounds each $`u`$ up at scale $`10^9`$.

Fix a singly labelled $`T`$ with its unique colour $`d`$. Among the other 32 colours $`c`$, two have their root mate in $`T`$ and two have an ordinary pair in $`T`$. Indeed each group comes from two edges of the complete graph, after excluding $`d`$. The groups are disjoint because simultaneous occurrence would give another label. The other 28 have neither property.

For each $`k`$ and each of the three groups take the maximum sum of $`u_{kzgj}`$ over all supports of $`c`$ for any alternating cycle list and position of $`a`$ in that group. Denote the maxima for neither, root mate and pair by $`M_0,M_1,M_2`$. The usual cycle count now marks the edge $`a`$ of $`d`$ and records the sum $`j`$ of its two adjacent bits. On the root cycle the first ordinary edge of $`d`$ gives the root-mate group and the last ordinary edge gives the pair group. If these coincide the position is excluded. Other positions give neither. On a cycle away from the root one representative position suffices by rotation.

Sum over $`c`$ and multiply by the probability of realizing a support, as in the charge bound. Each singly labelled triple therefore adds at most

```math
\sum_{k=2}^5
 \frac{\binom{11}k(28M_0+2M_1+2M_2)}
      {\binom{33}{3k}\sigma_k}
\le \rho=\frac{230171}{10^9}
```

to the expected normalized charge.

### Degree and cycle bounds

Let $`D`$ be the degree sum in the graph induced on $`E`$. The same argument as for $`D_E`$ gives

```math
D/N\ge \frac{4056}{72}\left(e-\sum_k A_{mk}-\rho s\right).
```

The checker substitutes $`B_m`$ for $`e`$ to lower-bound $`D/N-2e`$, using the largest $`s`$ permitted by either condition and the multiplicity bounds. The minimum is at least $`0.048`$. Hence the number of edges minus vertices is at least $`0.024N`$. Apply the preceding cycle argument within $`E`$. Removing fewer than $`10^{12}`$ cycles of length at most $`2500`$ costs at most $`270\cdot2500\cdot10^{12}<0.0012N`$ in this excess. After pruning, $`M-v\ge v/45`$ and the walk argument with length $`1250`$ applies since $`1249\cdot3/46>70`$.

The same inequality gives nonempty cores within $`E`$ of minimum degree 3, 5, 10 and 20 when $`m`$ is at most 328, 317, 284 and 184 respectively. For a new one-factorization agreeing with a Steiner colouring on all but at most $`t`$ colours, $`m\le176+16t`$ and $`s\le16t+\binom t2`$. Changed colours supply at most $`16t`$ labels. An old triple labelled by a surviving colour can be singly labelled only if two other colours of its block were changed. A pair of changed colours determines a pair of old root mates, which belongs to just one Steiner block. For $`t=6,7,8,9,10`$ the checker obtains nonempty 12-, 10-, 8-, 6- and 2-cores within $`E`$, respectively. For each claimed core of minimum degree $`b`$, it checks $`D/N>2(b-1)e`$, which suffices by deleting vertices of degree below $`b`$.

At $`m=s=528`$ the bound using $`B_m`$ gives a negative estimate for $`D/N-2e`$. The general cycle argument still allows intermediate layouts in $`J`$.

## Steiner colourings

For a [Steiner colouring](repair.md#steiner-colourings), $`m=176`$ and $`q=42`$ gives at least 6,640 ppm in the weighted bound. If there is no win, at least that fraction of all layouts have at least **43 repairs of cost one** each.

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

The [C++ program](cost-one.cpp) reuses [the avoidance recurrence](avoidance.cpp) and [the graph enumeration](repair.cpp). It bounds the sorted degrees and support moments. It prints the coarsening prices and lower bounds followed by the signature counts for isolating a triple and integer sums of $`72F`$ for each signature, both alone and with one or two marked blocks. The [Python program](cost-one.py) uses the fixed prices, integers and exact fractions to check the inequalities and final bounds. The prices were selected by numerical optimization. Their validity is checked directly without assuming optimality. Clear1nsight used OpenAI Codex to develop the argument and checks. This is a written proof with finite arithmetic checks. No Lean verification is claimed.
