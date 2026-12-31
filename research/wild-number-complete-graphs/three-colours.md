# Three different sole failures with no restriction on the forbidden triples

Fix any one-factorization of $`K_{34}`$ and any singleton root. Partition the other 33 vertices into eleven triples. A colour fails if its matching does not connect all twelve blocks after contraction. A winning layout has no failures. In an eligible layout just one colour $`c`$ fails, with exactly two components, each containing at least two triples.

**If there is no win**, the following lower bounds hold. A cost-one repair at an eligible centre is an exchange between two triples which connects $`c`$ and leaves exactly one new failure. Each line counts centres among **all** layouts. All requirements in one line hold at the same centres.

| $`q`$ | Centres per million | Cost-one repairs | Of these, choices keeping any specified other colour connected | Ordered paths using different block pairs |
| ---: | ---: | ---: | ---: | ---: |
| 0 | 1,318 | 21 | 1 | 24 |
| 1 | 66 | 22 | 2 | 48 |

Each path goes from a neighbour back to the centre and out to a second neighbour. The three successive failures are **single and pairwise different**. The two exchanges use different pairs of blocks. They may share a point. Both directions count. The choice of neighbours is part of the conclusion. Over the whole space these paths number at least **2.182608 times the number of layouts**.

The [previous calculation](two-exchange.md#protecting-one-colour-at-cost-one) guaranteed three consecutive distinct sole failures up to 366 distinct forbidden triples. Here the count runs through all $`176\le m\le528`$. We use the same local test as [#3943](https://github.com/1337isnot1337/solved-conjectures/pull/3943). The changes are a sharper starting estimate and a count of marked blocks **jointly across all 33 colours**, including colours that make no contribution to the charge.

This is partial progress on [Dawkins, Nappo, Tong and Zimbizi, Conjecture 6.1](https://arxiv.org/html/2610.22142v1#S6) at orders 33 and 34, via [root completion](order-39/README.md#reduction-to-triples). It leaves one failure at the end. We build on Krystian Boruszewski's [one-failure argument](https://github.com/NOELOO6/wild-number/tree/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/two-triple-cuts/one-failure) and [repair counts](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/two-triple-cuts/repair-distribution.md), the [avoidance](avoidance.md) and [crossing](repair.md) calculations from [#3155](https://github.com/1337isnot1337/solved-conjectures/pull/3155), and the [marked counts](cost-one.md) from [#3830](https://github.com/1337isnot1337/solved-conjectures/pull/3830).

## From the score to paths

Use [test 1](two-exchange.md#the-tests) for the cut of $`k`$ triples on the smaller side, $`2\le k\le5`$. Let $`R`$ count repairs of $`c`$, $`T`$ sum their costs, and $`D_d`$ count all crossing exchanges disconnecting $`d\ne c`$. The total charge $`F`$ satisfies

```math
F\ge s_k+u_k+T+\sum_{d\ne c}(D_d-u_k)_+-2R,
\quad
72s=(4968,5880,6639,6732),\quad u=(20,26,30,32).
```

Indeed $`T\le\sum D_d`$ and $`s_k`$ is the normalized threshold, the original threshold less the cap $`u_k`$. Write $`E_q`$ for the eligible centres with $`F\lt s_k-q`$. If no single exchange from such a centre wins, the number $`L`$ of cost-one repairs satisfies

```math
L\ge2R-T\ge u_k+q+1+\sum_{d\ne c}(D_d-u_k)_+ .
```

In particular $`L\ge21+q`$ and $`L-D_d\ge q+1`$ for every $`d`$.

We prove the following more general count for **every** nonnegative integer $`q`$. Group the moves by their new failure. Split the groups into two sides of sizes $`n\le m'`$. We can ensure either $`n\ge q+1`$ or $`m'\le2n`$. Indeed put $`p=\min(q+1,\lceil L/3\rceil)`$. If a group has size at least $`p`$, take it against its complement, whose size is at least $`q+1`$. Otherwise accumulate groups until reaching $`p`$. The total taken is at most $`2p-2`$, leaving at least $`p`$ moves.

Reverse any move from the smaller side, then take a move of the other side. The failure colours at the ends differ. Exclude pairs of moves using the same block pair. If a block pair supports $`a,b`$ moves on the respective sides, then $`a+b\le9`$. Hence $`ab\le8a`$ and $`4ab\le9(a+b)`$. With $`h`$ excluded pairs in this direction, the count remaining is at least

```math
nm'-h\ge12(q+1).
```

* When $`m'\le2n`$, use $`nm'\ge2L^2/9`$ and $`4h\le9L`$. This gives at least $`12(L-20)`$ since $`8L^2-513L+8640\gt0`$.
* Otherwise $`n\ge q+1`$. Use $`h\le8n`$. If $`m'\ge20`$ the result follows at once. If $`m'\lt20`$ then $`n\le12`$ and $`n(m'-8)\ge n(13+q-n)\ge12(q+1)`$ by $`(n-q-1)(12-n)\ge0`$.

Reversing the paths doubles the count. Different moves give different neighbouring partitions since each changed triple retains two points of exactly one original block.

The finite calculation below gives $`2\Pr(W)+\Pr(E_q)`$ at least the indicated bound, where $`W`$ is the event of a win. It also gives the following statement allowing wins. Write $`P_q`$ for the centres of $`E_q`$ with no winning neighbour. At most $`\binom{11}2\cdot9=495`$ centres are adjacent to any win. Thus

```math
497\Pr(W)+\Pr(P_q)\ \ge\
\begin{cases}
1318/10^6 & q=0,
\\ 66/10^6 & q=1.
\end{cases}
```

For instance, if at most one layout per million wins, at least **821 centres per million** meet the first row with no winning neighbour.

There is a stronger count of paths over the whole space. If no win exists and there are $`N`$ layouts, they give at least **$`2.182608N`$ ordered paths** with three distinct sole failures using different block pairs. To see this, at each centre in $`E_0`$ take $`q+1=\lceil s_k-F\rceil`$ in the preceding argument. The number of paths there is at least $`24(s_k-F)`$. As $`s_k\ge69`$ this is at least $`1656(1-F/s_k)`$. Outside $`E_0`$ in $`E`$ this last expression is nonpositive, so we may sum over all of $`E`$. The same estimate that gives the first row thus supplies a total of at least $`1656\cdot1318N/10^6`$ paths.

## Distinct starts and endpoints

Continue to suppose there is no win. Work with unlabelled partitions, so $`N=33!/(6^{11}11!)=599606337852121600000`$. These paths have at least **$`0.727536N`$ distinct ordered endpoint pairs**, each at exchange distance exactly two. At least **$`0.0003954N`$ distinct partitions** occur as a start.

First, the endpoints differ on exactly three or four triples. Each new triple retains two points of a unique triple at the centre. If the two moves touch a common triple, its two images differ since the imported points come from different triples. Thus one exchange cannot suffice.

Given the endpoints, common triples are unchanged throughout. In the three-triple case the centre keeps one affected triple from each endpoint, necessarily disjoint. Each affected triple of the first endpoint meets at least two of the last endpoint's affected triples, so there are at most three disjoint choices. The remaining three points give the last triple of the centre. In the four-triple case the moves are on disjoint block pairs. The bipartite intersection graph of the affected triples at the endpoints consists of two disjoint copies of $`K_{2,2}`$. The centre keeps two affected triples from each endpoint, hence it keeps one whole pair from the first and the opposite pair from the last. There are at most two choices. The moves are unique given the centre. Dividing the total path count by three proves the first assertion.

For the second, call a move at a centre in $`E_0`$ usable if it can be reversed as the first step of a counted path. An unusable move requires every move of any other failure colour to use its own block pair. There is at least one such other move since $`L-D_d\ge1`$. Two unusable moves cannot use different block pairs. They would need the same failure colour, leaving no place for another colour. Furthermore, there is a move outside any one pair of blocks since $`L\ge21`$. If there is an unusable move, all the unusable moves have the failure colour of this outside move. A move of another colour therefore occupies one of the nine places on their block pair. So at most eight moves are unusable.

This gives at least $`L-8\ge u_k-8+s_k-F\ge81(1-F/s_k)`$ usable moves. Summing as before gives at least $`81\cdot1318N/10^6`$ incidences of starts with centres. At a start the unique failing colour has to be repaired in one move to get to the centre. Such a move must touch every component of that colour, since an untouched component stays closed. So there are exactly two components with $`i`$ and $`11-i`$ ordinary triples, giving at most $`9i(11-i)\le270`$ choices. Dividing by 270 proves the claim about starts.

## Starting layouts

A forbidden triple consists of a colour's root mate and the two ends of one of its ordinary matching edges. We count it once for each such label when counting labels, once in total when counting triples. There are 528 labels, 48 through each ordinary point and three through each ordinary pair. The number of distinct triples is $`m`$.

Use the [starting estimate with coarsenings](cost-one.md#coarsenings-of-the-components), writing $`E`$ for eligibility. With $`Z`$ the event of no forbidden block, $`Y`$ the number of colour-labelled closed cuts and $`N_j`$ the count of divisions into $`j`$ closed parts from that estimate, we have

```math
2\Pr(W)+\Pr(E)\ge
2\Pr(Z)-\mathbb E[Y1_Z]+\mathbb E[N_3 1_Z]-\mathbb E[N_4]-2\mathbb E[N_5].
```

Retain the previous bounds on the last three terms. For the first two terms we add the following restrictions to the [avoidance recurrence](avoidance.md#the-recurrence).

### Ordered disjoint pairs in a region

In a region of $`a`$ ordinary points let $`h`$ count the forbidden triples, $`A`$ and $`B`$ the sums of squares of their point and pair degrees respectively, and $`D=h(h-1)-A+B`$ the ordered disjoint count. For $`a\ge6`$ the [incidence Cauchy–Schwarz inequality](avoidance.md#disjoint-pairs-inside-a-region) gives

```math
A-B\le \frac{(a-6)(a-1)A+18h^2}{(a-2)(a-1)}.
```

Substitute either of the following upper bounds on $`A`$ to lower-bound $`D`$. First, for the interval $`[r,s]`$ on the point degrees in the recurrence, use $`A\le3h(r+s)-ars`$ by summing $`(d-r)(s-d)\ge0`$.

Second, write $`C=528-3a(33-a)/2`$ for the number of labels internal to one of the two regions and $`t=\min(528-m,C-h,2h)`$. At most $`t`$ excess labels lie inside this region. Each point has at least $`u=\max(0,3(a-17))`$ labels in the region, by excluding at most three per outside point. On $`j`$ points the total of the excess degrees is at most $`\min(3t,t+j(j-1),32j)`$. Indeed a triple meeting these points in $`i`$ places has $`i\le1+\binom i2`$, and each pair has at most two excess labels. Each point has at most 32 excess labels even in the full set.

Order the point degrees $`d_i`$ decreasingly. With $`j=a-i`$ a bound on their $`i`$th prefix sum is

```math
p_i=\min\{is,3h,3h-\max(rj,uj-\min(3t,t+j(j-1),32j))\}.
```

Use $`p_0=0`$. Summation by parts gives $`A\le\sum_i d_i(p_i-p_{i-1})`$, so Cauchy–Schwarz gives $`A\le\sum_i(p_i-p_{i-1})^2`$. This works even if the differences are not decreasing. We apply these bounds at every level in [path-bounds.h](path-bounds.h).

### Overlap on closed supports

For the top level in each side of a cut of size $`a\ge12`$ keep a further coordinate $`v=B-3h`$, counting ordered distinct forbidden triples meeting in two points. It is even and at most $`6h`$. For each such value bound $`D=h(h+2)+v-A`$ from above by taking the minimum square sum of $`a`$ nonnegative integers of sum $`3h`$. Balance the entries as evenly as possible. If $`a`$ is odd, the mandatory root mate has degree at least $`b=\lfloor a/2\rfloor`$. When this exceeds the average, give it degree $`b`$ and balance the others. Run the same final recurrence step with this extra upper bound on $`D`$.

Over all $`33\binom{16}b`$ colour-labelled supports of this size we can bound the sum of $`v`$. In the whole ordinary set $`v\le9m-1584`$ by the [pair-degree bound](avoidance.md#disjoint-pairs-inside-a-region). For any such ordered pair of triples let $`V`$ be their four-point union. Let $`r`$ count colours having both their root mate and a whole ordinary edge in $`V`$, and $`t`$ those having two ordinary edges in $`V`$. Then $`2\le r\le4`$ and $`r+2t\le6`$. The two triples require distinct labelling colours, since distinct triples of one colour share only its root mate. Among the four root-mate colours, $`r`$ have an edge in $`V`$. Among the remaining 29 colours, $`t`$ have two edges, $`6-r-2t`$ have one, and $`23+r+t`$ have none.

Count the ordinary matching edges that a support must select to contain $`V`$ in each case. This gives exactly

```math
(23+r+t)\binom{12}{b-4}+(6-r-2t)\binom{13}{b-3}+t\binom{14}{b-2}
+(a\bmod2)\left((4-r)\binom{13}{b-3}+r\binom{14}{b-2}\right).
```

Use the maximum over the indicated $`r,t`$, multiplied by $`9m-1584`$, as an upper bound on the sum of $`v`$.

For complementary sides of sizes $`3k`$ and $`33-3k`$ let $`x,y`$ be the triple counts. Use the [quadratic pricing inequality](cost-one.md#second-moments-on-closed-supports) on the product of the two avoidance bounds, with the two new overlap coordinates. Precisely, subtract a linear combination of $`x,y,x^2,y^2,v_y,v_x`$, take the maximum, then add the same combination of means or upper bounds. The last four coefficients are nonnegative and the coefficient for an overlap on fewer than twelve points is zero. Require $`C-(528-m)\le x+y\le C`$. For fixed triple count, keeping only the upper convex envelope of the pairs (overlap, avoidance bound) suffices, since the expression is affine in these coordinates with the other side fixed. Once the extra restriction on $`D`$ becomes redundant, later overlaps cannot help.

[path-counts.h](path-counts.h) checks the listed coefficients in units of $`10^{-10}`$. Products of bounds in $`10^{-8}`$ units are divided by $`10^6`$, rounding up. Use the better of these estimates and the previous cut upper bound at each size. Let $`B_m`$ denote the resulting lower bound on $`2\Pr(W)+\Pr(E)`$.

## Marked blocks across all colours

Fix $`k`$ from 2 to 5. Choose uniformly one of the $`33\binom{16}{\lfloor3k/2\rfloor}`$ pairs $`(c,S)`$ where $`S`$ is a closed support for $`c`$ of $`3k`$ ordinary points, including the root separately when $`k`$ is odd. Write $`P`$ for the other ordinary points, $`y=33-3k`$ for their number, and $`h,D,v`$ for their triple, disjoint and overlap counts. Define

```math
C=528-9ky/2,\qquad
h_-=\max\left(0,\left\lceil(C-\tbinom{3k}2)/3\right\rceil\right),
\qquad h_+=\min(C,\tbinom y2).
```

Then $`h_-\le h\le h_+`$ by the label and pair capacities. Write $`\mu=\mathbb E h`$ and $`\Delta=\mathbb E D`$. Use the [exact mean](avoidance.md#applying-the-tables) and

```math
\Delta\le(1-9/y)\mathbb E[h^2]+2\mu+\mathbb E v.
```

This follows from $`D=h(h+2)+v-A`$. Bound the last term as above and the second moment by the better of the previous second moment bound and $`(C+h_0)\mu-Ch_0`$ where $`h_0=\max(h_-,C-\binom{3k}2-(528-m))`$. Indeed $`h_0\le h\le C`$.

### Variables and identities

For each of the 33 colours $`d`$ use the [signature and types](cost-one.md#which-charges-can-be-discarded). A signature $`(z,g)`$ records the indicator that the root mate is in $`S`$ and the number of ordinary pairs of $`d`$ there. Treat $`d=c`$ as a separate index. In $`P`$ the matching gives $`n_r=1-z`$ root mates, $`n_b=3k-z-2g`$ cross endpoints, and $`n_i=(y-n_b-n_r)/2`$ internal pairs. A triple of type $`t=(r,b,\ell,f)`$ uses $`r`$ root mates, $`b`$ cross endpoints, $`\ell`$ whole internal pairs and $`f`$ single ends from other internal pairs. For a disjoint ordered pair of types $`t,u`$ let $`a`$ count links between the two triples in the matching.

For each index form the following nonnegative variables by **summing over colours of that index, then averaging over $`(c,S)`$**.

* $`w`$ counts colours, $`n_t`$ counts forbidden triples by type, and $`p_{tua}`$ counts ordered disjoint forbidden pairs by type and links. Retain all forbidden triples, including the $`n_r n_i`$ forced ones made of the root mate and a whole pair. In particular $`n_{12}=n_r n_i w`$ with the encoding $`8r+4\ell+b`$. Reversal gives $`p_{tua}=p_{uta}`$.
* The index for $`c`$ has $`w=1`$. For other colours the vector of $`w`$ is 32 times a convex combination of the [alternating cycle profiles](cost-one.md#combining-the-bounds), normalized by $`\binom{16}{\lfloor3k/2\rfloor}`$. Indeed for each fixed ordered pair of distinct colours its profile counts all choices of $`S`$ by signature. Include other colours closing $`S`$, even though they contribute zero charge.
* Write $`H=\sum n_t`$ and $`J=\sum p_{tua}`$ in each index. At $`c`$ they equal $`\mu,\Delta`$. Summing over all indices gives $`33\mu,33\Delta`$. With weights $`z`$ these last two sums have factor $`3k`$ in place of 33. With weights $`g`$ they have factor $`\binom{3k}2`$. These equalities hold before averaging, since $`h,D`$ are independent of the marking colour.

There are seven further identities. Sum over all indices and types, weighting each $`n_t`$ by $`r,\ell,b`$ in turn. The results are $`3\mu,3\mu,9k\mu`$. For ordered pairs, weighting by the first triple's $`r,\ell,b`$ and by $`a`$ gives $`3\Delta,3\Delta,9k\Delta,9\Delta`$. Each triple has three edges to the root, three internal edges and $`9k`$ edges to $`S`$. Two disjoint triples have nine edges between them. Each edge occurs in exactly one matching.

### Local inequalities

Apply the following constraints for each marking colour before summing and averaging. They are linear in the counts, so constants become multiples of $`w`$.

* Use $`h_-\le h\le h_+`$ and $`D\le8h+(1-9/y)((h_-+h_+)h-h_-h_+)`$. The latter uses $`v\le6h`$ and the secant bound on $`h^2`$.
* Each point has degree in $`[l,u]=[y-17,\lfloor3(y-1)/2\rfloor]`$. For the root mate, the cross endpoints and their union, bound each group's total incidence by its size times these bounds. Apply the same bounds to its complement using total incidence $`3h`$.
* The sum of $`\ell`$ is at most $`(2+n_r)n_i`$. Through a whole internal pair at most three labels are available. One requires the matching's root mate, so at most two are available when that mate is absent. Similarly $`\sum\binom b2\le3\binom{n_b}2`$ by pair capacity.
* Fix a forbidden triple $`T`$ of type $`t`$. Its disjoint partners number between $`h_- -3u+2`$ and $`h_+-\max(1,3l-8)`$. Indeed triples meeting $`T`$ number at most $`3u-2`$ since $`T`$ counts three times, and at least $`3l-8`$ by inclusion and exclusion on its points. Apply the preceding group and pair bounds on $`P\setminus T`$ using its own total degree and $`l'=\max(0,y-20),u'=\lfloor3(y-4)/2\rfloor`$. There remain $`n_r-r`$ root mates, $`n_b-b`$ original cross endpoints and $`n_i-\ell-f`$ full pairs. The sum of the partner products $`r'b'`$ is at most $`2(n_r-r)(n_b-b)`$. For a root mate and a cross endpoint together, the label using this mate in the marking colour requires the endpoint's partner outside $`P`$.
* Each of the $`f`$ available matching partners of single ends has degree between $`l'`$ and $`u'`$. Thus $`fl'\le\sum a\le fu'`$, $`\sum\binom a2\le3\binom f2`$ and $`\sum\binom a3\le1`$. The latter uses $`f\le3`$. Sum the partner limits over all $`T`$ of each type.
* Also use the population capacities for each type and each partner type with given link count. These are the [point-triple counts](cost-one.md#which-charges-can-be-discarded) before restricting to forbidden triples.

### Bounding the charge

Use the marked enumeration of test 1 unchanged. For a signature let $`M,M_t,M_{tua}`$ be the sums of $`72F_d`$ with no mark, with one block marked by type and with two ordered blocks marked by types and links. Let $`B`$ be the matching denominator from that calculation and $`N_t,N_{tua}`$ the point-triple and ordered disjoint point-pair populations of these types, independent of the forbidden family. Omit zero populations.

For any eligible centre the event $`Z`$ holds. Keep only the restriction that no forbidden triple of $`P`$ occurs as a block. By the [transitivity of the marked counts](cost-one.md#which-charges-can-be-discarded), the first two inclusion-exclusion terms bound the normalized conditional charge of each index from above by

```math
\frac{1}{72s_kB}
\left(Mw-\sum_t\frac{M_t}{N_t}n_t+
\frac12\sum_{t,u,a}\frac{M_{tua}}{N_{tua}}p_{tua}\right).
```

For this bound we use the full family with no random thinning. The index $`c`$ uses the failed-colour enumeration. For every other colour closing $`S`$ take zero, since eligibility requires that colour to succeed. Other indices use the successful-colour enumeration. Sum the displayed bounds over indices and multiply by

```math
33\binom{16}{\lfloor3k/2\rfloor}\binom{11}k\bigg/\binom{33}{3k}
```

to account for the number of supports and the probability of realizing each. This upper-bounds the expected contribution of $`F/s_k`$ at eligible centres of size $`k`$. Every eligible centre has a unique failed cut.

### Checking the linear inequalities

[path_count.py](path_count.py) builds the linear forms above. [path.prices](path.prices) records $`k`$, zero-based row number and an integer multiplier in units of $`10^{-19}`$. The inequalities come first in generation order, then the equalities. Subtract the multiplier times the left side minus the right side of each row from the charge objective. Inequalities use $`\le`$ and their multipliers must be nonnegative. Thus the result is still an upper bound.

For each group of remaining variables use its largest positive coefficient or zero, times a bound on their total mass. For the mixture, colour counts, triple counts and ordered pair counts use $`1,33,33C,33C^2`$ respectively. The pair variables identify reversal, so counting each variable only once is safe. Evaluate the coefficient of $`\mu`$ exactly, and use the upper bound on $`\Delta`$ if its coefficient is positive, zero otherwise. Write $`U_{mk}`$ for the resulting bound.

Each eligible centre outside $`E_q`$ contributes at least one unit to the normalized charge $`F/(s_k-q)`$. Consequently

```math
2\Pr(W)+\Pr(E_q)\ \ge\ B_m-\sum_{k=2}^5\frac{s_k}{s_k-q}U_{mk}.
```

## Verification

Use Bash, a C++17 compiler with 128-bit integer support and Python 3.8 or later. From this directory run

```sh
set -euo pipefail
work=$(mktemp -d)
g++ -std=c++17 -O3 -Wall -Wextra -Werror -DTWO_EXCHANGE=1 cost-one.cpp -o "$work/marks"
g++ -std=c++17 -O3 -Wall -Wextra -Werror -DPATH_COUNTS cost-one.cpp -o "$work/start"
"$work/marks" > "$work/marks.dat"
"$work/start" | python3 -I -B path_count.py "$work/marks.dat"
```

The first executable reproduces the original marks and coarsening bounds. The second computes the additional starting bounds and moments. The checker verifies both rows for all 353 integers $`m`$, with both minima at 467. Numerical optimization supplied the prices. The check uses integers and exact fractions and assumes no optimality.

The [Lean transfer](WildExchangeThree.lean) uses the same [factorization](WildFourDefs.lean), [layouts](WildTwoExchanges.lean) and [score](WildExchangeScore.lean) as before. In units of $`1/72`$ the raw thresholds are $`(6408,7752,8799,9036)`$. Use the local prices $`72Q\cdot Z_d`$ and zero for $`c`$. These are nonnegative, even with a negative coefficient in the last position, since there are at most seven ordinary matching edges on the smaller side. The price sum gives the correction in the charge of $`c`$.

The theorem `three_of_score` counts both orientations with distinct unordered block pairs. The theorems `three_of_mass` and `paths_of_mass` derive the two proportion bounds allowing wins and the total path count in the absence of a win, respectively, given the aggregate estimate. Every unlabelled layout has the same number of labellings, and each ordered path through a centre corresponds to one ordered pair of oriented crossing moves at each labelling of that centre. The crossing enumeration, avoidance recurrence and price calculations remain computer-assisted parts outside Lean. To replay the Lean checks from the repository's `lean/` directory run

```sh
lake env bash ../research/wild-number-complete-graphs/verify_three_colours.sh
```

The two counts of distinct partitions and ordered endpoint pairs are written deductions outside Lean. Clear1nsight used OpenAI Codex to develop the argument and checks. There has been no independent human review.
