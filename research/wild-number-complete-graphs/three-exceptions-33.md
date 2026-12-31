# Three exceptional colours on three teams of eleven

Use the [three-team setup at orders 33 and 34](three-teams-33.md). Fix the root $`x`$. The 33 other points are partitioned into teams $`A,B,C`$ of eleven. Every colour is a perfect matching. Its home is the team containing its root mate. A regular colour pairs the other ten points at home internally and matches the two remaining teams across.

**Theorem.** If at least **30** colours are regular, the wild number is **22** on both the full graph and the graph with the root deleted. There are at least **16,000,000,000,000** winning partitions into triples of the 33 ordinary points. Each such partition can be reached by two exchanges in either order from at least [100 different failing partitions](two-isolated-triples.md).

This is a restricted case of [Dawkins, Nappo, Tong and Zimbizi, Conjecture 6.1](https://arxiv.org/html/2610.22142v1#S6), listed under #155 in the [coordination note](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7655134056). We use [Krystian Boruszewski's three-team construction](https://github.com/NOELOO6/wild-number/tree/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/three-teams) and the [31-colour prices and cut count](three-teams-33.md). Compare also the [two-home case at order 21](three-exceptions.md). Here the three exceptional root mates may themselves be a forbidden triple. We give a separate placement for the case where all three exceptional colours close it.

[Four exceptions](four-exceptions-33.md) also suffice, with a smaller guarantee on the number of wins. The proof there uses exact counts of connected fillings for the individual colours.

## The common count

The earlier [31-colour theorem](three-teams-33.md) suffices unless exactly three colours are exceptional. They cannot have just one home. If they did, the other two groups of eleven regular colours would fill their internal edges and all their edges to that home. This forces regularity in the remaining group.

Mark two transversal triples $`ace`$ and $`bdf`$, with $`a,b`$ in $`A`$, $`c,d`$ in $`B`$ and $`e,f`$ in $`C`$. We fix three marks, one per team. There are 1,000 ways to place the other three. An assignment is good if neither triple together with the root, nor the six points without the root, are closed in any colour.

Use three more rows of each type $`AAB,BBC,CCA`$, or use the reverse cycle. Independently permute the nine unmarked vertices of each team into its nine slots. As in the [cut count](three-teams-33.md#counting-closed-sides), charge a colour the expected number of closed sides with at most five triples, multiplied by one million. A side is nonempty and the root is included just for an odd number of triples. On a good assignment this counts only sides using at least one of the nine new rows. The sum of the costs bounds the failure probability in parts per million.

Include the [regular prices](three-teams-33.md#the-regular-colours) on **all** marked edges, including the six to the root. They are independent of the colour. For each exceptional colour use its actual cost less the prices on its marked edges. This gives a common base of

```math
30\cdot23408+6(21252-4117-12132)-3\cdot4951=717405.
```

We must add the three adjusted exceptional costs and the regular surcharges. We will also subtract a correction for overcounted components. For reference, in a colour at home in $`A`$ the surcharges are as follows.

* Charge 19,976 for a perfect matching between $`c,d`$ and $`e,f`$.
* Charge 20,810 for $`ab`$ together with $`cf`$ or $`de`$.
* Charge 6,100 for each pair consisting of $`ax`$ or $`bx`$ and one cross edge among $`c,d,e,f`$. This excludes $`ax,ce`$ and $`bx,df`$ since a seed would close.

Rotate for the other homes. A specified pair of edges can contribute to a regular colour on at most **100** assignments provided that at least one endpoint is variable. Fix the other two variables. Since the edges are disjoint, the fully determined edge fixes the colour and hence the last variable.

## A correction when a regular colour has three components

The closed-side count charges one failure three times if a regular colour has three components. We can count this excess exactly.

Again let $`A`$ be home. In a component let $`i,j,k`$ be the numbers of ordinary rows of types $`AAB,BBC,CCA`$. A seed contains one point of each non-home team. Since the matching pairs the two non-home teams across, $`2j+i=2k+j`$. Hence $`i+j=2k`$ and the component contains $`3k`$ ordinary rows. There must be at least one ordinary row by goodness. Thus there can be at most three components. With two components exactly one side was counted. With three, each has three ordinary rows.

In the latter case $`k=1`$. The component then has $`2i+1`$ ordinary slots on the home team and $`4-i`$ on each other team. The three markers are the two seeds and the root. Each adds one to the count that must be paired at home, so each component has an odd number of markers and hence exactly one. All three components were counted, each with at most four triples.

A marked edge joining different markers precludes this case. Otherwise only $`ce,df`$ are possible marked edges. Let $`u,v`$ be their indicators. Name the components by the root, first seed and second seed in that order. Now use $`i,j,k`$ for the respective counts of $`AAB`$ in those components. They sum to three and each is at most two. Write

```math
D(i,j,k)=\frac{(i+j+k)!}{i!j!k!},\qquad R(i)=(2i+1)!((4-i)!)^2.
```

The number of fillings with these components is

```math
6D(i,j,k)D(2-i,2-j,2-k)
 D(i,j,k)D(4-i,3+u-j,3+v-k) R(i)R(j)R(k).
```

The first two multinomials assign the rows of the first two types, and the six assigns the three remaining rows. Each marker forces one home partner. Distribute the three unmarked home edges in counts $`i,j,k`$. On the other teams a seed lacking its internal cross edge forces one partner on each team. Thus the last multinomial distributes the $`7+u+v`$ unmarked cross edges. The factors $`R`$ fill the slots. Each group is connected because it cannot split into two components each using at least three ordinary rows.

Sum over the seven triples $`(i,j,k)`$. If $`u+v=0,1,2`$, respectively, the totals are 11,546,620,968,960, 31,693,950,812,160 and 95,081,852,436,480. Subtract **twice** the relevant total from the original closed-side numerator to get the number of failed fillings.

For a regular colour let $`r,b,d,s`$ count marked root edges, ordinary within-team edges, different-seed cross edges and same-seed cross edges. With this correction the [22 profile checks](WildThirdRegular.lean) let us subtract

```math
483(1-r-b-d)+844s
```

from the old upper cost including the surcharges. This quantity can be negative for a particular profile. We will use its sum over the regular colours.

The [Python check](team30.py) also computes the exact loss directly on the slots. For a given subset of rows and markers, reject any crossing marked edge. Match the remaining marks injectively to available unmarked partners on the appropriate teams. Pair the remaining home slots internally and match the two remaining non-home sets by a bijection. This counts all matchings compatible with that profile. To count connected matchings, subtract each possible proper component containing the root, multiplying its connected count by the number of all matchings on the complement. This recursion terminates because the component is smaller. Each slot matching has the same multiplicity among fillings, by permuting the unmarked edges within their types and reversing unmarked home edges. The two counts agree for all 22 profiles.

## Exceptional costs

For one exceptional colour, name its home first in the cyclic order of teams. Write $`(r,s,t)`$ for its three internal edge counts in that order. Counting the vertices of each team gives the six numbers

```math
(AA,AB,AC,BB,BC,CC)=(r,5-r-s+t,5-r-t+s,s,6+r-s-t,t).
```

Each diagonal entry is between zero and five. There are 126 triples with all six counts nonnegative. The root is paired separately to a point in the first team.

For each prescribed set of marks in the cases below we compute the following number. Vary the three free marks over the 1,000 assignments. Discard any assignment for which this colour closes a side consisting solely of seeds and the corresponding root choice. Take the mean of the largest $`g_0`$ remaining adjusted costs and round **up**. Here $`g_0`$ is a lower bound for the number of good assignments. The resulting number bounds the average for this colour over any set of at least $`g_0`$ good assignments. The worst sets for different colours may differ.

The [checker](team30.py) starts with the six counts, the fixed edges between marks, and, at every marked point paired outwards, the team of its partner. These data determine the matching up to permutations of the remaining vertices within their teams. Place the next mark in every possible way.

* Each outstanding partner on the correct team gives one choice.
* Each unmarked edge incident to that team gives one choice for each endpoint on the team. Remove that edge and record the other endpoint as an outstanding partner.

Multiply these counts along a path. At the leaves compute the [closed-side cost](three-teams-33.md#counting-closed-sides) by coefficient extraction. The integer comparisons use the common denominator $`(9!)^3`$. Reversing the cycle exchanges the last two team names, including all their marks and recorded partner names.

## Two root mates in the first seed

Suppose two exceptional root mates in different teams are joined by a regular colour. Name them $`a,c`$ in $`A,B`$ respectively. When there are just two homes, take $`A`$ to be the repeated one. This case always applies then, since the eleven regular colours at home in $`C`$ fill every $`AB`$ edge.

Choose $`e`$ avoiding the third exceptional root mate and all exceptional partners of $`a,c`$. Each of $`a,c`$ has at most two such ordinary partners. Also exclude the mate of the root in the colour of $`ac`$. This leaves **at least five** choices for $`e`$. All three edges of $`ace`$ are regular and the seed is clean. Fix any one choice.

Of the 30 possible root mates in the second seed, 29 belong to regular colours. In each of those colours the other two points must be a cross pair to close that seed. Excluding the two first-seed points from a bijection leaves nine pairs, or ten if the excluded points are paired to each other. At most three colours gain that extra pair. The last exceptional colour allows at most ten pairs. Thus at most $`29\cdot9+3+10=274`$ second seeds close.

For a closed union of the seeds the root mate must be outside, leaving at most 30 colours. In each colour, unless two points of $`ace`$ are paired, all of $`bdf`$ are forced. Otherwise the remaining two points of the second seed have to pair, giving at most ten choices. There are at most three colours of this latter kind. This excludes at most $`30+3\cdot9=57`$ assignments. We may use

```math
g_0=1000-274-57=669.
```

Every regular surcharge is on two edges with at least one variable endpoint. A regular root edge can occur at just four of the six marks and each has three possible accompanying cross edges. The total surcharge over all good assignments is at most

```math
100\bigl(3(2\cdot19976+2\cdot20810)+4\cdot3\cdot6100\bigr)=31791600.
```

For the two exceptional colours anchored at $`a,c`$, record the partner teams of the two other first-seed vertices. For the third colour, record those of all three first-seed vertices. No two of these vertices are paired to each other in an exceptional colour. Together with the diagonals this specifies the three separate cost computations.

**Two homes.** The only ordinary edge types available to the exceptional colours are $`AA,BB,AC,BC`$. For each colour at home in $`A`$ the local diagonal is $`(5-j,j,0)`$, and for the colour at home in $`B`$ it is $`(5-j,0,j)`$, in local order $`B,C,A`$. Indeed the formula for the edge counts has no $`AB`$ edges. Take $`AAB,BBC,CCA`$. Over the six values of $`j`$ and all possible partner markings, the two anchored means are at most 76,776 each and the third at most 59,213.

**Three homes.** The ten regular colours in each home use 50 of the 55 internal edges. Thus the diagonal counts sum to five in each **absolute** team. There are 4,827 possibilities for the three local diagonals with these sums. For the fixed ordinary points, the partner teams across the three exceptional colours must satisfy the following further constraints.

* At $`a`$ one exceptional colour uses the root. The other two use one partner in each of $`B,C`$. Indeed the regular colours use ten internal edges at $`a`$ and ten to each of the other teams. Similarly $`c`$ has one partner in each of $`C,A`$.
* At $`e`$, a regular root mate, only nine internal edges are used by regular colours, as well as ten to each of the other teams. Thus its partners in the three exceptional colours are on distinct teams.

This gives $`2\cdot2\cdot6=24`$ possible assignments of partner teams. The checker keeps a choice if its markings are possible in each individual matching. For each retained choice sum the three upper means in each cyclic orientation and keep the smaller sum. The maximum over **56,827** retained choices is **233,482**. This also bounds the two-home case.

Choose that orientation for the fixed first seed. The three first-seed edges are regular and the two fixed exceptional root edges are unavailable. Thus the regular credit sums to at least $`483(30-4-3-6)+844\cdot3=10743`$. Select any 669 good assignments of the second seed. The sum of their winning fractions in parts per million is at least

```math
(10^6-717405+10743-233482)\cdot669-31791600=8252064.
```

## When all three pairs are blocked

The remaining case has three homes. Each edge between exceptional root mates belongs to the exceptional colour at home in the third team. Indeed, neither colour using an endpoint at the root can take that edge. The three mates together with the root are closed in **all three** exceptional colours.

Choose one team to supply a single fixed point for the second seed. Call it $`C`$, rotating the names. Fix $`a,c`$ in the first seed and $`f`$ in the second, all exceptional root mates. Vary $`b,d,e`$. The first seed is always clean. The three ways to close it would require $`e=f`$. The second closes in at most $`3\cdot100`$ assignments. For the colour at the root edge of $`b`$ or $`d`$ the other variable in that seed is forced, and for the colour of $`xf`$ at most ten pairs $`bd`$ work. The union cannot close for any exceptional colour. For a regular colour the three fixed marks have no internal edge of that colour, so the other three marks are all forced. Thus we may use $`g_0=1000-300-30=670`$.

The three fixed pairs $`ac,af,cf`$ are exceptional. For each regular home this removes one of the two perfect cross pairings. The two mixed pairs $`af,cf`$ also remove one surcharge involving an internal edge in each of homes $`B,A`$. Only $`xb,xd,xe`$ can contribute regular root surcharges. For $`xb`$ exclude the cross edge $`df`$ by cleanliness and $`cf`$ since it is exceptional. For $`xd`$ exclude $`bf`$ and $`af`$ respectively. For $`xe`$ the excluded edge $`ac`$ is already exceptional. The counts of remaining root surcharges are therefore 2, 2, 3. As a result we may replace the total surcharge bound by

```math
100\bigl(3\cdot19976+4\cdot20810+7\cdot6100\bigr)=18586800.
```

For each exception use local names with its own root mate called $`a`$, interchanging the two entire seeds if necessary. Its second fixed edge, joining the other exceptional root mates, is given here.

| Local home in global names | Order of teams in local names | Second fixed edge in local names | Remaining marks |
| --- | --- | --- | --- |
| $`C`$ | $`C,A,B`$ | $`df`$ | $`b,c,e`$ |
| $`A`$ | $`A,B,C`$ | $`cf`$ | $`b,d,e`$ |
| $`B`$ | $`B,C,A`$ | $`de`$ | $`b,c,f`$ |

There are 4,023 diagonal triples in which each exceptional colour has at least one edge between its two non-home teams. For each choice of the singleton team, take the smaller sum of upper means over the two orientations. **Add** these three minima. The largest sum over all 4,023 triples is **747,906**. Thus their average is at most 249,302. Choose the orientation separately for each singleton team, before placing the three free marks.

In each choice only three marked root edges can be regular. Since $`af,cf`$ are exceptional, there are at most four regular different-seed cross edges. Each of $`ae,ce,bf,df`$ is regular since the exceptional colours pair the three exceptional root mates and the root among themselves. Thus the credit is at least $`483(30-3-3-4)+844\cdot4=13036`$. Select 670 good assignments for each singleton team. Summing the winning fractions in parts per million gives at least

```math
\bigl(3(10^6-717405+13036)-747906\bigr)670-3\cdot18586800=37360890.
```

## Distinct partitions

The only transversal triples are the seeds. In the common placement the seed containing the fixed vertex $`a`$ identifies the first choice and hence the orientation. In the split placement the seed containing **just one** exceptional root mate identifies both the singleton team and the second seed. Thus the different choices we sum over cannot give the same partition. Reading both seeds recovers the remaining marks.

For fixed marks and orientation the order of the rows and the two repeated positions in each ordinary row give exactly $`2^9(3!)^3`$ fillings per resulting partition. One full unit of winning fraction gives $`H=(9!)^3/(2^9(3!)^3)=432081216000`$ partitions. Take five first seeds in the common placement, or all three singleton teams in the split placement. The number of wins in either case is at least

```math
\min(5\cdot8252064,37360890)H/10^6>16000000000000.
```

The [transfer](WildExchangeSharp.lean) now gives both sharp values. Apply the [two-isolated-triple argument](two-isolated-triples.md) separately to any one of these wins. The sets of failing starts for different wins may overlap.

## An example outside the 31-colour theorem

Take the [five-prism construction](prisms.md). The three distinguished colours are precisely those pairing the root with the zeros in the three teams. On the first prism use the original directions. On the next two advance the direction of each colour by one team. On the last two advance it by two. Each of the three colours uses edges across more than one pair of teams and is exceptional. The three zero coordinates together with the root are closed in all three, so this is the blocked case. The [closed-set argument](prisms.md#beyond-thirty-one-regular-colours) shows that even changing the root does not give 31 regular colours. Here there is also a simultaneous two-exchange repair, verified in [Lean](WildPrismRepairs.lean).

## Computing the upper means a second way

For an independent computation, [label the vertices](labelled30.py) in a single matching with consecutive pairs as edges. The root is point zero. Place the three fixed marks in every feasible type, then place the three other marks at **all 1,000** labelled choices. Compute the marked-edge prices directly. For the cost, count the unique side missing the root from each complementary pair of nontrivial closed sides. This gives the same count as choosing at most five triples, since the two sides together have eleven triples.

In a given choice of seeds on that side, a marked edge with endpoints on opposite sides rules out the choice. Edges leading out of the chosen marks force some unmarked points to be included. All other points paired to a mark must be excluded. Write $`d=u+10v+100w`$ for counts of unmarked points on the three teams. Each count is at most nine. The following product computes the cost in a single integer. Put $`B=2^{80}`$. For $`0\le i,j,k\le3`$ ordinary rows of each type included, write $`(u,v,w)=(2i+k,2j+i,2k+j)`$. Form

```math
W=\sum_{i,j,k}\binom3i\binom3j\binom3k
  u!(9-u)!\,v!(9-v)!\,w!(9-w)!\,B^{999-d}.
```

For each edge with two unmarked ends, multiply by $`1+B^e`$, where $`e`$ records its two endpoints in the same decimal encoding. Choosing the second term puts the edge in the side. If $`b`$ records the already forced points, take digit $`999-b`$ in base $`B`$. This requires exactly the row counts above. The decimal counts add without carries because the forced points and edge endpoints are disjoint. Each base-$`B`$ coefficient is bounded by $`2^{13}2^9(9!)^3<2^{80}`$, since there are at most thirteen unmarked edges. Thus there are no carries here either. Sum over the four choices of seeds and subtract $`(9!)^3`$ once for the empty side. This gives the exact cost numerator.

Both calculations agree on all **3,119** individual means. Of these, 810 use an anchor in the common seed, 1,976 use three ordinary marks there, and 333 use the split placement.

## Verification

From [lean/](../../lean/) run

```sh
lake env bash ../research/wild-number-complete-graphs/verify_three_exceptions.sh
python3 -IB ../research/wild-number-complete-graphs/team30.py
python3 -IB ../research/wild-number-complete-graphs/labelled30.py
```

The [script](verify_three_exceptions.sh) restates the conclusions, audits the public theorems and replays the modules with `leanchecker`. The two larger [individual](WildThirdEntries.lean) and [joint](WildThirdJoint.lean) computations use kernel reduction. The individual computation recovers all entries of the [packed table](WildThirdData.lean) from the [cost](WildThirdCost.lean), [placement](WildThirdPlacement.lean) and [upper-mean](WildThirdExcess.lean) calculations. Each row has 39 fields of 18 bits, low field first. The first nine use two fixed ordinary partners, the next 27 use three and the final three are the split placements. The checker also covers a [second theorem with six marked colours](two-homes-33.md).

The [Lean conclusion](WildThirdThirty.lean) takes a factorization on the root and the 33 ordinary positions, a [schedule](WildThirdChoice.lean) of compatible dimensions and marks, and [filling data](WildThirdTotal.lean). In particular the [allocation](WildThirdAverage.lean) records the cardinalities, the upper bounds on each colour's losses, the marked-edge totals, the surcharge bounds and an assignment into the list of placements respecting multiplicities. The filling data also specify how the seeds are read from a partition. The construction of these inputs from the team hypothesis, including the component enumeration and the choice of good seeds, is the written argument above.

From those inputs Lean proves the lower bound on distinct winning partitions, both sharp values, 100 starts returning to each win and, separately, 100 starts that need two exchanges. The last two assertions use the [distance theorem](two-isolated-triples.md). There is no assumption in this theorem about running either Python program or about the values in the numerical table.

Clear1nsight used OpenAI Codex for the extension and verification.
