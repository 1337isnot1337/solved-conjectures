# Three exceptional colours in three homes

**Result.** In a minimum proper colouring of $`K_{21}`$, suppose that for some partition into three teams of seven at least **18 colours are regular**. There are at least **1,008** winning partitions into triples. Consequently the wild number is 14. The same value holds at order 22 whenever some deletion has this property.

The [formal proof](WildProjection.lean) checks the finite witnesses in Lean. We use [the two-exception theorem](three-teams.md) for 19 or more regular colours, and [the two-home calculation](three-exceptions.md) when exactly three exceptions occupy at most two homes. Both give larger counts. Here we treat exactly one exceptional colour per home. We retain the transversal seed and cyclic row shapes from [Krystian Boruszewski's all-regular argument](https://github.com/NOELOO6/wild-number/tree/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/three-teams/). The extra step is to assign one team first. The regular colours of the two other homes have invariant expected costs under this conditioning.

## Three matching profiles

Name the teams $`A,B,C`$ and the three exceptional colours by their home teams. Each home has six regular colours. Between any two teams these leave one edge at each vertex for the exceptional colours, forming a perfect matching between the teams. Within each team they leave three disjoint edges covering every point except the **special point** missed by that home's exception. Indeed, every other point is missed by exactly one of the six regular colours of this home and has five internal partners among them. Call these six points **ordinary**. The teams of an ordinary point's partners in the three exceptional colours are a permutation of $`A,B,C`$, its **signature**.

The [verifier](check_projection.py) uses team indices $`0,1,2`$. A matching profile records the numbers of internal pairs, cross pairs and unmatched points of each type. The three initial profiles are easy to list.

1. For each exception specify the three numbers of internal pairs, each between zero and three. If these sum to $`a`$, there are $`10-a`$ cross pairs. The number of pairs between teams $`i,j`$ is $`10-a`$ minus the cross degree of the third team. The latter is seven minus its missing point count and twice its internal pair count. Discard negative entries.
2. Retain triples of such profiles having total internal counts $`3,3,3`$ and cross counts $`7,7,7`$.
3. Permute the teams and their home exceptions together, keeping only the lexicographically least ordering. There are 99 candidate profile triples up to these permutations. These include some with a regular colour. Retaining such cases strengthens the check.

## Choosing a seed by one incidence in each of two teams

Use one ordinary point from each team. The three seed edges must have regular colours and the seed must be clean, meaning it is not closed in any colour.

To choose a point in team $`i`$, we can prescribe that its partner in exceptional colour $`j`$ lies in team $`t`$. Read the number of incidences from the profile of $`j`$, counting both ends when $`i=t`$. Subtract one if $`i\ne j`$ and $`i\ne t`$, since only then can the special point of $`i`$ contribute. The result is a lower bound on the number of ordinary choices. The function `candidates` retains every permutation consistent with the prescription and with positive incidence counts in all three colours. If multiple prescriptions yield the same set of potential signatures, use the largest lower bound.

Make one prescription in each of two teams, both with positive bounds. If one bound is at least two, we can choose a regular edge between these two sets of points because exceptional edges between the teams form a matching. When both bounds equal one, we require that no pair of potential signatures has reciprocal entries in any one colour. The edge is then necessarily regular.

Among six ordinary points of the third team, exclude at most two with an exceptional edge to the chosen points. At most three more choices prevent cleanliness. The colour of the fixed edge determines the only possible third point at which it is missed. If a fixed point is unmatched in a closing colour then the third point is the partner of the other fixed point in that colour. At least one choice remains.

The function `attempts` tries these prescriptions. To accept one pair of prescriptions we must certify **every** potential signature triple, allowing all possible ordinary signatures in the third team. Each selected point removes one pair from each exceptional matching, and these three pairs in one matching are distinct since the seed edges are regular. A negative residual profile rules out that triple. The other residual profiles each have seven pairs and one unmatched point. Across all three exceptions the residual internal and cross counts are $`2,2,2`$ and $`5,5,5`$ respectively.

## Counting completions

Use two copies each of $`AAC,ABB,BCC`$, or interchange $`B,C`$ in the row pattern. In the notation of [the closed-side formula](three-teams.md), the regular cost of one colour is $`(1-u+v)w`$ with $`w=19/450`$. In each home one regular colour misses the selected point, and one contains the edge between the two opposite selected points. These colours are distinct by cleanliness. Hence the total regular cost is $`18w`$.

**Direct count.** The function `price` computes the three exception costs as counts out of 729,000 completions, checking divisibility of each term. Adding $`18\cdot30780`$ for the regular colours gives an upper bound on the number of bad completions.

**Conditional count.** Cycle the team names if necessary so that the team to be assigned first is $`A`$. The orientation of the row pattern is preserved by cycling. The $`A`$ points occupy two double rows and two single positions. There are 45 layouts of the six remaining $`A`$ points, choosing two singletons and partitioning the other four into two pairs. For one layout fix any order of these positions. The remaining $`B,C`$ slots are filled by independent random permutations. This leaves

```math
 (6!)^2/(2^4\cdot 2)=16200
```

distinct equiprobable partitions. The four pairs of like slots in the two remaining teams can each be interchanged, as can the two rows containing no $`A`$ point. The fixed $`A`$ points distinguish the four other rows.

The cost of a colour is still the expected number of nonempty closed sides avoiding the seed. For a fixed row selection we know its set of $`A`$ points. An exposed point paired to the seed is forbidden. A retained $`AA`$ pair must occur wholly or not at all. A selected singleton in $`A`$ needs no partner. The selected $`AB,AC`$ endpoints force the corresponding partners in $`B,C`$, and all other $`AB,AC`$ pairs must be omitted. For team sizes $`q,r`$ required in $`B,C`$, subtract the forced partner counts from $`q,r`$ before extracting the coefficient in the remaining $`BB,CC,BC,B,C`$ polynomial. Divide this coefficient by $`\binom6q\binom6r`$, as the two point sets are still independent and uniform.

The function `partial` sums over the choices of the rows containing no $`A`$ point. The function `value` sums over the choices of the other four rows. Each conditional cost is scaled by 3,600, since each denominator divides this integer. As a check, `vector` verifies that the mean across the 45 layouts gives the corresponding unconditional cost.

## The regular colours after conditioning

For a regular colour of home $`B`$ or $`C`$, the six $`A`$ points are all paired across except possibly one exposed point. In the notation of the two-exception proof, if $`v=1`$ there is no exposed point, otherwise there is one. Checking its six possible positions and both orientations in `nonhome_check` gives conditional cost $`(1-u+v)w`$ on every layout, for all three allowed $`(u,v)`$.

The two other homes therefore cost $`12\cdot152`$ in scaled units on every layout. In home $`A`$, the regular colour missing the selected point costs zero on every layout, since its average cost is zero. Call the other five colours active. One active colour is distinguished by having $`v=1`$.

### A graph of layouts

Write a layout as $`X,Y,Z`$ with $`X=\{r,t\}`$ the two single positions, and $`Y,Z`$ the pairs. View it as an edge joining two unordered splits of six points into triples,

```math
 (Y\cup\{r\}\mid Z\cup\{t\}),\qquad
 (Z\cup\{r\}\mid Y\cup\{t\}).
```

These are unchanged as a pair on swapping $`r,t`$ or $`Y,Z`$. For any two distinct splits the four intersections of their triples have sizes $`2,2,1,1`$, recovering the layout. Thus these are the 45 edges of $`K_{10}`$.

Each active colour has two residual $`AA`$ pairs $`P,Q`$, an unmatched point $`d`$ of $`A`$, and a point $`e`$ paired to the selected $`A`$ point. Its other residual pairs are $`5+v`$ pairs of type $`BC`$. Write $`J`$ for the layout edge with single positions $`\{d,e\}`$ and pairs $`P,Q`$. On a layout edge $`I`$ with single positions $`X`$, the scaled cost of this colour is

```math
 80(1+2v)[d\in X]+80(2+v)[e\in X]+180(1+v)|I\cap J| ,
```

where the intersection counts common split vertices. To see this, a closed side has equal $`B,C`$ counts. In row counts $`(x,y,z)`$ this gives $`x+z=2y`$. The empty and full choices are excluded, the latter by $`e`$, leaving $`y=1`$. If $`x=0`$ the side must contain $`d`$ as its only $`A`$ point, and if $`x=2`$ its five $`A`$ points must omit $`e`$. These give the first two terms using $`\binom{5+v}4/\binom64^2`$ and $`\binom{5+v}2/\binom62^2`$. When $`x=1`$ the three selected $`A`$ points must be $`d`$ with $`P`$ or $`Q`$, so each common split gives one possibility. There are two choices for the row containing no $`A`$ point, giving $`2\binom{5+v}3/\binom63^2`$ per possibility. The function `home_check` also checks this identity for every placement.

Label the six remaining $`A`$ points 0 through 5 so that 4 is the special point and 5 is the exceptional internal partner of the selected $`A`$ point. Across the five active colours the unmatched points exhaust the six labels except 4. The partners of the selected $`A`$ point exhaust the six labels except 5. Consequently the membership terms summed over the five colours are

```math
 80\big(6-[4\in X]-2[5\in X]+2[d\in X]+[e\in X]\big)
```

where $`d,e`$ now refer to the distinguished colour.

## Exceptional roles on the six points

It suffices to know the exceptional partners' teams, the internal pairs and which points are exposed to the seed. Each selected point has exactly one exceptional partner in the six remaining $`A`$ points. The seed signatures tell us the three corresponding colours, the `contacts` in the verifier.

The function `placements` labels the two retained exceptional $`AA`$ pairs as $`01,23`$, in order of their colours. These colours are known from the residual profiles. Position 4 is missed by the exception of home $`A`$, and position 5 faces the selected $`A`$ point in the prescribed colour. At each of the six positions the other two exceptional colours go to $`B,C`$ in some order. Try the $`2^6`$ orders, requiring the given residual cross counts plus the contacts with the selected $`B,C`$ points. For each such contact try every position with the required outgoing colour. The two contact positions may coincide. This determines the three roles of each point. We can freely sort within and between the two internal pairs by their role lists since this is a simultaneous relabelling of the four points. This procedure covers the roles in any actual colouring.

## A bound uniform over the regular matchings

For each layout edge $`I`$ choose the orientation of the rows with smaller **total** exceptional cost $`E_I`$, computed from these roles. Define

```math
 b_I=3600-12\cdot152-E_I-80\big(6-[4\in X]-2[5\in X]\big).
```

Consider a subgraph $`G`$ of the layout graph with maximum degree at most $`k`$. Suppose also that each point occurs among the two single positions of at most $`h`$ of its layouts. The two outstanding membership terms for the distinguished colour sum to at most $`240h`$. For each active colour, $`\sum_{I\in E(G)}|I\cap J|`$ is the sum of the degrees of the two endpoints of $`J`$, at most $`2k`$. Thus the uncharged split terms total at most $`180(5+1)\cdot2k=2160k`$. A sufficient certificate is therefore

```math
 \sum_{I\in E(G)} b_I \ge 224 +2160k+240h.
```

Different layouts have disjoint sets of completions. The two single positions and the two pairs can be read off from the partition, even when different layouts use different orientations. Summing the union bounds over $`G`$ yields at least $`16200\cdot224/3600=1008`$ winning completions.

The function `works` seeks these certificates by scanning positive edges in decreasing weight and keeping edges that respect both degree bounds. It also tries omitting up to two of the first ten edges before this scan. We need only a successful witness. The verifier can choose any team to assign first, and all possible exceptional roles on that team must pass. The bound then works regardless of how the regular matchings are chosen.

## Lean verification

The [proof](WildProjection.lean) checks that simultaneous permutations of the three teams and their exceptional colours take all 520 labelled profile matrices to the 99 representatives. For each representative, Lean computes the signature triples allowed by the two prescriptions and the residual counts. Of 333 triples, 160 use the direct bound. The other 173 require one team to be assigned first.

For this last step, move the assigned team to the first position. Sort its two internal pairs by colour. Within each pair, order the endpoints by $`4j+2u+v`$, where $`j`$ is the colour of the partner in the second team and $`u,v`$ are the two contact indicators for the second and third teams. The colour of the internal pair and this key determine the other roles. The [role argument](WildProjectionRoles.lean) transports the data under these swaps. It suffices to cover all sorted assignments, even when there is a tie.

The [certificate](WildProjectionCertificate.lean) supplies 4,013 oriented layouts over 780 sorted assignments. Lean checks distinctness of the underlying layouts in each graph, the two incidence bounds and the gain of at least 224. To count closed sides, the [evaluator](WildProjectionPrice.lean) encodes a subset of the first team by a six-bit mask $`m`$ and the counts in the other teams by $`x,y\le6`$. Thus $`m+64(x+7y)`$ distinguishes the possible triples. The polynomial coefficients fit in base 1,024 because a residual matching has at most nine atoms, giving at most $`2^9`$ subsets. Lean proves the count identities and checks the finite comparisons by kernel reduction. The Python search supplies witnesses and is unnecessary for the Lean replay.

[The verification script](verify_three.sh) includes these modules and the transfer to the original colourings at both orders. See [the instructions and full scope](three-teams.md#what-lean-verifies).

## Replay

Run `python3 -I -B check_projection.py` with Python 3.10 or later and its standard library, with assertions enabled. The successful prescriptions for the 99 candidate profile triples use 160 direct and 173 conditional signature triples. The latter cover 780 local assignments of exceptional roles. These are counts in the proof, with possible repetitions.

The optional [generator](write_projection_certificate.py) imports the verifier from this directory. Run `python3 -B write_projection_certificate.py` here to regenerate the four certificate files in memory and compare their text with the checked-in versions.
