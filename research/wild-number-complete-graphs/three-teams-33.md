# Three teams with two exceptional colours at orders 33 and 34

Partition the 33 ordinary vertices into three teams of eleven. Complete the colouring at the root $`x`$ so that every colour is a perfect matching. In a colour with root mate on team $`A`$, say the colour is **regular** if the other ten points of $`A`$ pair internally and all eleven points of $`B`$ pair to $`C`$. Use the corresponding condition for the other homes.

**Theorem.** If at least 31 of the 33 colours are regular, the wild number is 22 at both orders. There are at least **120,982,740,480,000** winning partitions of the ordinary points into eleven triples. Also, there is a **failing** partition and one exchange from it admitting at least **three** different winning second exchanges. Each two-exchange path uses four distinct points and two distinct unordered pairs of triples. The three final partitions are different.

This extends [Krystian Boruszewski's three-team proof](https://github.com/NOELOO6/wild-number/tree/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/three-teams) at these two orders. His argument uses two transversal seeds, nine further rows, cut counts and prices on the edges of the marked vertices. We put both exceptional root mates in the **same** first seed and charge only the excess cost of the exceptions over a fixed allowance as the second seed varies. See also [the 19-regular-colour case at order 21](three-teams.md), its [extension to 18 colours](three-exceptions.md), and the [earlier two-exchange bounds](two-exchange.md).

The [reduction to triples](order-39/README.md#reduction-to-triples) and [Lean transfer](WildExchangeLift.lean) apply to minimum proper colourings. The prescribed singleton at order 34 is $`x`$. At order 33 add it in the colours missing at the vertices, then delete it at the end. This is a restricted case of [Dawkins, Nappo, Tong and Zimbizi, Conjecture 6.1](https://arxiv.org/html/2610.22142v1#S6), listed as #155 in the [coordination note](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7655134056).

Two extensions give the sharp value with [30 regular colours](three-exceptions-33.md) or [21 regular colours at two homes](two-homes-33.md). The latter includes examples with only [27 regular colours at any root](six-cycles.md).

## Choosing the seeds

Each team has eleven home colours. If the only exceptions have the same home, the other two groups fill their respective internal edges and all their cross edges. This forces every remaining colour to be regular. Thus we may single out two colours of different homes $`A,B`$, with root mates $`a,c`$, leaving 31 regular colours. If all colours are regular, choose such a pair arbitrarily.

The ordinary edges left to these two colours have types $`AA,BB,AC,BC`$. In the colour missing $`a`$, their numbers in this order are

```math
5-r,\quad r,\quad 2r,\quad 11-2r \qquad (0\le r\le5).
```

Indeed let $`r`$ count the $`BB`$ edges and count the remaining vertices in $`B,C,A`$ in turn. Interchange $`A,B`$ for the other exception.

Choose a first triple $`ace`$ with $`e\in C`$. A seed is closed if some colour pairs it internally after adding the root. At most three choices fail. The colour of $`ac`$ can force one value of $`e`$, and each of the two special colours can force one more. Fix any of the **at least eight** remaining choices.

Let the second seed be $`bdf`$, again taking one point of each team, disjoint from the first. Of the 1,000 possibilities at most 300 are closed. For each of three homes there are ten possible missing points and at most ten remaining pairs on the other two teams. The exceptional root mates have already been used.

The union of the two seeds cannot be closed for either special colour since it omits the root. For a regular colour of home $`A`$, $`b`$ must be the mate of $`a`$. At most ten colours have that mate available. At most one contains $`ce`$, allowing ten choices for $`df`$. In each other colour both $`d,f`$ are forced. This excludes at most 19 per home, leaving

```math
g\ge 1000-300-3\cdot19 =643
```

**good** second seeds. These are the choices where no nonempty union of seeds is closed, adding the root for an odd number of rows.

## Counting closed sides

Use three rows of each of the types $`AAB,BBC,CCA`$. Fill the nine remaining slots of each team by a uniform permutation, independently. Failure of a colour means a nontrivial closed union of blocks. Choose a side with at most five triples. Its parity determines whether to include the root, as a union of matching edges has even size. For a good seed choice, the side must use at least one of the nine new rows.

All costs below are **parts per million** of these $`(9!)^3`$ fillings. For a single colour we charge the expected number of closed sides just described, times one million. The probability of at least one failure is bounded by the sum of these costs divided by one million.

Here is the calculation for a given matching. Mark the root and both seeds. Record the edges between marked points, the team of the unmarked partner of each remaining marked point, and the numbers of unmarked edges of each team type.

* Choose which seeds to include, and the counts $`i,j,k`$ of the three new row types, each between 0 and 3. Enforce the size and parity rules above. A recorded marked edge across the side makes it impossible.
* The required counts from the new rows are $`s=(2i+k,2j+i,2k+j)`$. Each included marked point paired outwards forces one unmarked point of its partner's team. Let $`d`$ be this vector of forced counts.
* Let $`N`$ be the number of subsets of the unmarked edges with total team counts $`s-d`$. The [checker](team31.py) computes it by starting with the monomial 1 and multiplying by $`1+X_pX_q`$ for each edge of team types $`p,q`$, including $`p=q`$. There are no further choices for the membership of an unmarked partner of a marked point.

The number of pairs of a filling and a closed side for these choices is

```math
\binom3i\binom3j\binom3k\,N\prod_{t=1}^3 s_t!\,(9-s_t)!.
```

The binomials choose the rows. Each admissible subset fills their slots and the remaining slots in the indicated factorial numbers of ways. Add over all choices. For the second exceptional colour, exchange the first two teams, reversing the cyclic order of the row types.

## The regular colours

For a regular colour rotate the names so that $`a,b`$ are the marks on its home team, in seed order. Its marked edges form a partial matching on seven possible edges. Charge **23,408** plus the following prices for the edges present.

| Edge | Price |
| --- | ---: |
| $`ax,bx`$ | −12,132 |
| $`ab`$ | −4,951 |
| $`ce,df`$ | 21,252 |
| $`cf,de`$ | −4,117 |

Add **6,100** for each pair consisting of a root edge and a cross edge in this list, **19,976** if both cross edges of a perfect matching occur, and **20,810** for $`ab`$ together with $`cf`$ or $`de`$.

These prices bound the cost on all **22** possible profiles. To reproduce the check, take all disjoint sublists, excluding $`ax,ce`$ together, $`bx,df`$ together and perfect matchings on the six seed points. These exclusions are exactly the closures of one or both seeds. If there are $`u`$ marked home edges including root edges, and $`v`$ marked cross edges, there are $`3+u`$ unmarked home pairs and $`7+v`$ unmarked cross pairs. A remaining home mark or root forces a home partner. A remaining cross mark forces a partner on the opposite team. This determines all data for the count above.

For every second seed, four root edges between marked points belong to the 31 regular colours. For the other marked edges first include the prices of **all** three within-team pairs, six same-seed cross pairs and six different-seed cross pairs. This gives a base charge

```math
31\cdot23408-4\cdot12132-3\cdot4951+6(21252-4117)=765077.
```

We will subtract the prices of the ordinary marked edges used by the two exceptional colours when charging those colours. This works because the price of an ordinary edge depends only on its two teams and whether its points are in the same seed.

For the additional charges, sum over good second seeds. Each specified pair of edges required in the same colour occurs at most **100** times, even over all 1,000 second seeds. Indeed the edges are disjoint and at least one endpoint is from the second seed. Fix the other two choices for that seed. The fully determined edge fixes the colour, forcing the remaining endpoint. In each home there are two pairs of disjoint cross edges, and two ways to combine $`ab`$ with $`cf`$ or $`de`$. For each of the four regular root edges only three cross edges can occur with it, since closure of a seed is forbidden. Thus the additional charges total at most

```math
100\bigl(3(2\cdot19976+2\cdot20810)+4\cdot3\cdot6100\bigr)=31791600.
```

## The two exceptional colours

In a special colour with first mark $`a`$ at home, the points $`c,e`$ are not paired to one another, since the first seed is clean. The partner of $`c`$ is in $`B`$ or $`C`$ and the partner of $`e`$ is in $`A`$ or $`B`$. The values of $`r`$ and these two partner teams determine the matching up to permutations of the remaining points of each team. Indeed the numbers of edges of each type are known and we have fixed the three edges incident with the first seed. Pairing the remaining edges by type gives the relabelling. The checker constructs one model for every possible choice, for both cyclic orders, giving **40** cases altogether.

For each model enumerate all $`10^3`$ choices of second seed. Each colour is checked separately, so the relabellings for the two colours need not agree. No union consisting only of seeds can be closed for this colour. The second does not contain its missing point, the first is clean, and the union contains the missing point but omits the root.

Let $`v`$ be this colour's cost less the listed prices of its **ordinary** marked edges. In the rotated names these can only be $`cd,bf,df,be,de,cf`$. For each model the integer check gives

```math
\sum_{\text{all second seeds}}\max(0,v-50000)\le 1000\cdot9900.
```

All comparisons are made after multiplication by $`(9!)^3`$. Rounding the largest average excess up gives 9,880. On any set of $`g`$ good seeds this bounds the total adjusted cost by $`50000g+9900000`$.

## How many wins?

For each fixed clean first seed, sum the winning fractions in parts per million over the good second seeds. The sum is at least

```math
(10^6-765077-2\cdot50000)g-31791600-2\cdot9900000
=134923g-51591600.
```

For $`g\ge643`$ this is at least 35,000,000 and also at least $`54000g`$. In particular some good seed pair wins on at least **5.4%** of its fillings.

Each fixed seed pair gives $`(9!)^3/(2^9(3!)^3)=432081216000`$ distinct partitions, all equally frequent. Each repeated team in a row accounts for a factor two, and each type of row can be permuted in six ways. The seeds can be recovered as the only transversal triples, with the first identified by $`a`$. The sum of the winning fractions for each first seed is at least $`35000000/10^6=35`$. This sum already runs over the good second seeds. Thus at least

```math
8\cdot35\cdot432081216000=120982740480000
```

distinct partitions win.

## Starting from a failure

Keep a good seed pair with the 5.4% guarantee. Each team admits $`\binom92-3=33`$ swaps of two of its unmarked slots across different rows. Each swap permutes all the fillings bijectively. Averaging over the 99 swaps, some filling $`P`$ therefore has at least **six** winning neighbours, since $`99\cdot0.054>5`$. They are different partitions. In each changed triple the two retained vertices identify its original triple, so a neighbouring partition determines the swap.

Consider a row $`AAB`$ of $`P`$. Take the colour on its $`AA`$ edge and the vertex paired to the root in that colour. This vertex is either in $`A`$ or one of the two exceptional root mates in the first seed. It lies outside the row, since the colour already pairs its two $`A`$ points to one another and the $`B`$ point is unmarked. Exchange it with that $`B`$ point. This makes a forbidden triple, closed together with the root. There are nine such ways to force failure, one for each ordinary row, using the other row types in cyclic order.

Each of the six winning swaps is compatible with at least **four** of these nine choices. For instance, a swap of two unmarked $`A`$ points avoids all three $`BBC`$ rows and their indicated root mates. It also avoids at least one $`CCA`$ row, since it uses at most two of their three $`A`$ points. The root mate there belongs to $`C`$ or the first seed. Thus both points of the forcing exchange are avoided. Its block pair differs from the winning one because the forcing row is untouched.

Since $`6\cdot4>9\cdot2`$, some forcing choice is compatible with at least three winning swaps. Start at the resulting failing partition. Undo the forcing exchange to reach $`P`$, then perform any of these three. This is the claimed [pair of exchanges](two-exchange.md#the-question-about-two-moves). We do not bound the number of failures at the start or at $`P`$.

## An example outside the earlier hypotheses

Number the points of team $`j=0,1,2`$ by $`11j+t`$, $`0\le t\le10`$, and let 33 be the root. All operations on team subscripts are modulo three and on coordinates modulo eleven. Start with the regular colour $`11j+i`$ defined as follows.

* Pair the root with $`11j+i`$. Reflect the remaining home coordinates about $`i`$.
* Match point $`t`$ of team $`j+1`$ to point $`(t+i+d_j)^{p_j}`$ of team $`j+2`$, with $`d=(0,1,0)`$ and $`p=(3,7,9)`$.

These powers permute the residues modulo eleven. Each edge occurs once. Exchange colours 0 and 12 on the following alternating cycle.

```text
32 1 10 30 13 11 22 7 4 29 17 18 24 5 6 27 14 21
```

Now exactly 31 colours are regular. Here is a failing partition written as block letters in order of the points.

```text
adidkccbeedcajgbfgefhhhijkbifagkjl
```

Only colour 1 fails. Exchange 13 and 1. Now only colour 20 fails. A second exchange of 16 and 17, 14 and 21, or 23 and 28 wins.

The [example check](team31.py) uses the same [closure and fixed-point tests](circle-switches.md#a-mixture-outside-the-earlier-team-criteria) as for the mixed circle example. The only closure of a triple of size at most twelve is the third team with the root. Hence no deletion admits the all-regular three-team condition. At most 22 colours can respect any division into eleven teams of three. The partner tests also exclude the projective hypothesis at every deletion.

The check gives an additional separation from the [row or split hypothesis](circle-switches.md#two-kinds-of-matching), even with different coordinates. In that construction two row matchings with the same home form alternating cycles of lengths $`4,6,6,6,6,6`$. Indeed they give disjoint matchings on the home row with the root and disjoint bijections on each reflected pair of rows. No pair in the example has this cycle type.

Thus there could be at most one row matching at each home. But then a row matching with root mate $`(a,z)`$ would have to contain every same-layer pair in layer $`z`$ reflected about $`a`$. No other row matching could contain such an edge, and the only split matching that could contain it would require the same root mate. The two other layers already have split matchings with home $`a`$ occupying the corresponding same-layer edges. This forces the row matching to pair those two layers across each reflected pair of rows and also at home. It therefore respects the three layers, as do all the split matchings. This contradicts the absence of three regular teams at every deletion.

## Verification

Run `python3 -IB team31.py` here. This uses Python integers, constructs actual representatives on 34 vertices and enumerates the second seeds. The graph example uses [circle_switches.py](circle_switches.py) in the same directory.

The [Lean script](verify_two_exchanges.sh) is run from [lean/](../../lean/) with `lake env bash ../research/wild-number-complete-graphs/verify_two_exchanges.sh`.

* [Regular profiles](WildTeamsCost.lean) are evaluated directly. Equal numbers of selected unmarked vertices on the two cross teams force $`i+j=2k`$. Since $`1\le i+j+k\le5`$, this leaves $`k=1`$, $`j=2-i`$.
* [Special profiles](WildTeamsProfiles.lean) use a separate calculation. They place $`b,d,f`$ in that order, recording whether each choice is the partner of an earlier mark or a free endpoint of a specified type. The product of the available counts gives its multiplicity. The coefficient calculation sums over the number of selected $`AC`$ edges, which determines the other three counts. The [finite proof](WildTeamsExcess.lean) checks each allowed model, including both cyclic orders. It checks that the multiplicities sum to 1,000 and that the average excess is at most 9,900.
* [Price cancellation](WildTeamsFees.lean) and [averaging](WildTeamsAverage.lean) give the lower bounds for the total and the best second seed. [Same-team swaps](WildTeamsSwaps.lean) and [the double count](WildTeamsRepairs.lean) give the three winning continuations and distinguish their unlabelled partitions.
* [The graph implication](WildTeamsThirtyOne.lean) derives the failure bound, the two sharp wild numbers and the paths from the indicated hypotheses. [Forgetting the labels](WildTeamsOrbits.lean) bounds each multiplicity by $`2^9(3!)^3`$. [The total](WildTeamsTotal.lean) uses this and eight first seeds to give the partition count.

These Lean implications take as input the seed families with their sizes and placements, the marked-edge incidence counts, the pattern multiplicity bounds and the closed-side upper bound in each individual matching. The derivation of those inputs from the 31-colour hypothesis is the written argument above. The example and its separation tests are checked in Python. The unrestricted cases at both orders remain open.

Clear1nsight used OpenAI Codex for this argument, formalization and computation.
