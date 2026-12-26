# Above powers with three active parts

The [three-part count](TRIPLE.md) for [Tyomkyn and Uzzell's Question 5.3](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v22i3p9/pdf#page=22), [issue 1659](https://github.com/1337isnot1337/solved-conjectures/issues/1659), extends above powers of three. The two possible extra singles at the endpoint have different thresholds. In the central part we can replace many ordinary words by users omitting two marks in each of two rows. In the other two parts only a few extra users are possible. There the precise cost of assigning contacts to users of the fourth part matters.

Use $`S,H,\alpha,L`$ of [TRIPLE.md](TRIPLE.md). Thus $`S=n-T_4(n,c)`$ counts the maximum number of vertices with no twin and $`1/2\lt\alpha=c\log_2 3\le3/4`$. Set $`N=n-3`$ and take the remainder $`0\le\rho\le m-2`$ in

```math
 (m-1)H+\rho
   =\lfloor\alpha nL\rfloor-t_4(n)+t_4(N)+13m-4m(m-1)+3\cdot2^m+m+3 .
```

**Theorem.** For sufficiently large $`n`$ assume

```math
 \left|\log_3(\alpha n/3)-m\right|\le\xi,\qquad
 H\le 3\cdot3^m+m+\binom m2 .
```

Take $`\xi\gt0`$ small enough for [RANKFOUR.md](RANKFOUR.md), with $`\alpha\xi\lt C/2`$ for $`C=9/4-\alpha+\alpha\log_3(\alpha/3)`$, and $`3^\xi\alpha\lt 3/4`$ if $`\alpha\lt3/4`$. Put

```math
 \begin{aligned}
 z&=\lfloor N/4\rfloor,\qquad
 U=3^m+3m+\binom m2+1,\qquad V=3^m+m+2,
 \\ \Delta(x)&=t_4(N)-x(N-x)-t_3(N-x),
 \qquad t=\min(2,\max(0,z-V)).
 \end{aligned}
```

Then

```math
 S=3+5m+H+\mathbf 1_{\{z\le U+\rho\}}
                +\mathbf 1_{\{t+\Delta(\min(z,V+t))\le\rho\}} .     \tag{1}
```

As in [the two-part endpoint](ENDPOINT.md), $`\Delta(\min(z,x))`$ is the minimum lost cross count with one part capped by $`x`$. It decreases by at least one per unit increase of $`x\lt z`$, since one can move a vertex to that part from a part at least two larger. In particular

```math
           t+\Delta(\min(z,V+t))=
           \min_{0\le a\le2}\left(a+\Delta(\min(z,V+a))\right)        \tag{2}
```

for integer $`a`$. By the sum of squared deviations, the second bonus requires $`z\le V+2+O(\sqrt m)`$ and so implies the first. Both vanish at $`\alpha\lt3/4`$ by the strict bound on $`3^\xi\alpha`$.

[Section 5](#5-the-first-loss-beyond-capacity) gives the next transition when $`H`$ exceeds the capacity in this theorem.

## 1. Construction

Use [Section 1 of TRIPLE.md](TRIPLE.md#1-construction), with independent pivots and row cliques

```math
 E_{1s}=\{b_s,c_s,d_s\},\quad E_{2s}=\{u_s,c_s,d_s\},\quad
 E_{3s}=\{v_s,b_s,d_s\}.
```

Write $`f(1)=2`$, $`f(2)=f(3)=1`$. We keep all required words and the $`m`$ special users in part 1. For any subset of two or three rows we may also give one new user in part 1 all three pivots, omitting both $`b_s,c_s`$ on the chosen rows and $`d_s`$ in every other row. For two rows its net cost is the usual $`m-1`$. For three it costs one more. The original clique and blocking arguments are row by row and apply unchanged.

There is also an option to increase the number of users in part 3. Replace its all-$`d`$ user by $`2+a`$ users with the same mark omissions, each seeing $`z_3`$ and a subset $`X`$ of $`z_1,z_2`$. Introduce users in part 4 missing all $`c_s`$ and seeing the contacts $`Y`$ specified below. Write $`1,2,12`$ for the nonempty subsets. Between these two groups delete precisely those pairs for which $`X\cap Y\ne\varnothing`$.

| $`a`$ | Sets $`X`$ in part 3 | Sets $`Y`$ in part 4 |
|---|---|---|
| 0 | $`\varnothing,12`$ | $`12`$ |
| 1 | $`\varnothing,1,12`$ | $`2,12`$ |
| 2 | $`\varnothing,1,2,12`$ | $`1,2`$ |

Their combined saving relative to $`m-1`$ per user is $`2-a`$. Indeed the respective individual savings are $`|X|`$ and $`|Y|-1`$, and the numbers of deleted user pairs are $`1,3,4`$. Thus this option costs $`a`$ more edges than the original all-$`d`$ user with saving two.

No forbidden clique can contain a new part-4 user. At either pivot it sees, it misses every mark and user of part 3 seeing that pivot. Each missing contact between such a user and $`z_i`$, $`i=1,2`$, is blocked by a part-3 user whose $`X`$ contains $`i`$ but is disjoint from $`Y`$, and a binary-word user in each of parts 1 and 2 seeing $`z_i`$. The table provides the same witnesses with the two groups interchanged. Thus within each group the vertices remain distinct under greedy saturation. No part-4 user gains $`z_3`$, by the witness $`b_s`$, a part-3 user omitting $`v_s`$ and a part-1 user omitting $`d_s`$ and seeing $`z_3`$. Each $`c_s`$ omission in part 4 is blocked by the chosen pivot and users in parts 1 and 2 seeing that pivot and $`c_s`$, for instance the all-$`d`$ users. This distinguishes the new users from part-4 marks. The other distinctions in [TRIPLE.md](TRIPLE.md#1-construction) persist.

**Allocating the users.** By [the calculation above powers](RANKFOUR.md#interior-coefficients-above-powers), $`H=\alpha n-\Theta(n/L)`$. For the baseline $`3+5m+H`$, include all the two-row choices, omit the part-3 option and split the other $`H-m-\binom m2`$ users evenly across active parts. The word capacity holds. Even when $`\alpha=3/4`$, the $`O(m^2)`$ extra places in part 1 fit into the $`\Theta(n/L)`$ space. This lower bound gives the comparisons in [RANKFOUR.md](RANKFOUR.md#interior-coefficients-above-powers) for all the structural upper bounds below.

For the first bonus, take part 1 of size $`z`$ and balance the other three. Leave exactly one nonuser in part 1. In addition to the $`m`$ special users use as many two-row choices as needed up to $`\binom m2`$ to keep the number of ordinary words at most $`3^m`$. Use $`\max(0,z-U)\le\rho`$ three-row choices when necessary. Split the remaining users across parts 2 and 3.

For the second bonus use the option with $`a=t`$, take part 3 of size $`\min(z,V+t)`$ and balance the other three parts. Leave exactly one nonuser in each of parts 1 and 3. The imposed size in part 3 needs at most $`3^m-1`$ words other than the all-$`d`$ group, since the group takes $`2+t`$ places. Part 1 has size $`z+O(\sqrt m)`$ and so fits without three-row choices. The cost is at most $`\rho`$ by (1). Use part 2 for the remaining users.

In both bonus constructions the orders satisfy $`n/4\le3^m+O(m^2)`$. Each active part left to fill has $`n/4-\Theta(n/L)`$ users, fitting the part size and the $`3^m`$ words. All three active counts accommodate the $`O(2^m+m^2)`$ required places. In all cases the total number of users is $`H`$, and only the intended parts have a single nonuser. This proves the lower bound.

## 2. The budget of a graph beating the baseline

Take an extremal graph with $`S>3+5m+H`$. Keep the notation of [TRIPLE.md](TRIPLE.md), including the displayed row cliques above with $`\omega`$ coincidences $`u_s=v_t`$ allowed. Thus $`|M|=5m-\omega`$. Let $`D`$ be the lost complete cross count due to part sizes. Let $`l`$ be the number of nonsingles among the pivots and marks, $`v=h-h_{\mathrm s}`$ the number of nonsingle users, and $`j`$ the number of single unmarked nonusers. Write

```math
 S=3+5m+H+j-d,\qquad h_{\mathrm s}=H+\omega+l-d .
```

By [Section 5 of TRIPLE.md](TRIPLE.md#5-completing-the-count), $`d\ge0`$, $`v=O(1)`$ and $`h=\alpha n-\Theta(n/L)`$. Thus $`d\lt j\le2`$ by the part sizes $`n/4+o(n/L)`$. Part 4 has $`o(n)`$ users by [the foreign-pivot estimate](DOUBLE.md#5-vertices-missing-both-pivots), since every core user there sees a foreign pivot and $`mh\ge\lfloor\alpha nL\rfloor-O(n)`$. For $`\alpha\lt3/4`$ the same argument and the strict ordinary bound in [TRIPLE.md](TRIPLE.md#5-completing-the-count) exclude every single nonuser. Hence $`\alpha=3/4`$ and every singleton part is active.

Let $`E`$ be the sum of $`-g_x`$ over single users of negative saving. Put

```math
 W_0=(|M|-m)(m-1),\quad
 A=13m-W_0-Z+W,\quad P=3\cdot 2^m+m+3.
```

Keeping the discarded costs in [MULTI.md, equation (4)](MULTI.md#2-accounting-in-an-extremal-graph) gives

```math
 D+(m-1)l+(m-3)v+E+A+P-\Pi\le\rho+d(m-1).                          \tag{3}
```

Here $`P-\Pi\ge-O(1)`$ by [STAR.md](STAR.md). We separate the cases according to the first recipients and pivot edges.

## 3. Independent pivots with the recipient map of Section 1

Here $`A\ge2\omega`$ and $`\Pi\le P`$ by [TRIPLE.md, Sections 2–4](TRIPLE.md#2-upper-bound-on-the-contribution-of-the-marks). We need the following consequences of [the forced omissions there](TRIPLE.md#3-forced-omissions) for **all** users.

* In part 1 each user sees its own pivot. Indeed every pivot forces an omission from $`E_{1s}`$ in each row. Beside the ordinary $`3^m`$ words with one omission per row, the only possibilities are nonempty subsets of the rows of arbitrary size, with omissions as in Section 1. To see this, a contact with $`z_2`$ requires an omission in $`\{c_s,d_s\}`$ and one with $`z_3`$ requires an omission in $`\{b_s,d_s\}`$. Each contact is compulsory when its requirements hold. Every missed cross edge must be essential to one requirement since adding it must complete a required set at a contact. Thus a double omission requires both foreign contacts and must be $`b_s,c_s`$. Every single omission in such a word is $`d_s`$. There are no further misses and each type contributes at most one single. A word with $`a\ge3`$ double rows contributes $`a-2`$ to $`E`$ if single.
* In parts 2 and 3, excluding users missing all $`d_s`$, there are at most $`3^m-1`$ singles per part. Such a user in part 2 cannot see $`z_3`$. Seeing $`z_1`$ forces a $`c_s,d_s`$ omission and hence also $`z_2`$. The contacts and all misses are determined by one letter per row. In part 3 only the own pivot is possible and again there is one omission per row.
* For the all-$`d`$ users the argument of [Section 4 of TRIPLE.md](TRIPLE.md#4-the-exact-saving) gives at most two single types in part 2, and at most four in part 3 including the zero-saving type seeing just $`z_3`$. Indeed no further mark omission can be witnessed. The missing cross pairs of users are exactly those to the sets $`Y_i`$ specified there. Here $`Y_i`$ consists of the users of part 4 seeing $`z_i`$.

If $`d=0`$ then $`l=v=0`$. Indeed $`l=0`$ and $`v\le1`$ by (3), while a sole nonsingle user could have no twin among the other vertices. The size of any singleton part is at most $`U+E`$ by the three bullets. Consequently $`z\le U+E+D\le U+\rho`$ by (3) and the unit decrease of $`\Delta`$. This proves the first bonus is necessary. If $`d=1`$, then $`j=2`$ and some singleton part is part 2 or 3. Its size is at most $`V+2+v`$, so $`D=O(m)`$ implies $`z\le V+O(\sqrt m)`$. Again the first bonus holds, and only one is needed.

It remains here to consider $`j=2,d=0`$. Part 2 has size at most $`V`$ if singleton. For part 3 let $`b`$ be its number of all-$`d`$ users. We claim

```math
                 \Pi\le P-\max(0,b-2).
```

Only the last charge in [TRIPLE.md, Section 4](TRIPLE.md#4-the-exact-saving) needs refinement. For $`b\ge3`$ both $`Y_1,Y_2`$ are nonempty, since if one is empty its contact is compulsory. Some user in part 3 has just one of these two contacts. To block the other, a part-4 user must see the latter but not the former, since users sharing either contact across parts 3 and 4 are nonadjacent. Hence $`|Y_1\cup Y_2|\ge2`$. Each singleton $`X`$ therefore costs at least one missing pair and a double $`X`$ at least two, paying for their savings. Part 4 saves at most one edge. For $`b=4`$ both singleton $`X`$ occur, so both differences between $`Y_1,Y_2`$ are nonempty. If part 4 saves an edge, their intersection is nonempty too, forcing at least three misses at the double $`X`$. Thus the net from these two groups is at most $`4-b`$, as claimed.

One singleton part therefore has size at most $`V+a`$ for some $`0\le a\le2`$ with $`D+a\le\rho`$, by (3). Equation (2) now gives the second bonus.

## 4. Other first recipients or adjacent pivots

For a three-cycle of first recipients we have $`u_s=v_s`$ in every row by [TRIPLE.md](TRIPLE.md#2-upper-bound-on-the-contribution-of-the-marks). Each row is then a four-clique, so each pivot misses every mark of its own label. Hence $`Z\le9m+3`$, $`W\ge W_0`$ and $`A\ge4m-3`$, impossible by (3).

Now take the recipient map of Section 1 with at least one pivot edge. The pivots $`z_1,z_2`$ are nonadjacent. Otherwise two representatives seeing both pivots in parts 1 and 2 omitting the same numerical letter at a prescribed row give a forbidden clique with those pivots and the other numerical mark. Such representatives exist by [STAR.md](STAR.md#2-a-first-recipient-for-every-pivot).

We show $`A\ge2m-3`$. Recall the count in [Section 2 of TRIPLE.md](TRIPLE.md#2-upper-bound-on-the-contribution-of-the-marks). After paying for all extra $`z_1`$ contacts and allowing three pivot edges, $`A`$ includes $`2\omega-3`$ plus any missing mark incidences of $`z_2,z_3`$ and any still uncounted missing mark pairs.

* If $`z_2z_3`$ is present, each row lacks at least two of $`z_2b_s,z_3c_s,z_2v_s,z_3u_s`$. Indeed at least one of the first two is absent by the clique $`E_{1s}`$. If just the first is absent, $`E_{2s}`$ forces absence of the fourth. If just the second is absent, $`E_{3s}`$ forces absence of the third.
* If $`z_1z_3`$ is present, $`z_3c_s`$ and $`z_1v_s`$ are absent for each row by $`E_{1s},E_{3s}`$. For every $`v_s`$ absent from the $`u`$ list, one of $`z_2v_s,v_sc_s`$ is absent. Otherwise the clique $`v_s,c_s,d_s`$ is seen by an ordinary single in part 2 by rigidity, giving a forbidden clique with $`z_2`$. A missing $`v_sc_s`$ was not counted in $`W_0`$ or charged to $`z_1v_s`$. This gives $`m+(m-\omega)`$ additional losses.

Thus (3) implies $`d=1,j=2`$, $`D+E=O(1)`$, $`v=0`$ and $`\Pi\ge P-O(1)`$. To finish it suffices to show the singleton in part 2 or 3 has size at most $`3^m+m+O(1)`$. Then $`z\le U`$, giving the one required bonus.

Take either part 2 or part 3. Its users not missing all $`d_s`$ still have at most $`3^m-1`$ single types. Indeed the exclusions in [TRIPLE.md, Section 3](TRIPLE.md#3-forced-omissions) based on existing cliques still hold, independently of pivot edges. In part 2 these users can only see $`z_1,z_2`$, which are nonadjacent. In part 3 they can only see $`z_3`$. Thus the same single-pivot replacement argument as above still applies to their missing cross edges and, in part 2, to adding either missing contact within $`z_1,z_2`$.

For the users missing all $`d_s`$, we show that the contact set again determines all cross misses. The misses forced by single-pivot witnesses are unchanged. Consider a missing cross pair other than a $`d_s`$ omission that is witnessed by two pivots. These must be an adjacent pair including $`z_3`$. Neither of the other two part vertices of the resulting five-clique can be in part 4. A mark there is missed by our user, and a part-4 user seeing both pivots would miss every $`b_s,c_s`$ by [the same exclusions](TRIPLE.md#3-forced-omissions), contradicting $`E=O(1)`$. Thus the two other labels must be 1 and the other of 2 and 3.

Any part-2 and part-3 vertices seeing the same adjacent pivots, at least one an all-$`d`$ user, must already be nonadjacent. Otherwise a common unmarked part-1 neighbor seeing both pivots would complete a five-clique. To find that neighbor for $`z_1,z_3`$ take a binary representative of part 1 prescribing a letter to avoid any given mark as an omission. For $`z_2,z_3`$ take a part-1 representative omitting $`b_s,c_s`$ together at a single position, and $`d`$ elsewhere. All but $`O(1)`$ of these $`m`$ choices occur. Indeed $`\Pi\ge P-O(1)`$, while [MULTI.md, (5)–(6)](MULTI.md#4-acyclic-orders-for-each-pivot) and [STAR.md, Section 3](STAR.md#3-counting-the-users-with-a-double-omission) together bound $`\Pi`$ by $`3\cdot2^m`$ plus the number of these representatives and $`O(1)`$. A specified mark of label 2 or 3 excludes only one choice. In both cases avoid the components of the given users.

Therefore a two-pivot witness can only certify the missing edge to that other part-2 or part-3 vertex, already forced by their contacts. This leaves at most seven single all-$`d`$ users in either part. There are only $`m`$ marks of its label, proving the desired size bound and completing the proof.

## 5. The first loss beyond capacity

Retain the assumptions above except for the bound on $`H`$. Write $`Q=3\cdot3^m+m+\binom m2`$ and $`w=H-Q`$. For $`1\le w\le\rho+m+5`$ we have

```math
         S=3+5m+H-\mathbf 1_{\{w>\rho+4+\mathbf 1_{\{\rho>0\}}\}}.    \tag{4}
```

**Construction.** Denote the loss indicated in (4) by $`\lambda`$. Use $`H-\lambda`$ users with balanced parts. The remaining edge budget is $`\tau=\rho+\lambda(m-1)`$. Use the table of Section 1 with $`a=0`$ for $`\tau=0`$, otherwise $`a=1`$. In addition to the all-$`d`$ user of part 2 seeing all pivots, give another such word in part 2 just $`z_1,z_2`$. Add a part-4 user seeing only $`z_3`$, missing all $`b_s`$ and missing only the first of those two part-2 users among other users. In particular the new part-4 user stays adjacent to all the part-3 users even though they share $`z_3`$. The two extra users save one additional edge between them, canceled by the missing pair.

A five-clique containing the new part-4 user would need a part-2 neighbor seeing $`z_3`$, impossible. For the absent $`z_3`$ contact of the new part-2 user, take the new part-4 user and all-$`d`$ users of parts 1 and 3. For the absent contacts of the new part-4 user take $`c_s`$ and all-$`d`$ users in parts 1 and 2, choosing the new one in part 2. Its omissions of $`b_s`$ are blocked by $`z_3`$ and all-$`d`$ users in parts 1 and 3. The preceding witnesses and distinctions persist.

The table and these additions supply $`4+2a`$ places beyond $`Q`$ at cost $`a`$. Use all one- and two-row choices, then $`\max(0,w-\lambda-4-2a)\le \tau-a`$ three-row choices. Fill to $`H-\lambda`$ with ordinary words, splitting across the three active parts counting one all-$`d`$ word in each. The count fits the alphabets. From $`H=\alpha n-\Theta(n/L)`$ and $`H=3\cdot3^m+O(m^2)`$ we have $`n/4-3^m=\Omega(n/L)`$, giving ample room in every part.

**Excluding singleton parts.** The new lower bound differs by at most one from the previous baseline, so the earlier structural estimates apply. In particular $`h_{\mathrm s}\ge H-O(1)`$ and $`v=O(1)`$. Let $`F`$ count core singles seeing a foreign pivot. The sum of the numbers of missing cross pairs above $`m`$ per user is $`O(F)+o(n)`$. Indeed before doubling the pairs of users, counting edges gives

```math
 \sum_x(\ell_x-m)+e(R_{\mathrm{miss}})
 \le \lfloor\alpha n L\rfloor-t_4(n)+t_4(N)+Z
       -(m-1)h+\sum_x(t_x-1).
```

Here $`R_{\mathrm{miss}}`$ denotes the missing-pair graph of users. The first terms through $`-(m-1)h`$ are at most $`O(2^m+m^2)`$, and every user with multiple contacts is counted in $`F`$, lies outside the core or is nonsingle. Doubling the missing user pairs at most doubles this bound.

It follows that $`F=o(n/L)`$. Otherwise along a subsequence with $`F\ge c'n/L`$ for some $`c'>0`$, one fixed part and contact pattern contains $`s=\Omega(F)`$ such singles. By [the foreign-pivot estimate](WINDOW.md#2-cost-of-using-another-parts-pivot) their mean cross misses are at least $`\log_3 s+(1-\log_3 2)m=m+\Omega(L)`$, contradicting the sum bound. Since only $`o(n/L)`$ vertices lie outside the core, each part has at most $`3^m+o(n/L)`$ users. Thus no nonuser is single.

**Sharpness.** It suffices to consider $`S\ge3+5m+H`$. Equation (3) applies with $`j=d=0`$ by the earlier bound $`h_{\mathrm s}\le H+\omega`$. Section 4 excludes a three-cycle or adjacent pivots and Section 3 gives $`l=v=0`$. Every user is therefore single.

A part-4 user's contacts determine all its omissions. For each contact $`i`$ they must include every mark of the third active label $`a(i)`$ of [TRIPLE.md](TRIPLE.md#3-forced-omissions) and every user there seeing $`z_i`$. No further omission can be witnessed since a clique at $`z_i`$ needs that label. There are at most seven such users. If one sees $`z_3`$ and another pivot, it misses all $`b_s,c_s`$, so $`E\ge m-2`$. Hence $`\rho=E=m-2`$ with no negative saving left for any three-row or larger choice. The bounds of two and four all-$`d`$ types in parts 2 and 3 together with seven part-4 users then give $`w\le11`$, within the threshold in (4) for large $`m`$.

Otherwise the part-2 all-$`d`$ users and a possible part-4 user seeing only $`z_3`$ give at most two places beyond the one part-2 word already counted in $`Q`$. As in [TRIPLE.md, Section 4](TRIPLE.md#4-the-exact-saving), their net saving is at most two. Let $`b`$ count all-$`d`$ users in part 3 and $`y`$ count the other part-4 users with contacts among $`z_1,z_2`$. Let their combined saving after missing user pairs be $`2-\delta`$. By Section 3 we have $`\delta\ge\max(0,b-2)`$. We claim

```math
                  b+y-1-\delta\le 2+\mathbf 1_{\{\delta>0\}} .
```

This is immediate for $`y\le1`$. For $`y=2`$ each $`X`$ costs at least $`|X|`$ missing pairs, so $`\delta\ge1`$, enough since $`b\le 2+\delta`$. For $`y=3`$ every nonempty $`X`$ costs $`|X|+1`$ pairs. At least $`b-1`$ sets are nonempty, so $`\delta\ge b`$.

Section 3 and (3) give $`E+\delta\le\rho`$. Counting at most $`E`$ three-row or larger choices, we get $`w\le h_{\mathrm s}-Q\le E+2+(b+y-1)\le \rho+4+\mathbf 1_{\{\rho>0\}}`$, proving (4).

**Both values occur arbitrarily far out.** For each large $`m`$ consider orders from $`n_0=\lceil3\cdot3^m/\alpha\rceil`$ to $`\lfloor n_0(1+2C/(\alpha m))\rfloor`$. Throughout this interval the logarithmic test holds. The expansion of $`L(\alpha-H/n)`$ in [RANKFOUR.md](RANKFOUR.md#interior-coefficients-above-powers) gives $`H-Q=-\Theta(n/L)`$ at the first order and $`H-Q=\Theta(n/L)`$ at the last. By the mean value theorem, the numerator defining $`H`$ increases by $`\alpha m+O(1)`$ per step, strictly between zero and $`m-1`$. Hence $`w`$ takes every intermediate integer. In particular $`w=1`$ gives no loss and $`w=m+4`$ gives a loss of one, independently of the remainder.

## Checks and scope

Run `python3 -I -B check_threecap.py` from this directory. The [script](check_threecap.py) checks the contact table and the upper bound on the saving for each group size, and tests the cap optimizations over 3,474 size pairs. Its nine graph examples through order 1,091 passed the [integer budget, clique and twin checks](check_triple.py). Every missing pair, 433,079 in total, already had a common triangle.

For example, at $`m=5,\alpha=3/4,n=1017`$ we obtain $`H=652,\rho=3,t=2`$ and $`\Delta(252)=1`$, giving both bonuses in the test. At order 1,091 it uses three users with three double rows, paying the whole remainder for one bonus. At $`m=4,\alpha=3/5`$ the order 573 has $`H=253`$, meeting the capacity with equality. The next order exceeds it.

For Section 5 the script enumerates 5,940 contact profiles satisfying the necessary witness conditions tested there, with budgets from zero to $`2m-3`$ for $`13\le m\le22`$. Nine additional graphs through order 1,145 passed the same checks, including 411,427 missing pairs. At $`m=4,\alpha=2/3`$, orders 477 and 478 have the same $`H=258`$ with remainders 0 and 2. The construction uses 257 users and 258 users respectively.

These finite examples check the ingredients without a small-order optimality claim. This is a written result with the same [core](CORE.md) and [rigidity](WINDOW.md#1-rigidity-of-the-main-choices) inputs of Cinna Davis's project as [TRIPLE.md](TRIPLE.md). Lean checks [representative selection](DOUBLE.md#verification-and-scope) and [supporting inequalities for words and recipient maps](STAR.md#lean-verification-of-the-finite-inequalities). The integer counts here are written arguments. General orders remain open.
