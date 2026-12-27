# Seven sets and a transversal bound of thirteen fifteenths

Research manuscript for <https://github.com/1337isnot1337/solved-conjectures/issues/786>, 27 December 2026. OpenAI Codex and Cinna Davis.

**Theorem.** Let $`\mathcal H`$ be a family of sets of size $`k`$ such that every seven members can be hit by two points. Then

```math
 \tau(\mathcal H)\le 13k/15+6.
```

This is a partial answer to part (i) of <https://www.erdosproblems.com/644>. The question asks for the leading constant $`3/4`$. Theorem 2 of Fon-Der-Flaass, Kostochka and Woodall, <https://kostochk.web.illinois.edu/docs/2000/dm1999FlaWoo.pdf#page=5>, gives $`\lceil7k/8\rceil`$. We use their idea of starting with three sets having empty common intersection. The first arrangement below is their Lemma 1 in continuous units. A second arrangement leaves two gaps in the possible pairwise intersection sizes. We apply the gaps again after choosing a fourth set. No restriction on the ground set is needed.

## Requests and units

Suppose the bound fails. There are at least seven members, so the local condition holds also for at most seven choices, allowing repetitions. Replace each point by an interval of length $`30/k`$ and each member by the union of its intervals. We write $`|S|`$ for length and $`AB`$ for intersection. Every member has size 30. A request for a region of size at most 26 selects a member avoiding that region. Indeed, each request below cuts through at most six point intervals. Asking to avoid the original points whose intervals are touched costs at most $`26k/30+6`$ points.

Precisely, take half-open intervals and concatenate the intervals of a region in any order when partitioning that region into pieces of prescribed sizes. All regions defined by membership in chosen sets are unions of whole intervals. In a partition into $`n`$ parts at most $`n-1`$ point intervals are cut. We count cuts only for the request in question. Later membership regions are again unions of whole intervals. Empty parts are allowed. A hitting pair for the original members would yield a hitting pair for the unions.

A triple $`A,B,C`$ is **good** if $`ABC=\varnothing`$. Write

```math
 X=AB,\quad Y=AC,\quad Z=BC,\qquad
 u=|X|,\quad v=|Y|,\quad w=|Z|,\quad P=u+v+w.
```

The parts unique to $`A,B,C`$ are $`A_0,B_0,C_0`$, of sizes

```math
 a=30-u-v,\qquad b=30-u-w,\qquad c=30-v-w.
```

Every hitting pair has one point in a double region and the other in the opposite set, for instance in $`X`$ and $`C`$. It suffices to put each possible hitting pair together in at least one request.

## Two arrangements of four requests

**First arrangement.** A good triple is impossible when $`u\le14`$, $`v,w\le11`$ and $`v+w\le18`$.

For the first arrangement put $`X`$ in requests 1, 2, 3, put $`Y`$ in 1, 4 and $`Z`$ in 2, 4. Distribute $`A_0`$ over 2, 4, $`B_0`$ over 1, 4 and $`C_0`$ over 1, 2, 3. Every possible pair is covered. The spare capacities after placing the double regions are

```math
 26-u-v,\quad26-u-w,\quad26-u,\quad26-v-w .
```

The two capacities for $`A_0`$ suffice since $`2w\le22`$, and likewise for $`B_0`$. Their joint capacity in 1, 2, 4 suffices since $`v+w\le18`$. Place as much as possible of these two parts in 4, sending the rest to 2 and 1 respectively. The capacity in 1, 2, 3 before these placements is at least $`c`$ since $`3u\le48`$. The total required size of all four requests is $`90+u\le104`$. Thus $`C_0`$ fits. The three partitions use at most four cuts.

**Second arrangement.** Write $`u_1=u,u_2=v,u_3=w`$. A good triple is impossible when all three sizes are at most 15 and

```math
 \sum_{i=1}^3(2u_i-22)_+\le P-26,\qquad s_+=\max(s,0).
 \tag{1}
```

Choose $`(2u_i-22)_+\le p_i\le u_i`$ with sum $`P-26`$. Use requests 0, 1, 2, 3. Of double region $`i`$, put length $`p_i`$ into all three nonzero requests, and its remainder into requests 0 and $`i`$. Put the opposite single region only into request $`i`$. Every pair across different double regions occurs in some request, and request $`i`$ contains its double region and the entire opposite single region. The cost of request 0 is 26. Request $`i`$ costs

```math
 u_i+(30-P+u_i)+\sum_{j\ne i}p_j=4+2u_i-p_i\le26 .
```

This uses at most three cuts.

Together the arrangements give these exclusions, allowing any permutation of the three sizes.

* One size at most 14 and the others at most 11. Use the largest size as $`u`$. For $`v+w\le18`$ use the first arrangement. Otherwise $`P>26`$ because $`u\ge v>9`$, and $`v+w>18\ge u+4`$, giving (1).
* Two sizes $`u,v`$ in $`(11,15]`$, the third $`w\le11`$, and $`u+v-w\le18`$. This is (1).
* Three sizes in $`(11,15]`$ with $`P\le40`$. This too is (1).

## Gaps for any pair

Take a pair with intersection of size $`s\le26`$. Request the intersection and a portion of size $`(26-s)/2`$ from each difference. The response completes a good triple in which each new intersection has size at most $`(34-s)/2`$.

1. If $`12\le s\le14`$, both new sizes are at most 11. This is excluded.
2. If $`8\le s\le11`$ both new sizes are at most 13. Either one of them is at most 11, or their sum minus $`s`$ is at most $`34-2s\le18`$. Both possibilities are excluded.
3. If $`6\le s\lt8`$, both new sizes are at most 14, hence less than 12 by step 1. Again either one is at most 11, or their sum minus $`s`$ is less than $`24-6=18`$.

Thus **no pair of members has intersection size in $`[6,11]\cup[12,14]`$**.

## Choosing the first three members

Let $`m`$ be the maximum intersection size at most 15 between two members. This exists since intersection sizes are discrete, and requesting 26 from one member yields an intersection at most 4. Choose a pair with intersection $`m`$, and request their intersection plus $`(26-m)/2`$ from each difference. This gives a good triple. Each new intersection is at most $`(34-m)/2`$.

If $`m\lt4`$, either all three intersections are at most $`m`$, which is settled above, or exactly one exceeds 15 since the two new intersections are disjoint inside the third member. Relabel that large intersection $`X`$, so $`15\lt u\le17-m/2`$ and $`v,w\le m`$. Request all three double regions and extend the request inside $`C`$ until it has size 26. The response $`D`$ has $`r=|DC|\le4+u`$ and $`|DA|,|DB|\le m`$ since both are at most $`30-u\lt15`$. The only pairs still possible are between $`X`$ and $`DC`$, $`Y`$ and $`DB`$, or $`Z`$ and $`DA`$. Spend two requests on $`X`$ with pieces of $`DC`$ of size at most $`26-u`$. The third request accommodates all of $`Y,Z,DB,DA`$, totalling at most $`4m`$. If any of $`DC`$ is left, include it and $`X`$ in that third request. In this case $`3u>48`$, so $`m\lt2`$, and the third cost is at most $`4m+4u-48\le20+2m`$.

Assume $`m\ge4`$. Both new intersections are at most 15, hence at most $`m`$. Put $`u=m`$ and order $`v\ge w`$. By the exclusions and gaps we must have one of the following two cases.

* **I.** $`14\lt u\le15`$. The new sizes are at most 10 and hence less than 6.
* **II.** $`11\lt v\le u\lt12`$ and $`w\lt6`$. Indeed $`v\le11`$ would give the first exclusion, while if all three sizes exceeded 11 their sum would be at most $`u+34-u=34`$, giving the third exclusion.

## Using the fourth member

Request $`Y,Z`$ and as much of $`X`$ as fits. Spend any remainder in $`C_0`$. For the response $`D`$ set

```math
 h=|DX|\le(P-26)_+,\quad r=|DC_0|\le4+u,\quad
 x=|DA_0|,\quad y=|DB_0| .
```

We have $`r+x+y+h\le30`$. Put $`U=u+r,V=v+y,W=w+x`$. The possible surviving pairs lie across the following four pairs of regions.

```math
 (X,DC_0),\quad(Y,DB_0),\quad(Z,DA_0),\quad(DX,C).
```

Indeed a hitting pair for the first three members uses one double region and the opposite set. If it meets $`D`$ in a double region then that point lies in $`DX`$. Otherwise it has to meet $`D`$ in the opposite single region. The first three tasks have respective costs $`U,V,W`$ when done whole.

**Case I with $`P>26`$.** We have

```math
 |AD|=x+h\le a+P-26=4+w\lt10,\qquad
 |BD|=y+h\le b+P-26=4+v\lt10 .
```

By the gaps both are less than 6. Use one request for $`Y,Z,DB_0,DA_0,DX`$. Its cost $`V+W+h`$ is less than 24. In each of the last two requests put $`X`$, and distribute $`C_0`$ between them. This fits since $`c=30-P+u\lt19`$ and $`2(26-u)\ge22`$. This covers all four tasks.

**Case I with $`P\le26`$.** Here $`h=0`$. Each of $`V,W`$ is at most $`30-u+\max(v,w)\lt22`$. If $`U\le26`$ use one request per task. If $`V+W\le26`$ use one request for these two tasks and put $`X`$ in each remaining request, splitting $`DC_0`$ between them since $`r\le19`$.

Otherwise put $`q=V+W-26`$. We have $`0\lt q\lt4`$ from $`U>26`$ and $`U+V+W\le P+30\le56`$. Also $`q\le x`$ since $`v+w+y\le30-u+v\le26`$. Use a request for $`Y,DB_0,Z`$ and all but $`q`$ of $`DA_0`$. Each remaining request includes $`X`$. Put $`Z`$ and the omitted part of $`DA_0`$ into one, using $`w+q\lt10\le26-u`$. Distribute $`DC_0`$ over both. This fits because $`r\le30-x-y=4+v+w-q`$, so

```math
 52-2u-r\ge48-u-P+q\ge7+q .
```

**Case II.** If $`P>26`$, then $`x+h\le4+w\lt10`$. Otherwise $`x+h\le a\lt8`$. In either event the gap gives $`x+h=|AD|\lt6`$. Hence $`W+h\lt12`$.

At least one of $`U,V+h`$ is at most 26. Otherwise both $`r=|CD|`$ and $`y+h=|BD|`$ exceed $`26-u>14`$. By the maximality of $`m=u\lt12`$ they would both exceed 15, contradicting $`r+y+h\le30`$.

If $`V+h\le26`$, take one request with $`Y,DB_0,DX`$. Put $`X`$ in each of the remaining two, and add $`Z,DA_0`$ to one of them. Distribute $`DC_0`$ over the two, using all of $`C_0`$ instead if $`h>0`$. Indeed $`r\le4+u\lt16`$, and if $`h>0`$ then $`c=30-P+u\lt16`$. We have $`u+W\lt24`$ and $`2u+W+16\lt52`$.

Finally suppose $`V+h>26`$, so $`U\le26`$. Take one request with $`X,DC_0`$. Put $`Y,DX`$ in both other requests, add $`Z,DA_0`$ to one and distribute $`DB_0`$ between them. We have $`v+h+W\lt24`$. Also $`y+h\le4+v\lt16`$ when $`h>0`$. If $`h=0`$, then $`y\le30-u-w\lt19-w`$. In both cases

```math
 2(v+h)+y+W=2v+(y+h)+w+(x+h)\lt52 ,
```

using $`2v\le34-u\lt23`$ and $`w\lt6`$. If $`h>0`$, distribute the rest of $`C_0`$ over all three spare capacities, since the total including this extra portion is

```math
 u+c+2(v+h)+y+W=u+v+30+(x+h)+(y+h)\lt76 .
```

In each final arrangement including $`DX`$ with $`Y,Z`$ and with all pieces of $`C_0`$ when necessary takes care of the fourth task. These last partitions use at most three cuts. Every possible hitting pair has been eliminated, proving the theorem.
