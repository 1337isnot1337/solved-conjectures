# A mixed triangle and pentagon factor

**Written partial result for [Erdős #64, issue #296](https://github.com/1337isnot1337/solved-conjectures/issues/296), 12 December 2026, eg19.** Self-audited. No independent review, formalization or priority claim.

**Theorem.** Let $`G`$ be a nonempty finite simple cubic graph with a spanning 2-factor whose components are triangles and pentagons. Suppose no edge outside the factor joins two of its triangles. Then $`G`$ contains a simple cycle of length $`2^k`$ for some $`k\ge2`$.

There is no bound on order, no connectivity assumption and no requirement that factor triangles alternate with pentagons. A pentagon may be linked twice to a triangle and may be linked to many other pentagons. A graph containing such a cubic subgraph also has the conclusion.

The [original question, item 3 on p. 174](https://revistas.usp.br/resenhasimeusp/en/article/download/74798/78366) allows arbitrary minimum degree at least three and requires no prescribed factor. In this argument independence of the factor triangles ensures a nonnegative edge count in the length calculation. It remains a restriction.

## Sources of the method

[Weiqi Jiang, 10 November 2026, §2](https://doi.org/10.5281/zenodo.24088400) proves the pentagon-factor case even without cubicity. His proof prescribes pentagon turn distances periodically, closes a path on its first return, and combines two bad returns. His Theorem 2 also handles cubic graphs covered by possibly overlapping pentagons. [EvanDashRust](https://github.com/EvanDashRust/Conjecture-Killers/blob/9395a3784e28031f6006cfc873461f359f6784d5/Research/Erdos64/work/constructions/alternating_pentagons.md) uses consecutive turns in alternating networks of pentagons and single bare vertices. See also [Fang, v2, §9](https://doi.org/10.5281/zenodo.25118064) on pentagon clusters and truncations, and [Salehi Nowbandegani et al.](https://arxiv.org/abs/1109.5398) on triangle expansion.

Here the other pieces are triangles with a choice of two lengths. A bad return can be arbitrarily long, including a sequence of alternating pieces. We absorb pairs of links, run a period of six on only a subset of the links, and compare two overlapping returns by their distances from powers of two.

## Blocks and path lengths

Assume $`G`$ has no dyadic cycle. Call the edges outside the factor links. Each vertex has just one. A pentagon has no chord since that gives a square. Between two pentagons there is at most one link. Two links and one arc at each end have length four if both pairs are adjacent and we use the short arcs. If one pair is adjacent and one is not, use lengths four and two to give eight in total. If neither pair is adjacent use lengths three and three. Two links between a triangle and a pentagon must attach at nonadjacent sites of the pentagon by square exclusion. Three such links are impossible.

Absorb each triangle linked twice to a pentagon into that pentagon's block, keeping both links inside. Write $`P`$ for a plain pentagon, $`T`$ for an unabsorbed triangle, $`X`$ for a pentagon with one triangle absorbed and $`Y`$ for one with two absorbed. The graph of blocks and remaining links has no loops. We allow parallel links and regard two parallel links as a possible return. Each port has just one external link and a port on a triangle can only be linked to a port on a pentagon. The three neighbors of a block $`T`$ are distinct.

Number a pentagon cyclically from 0 to 4. In $`X`$ take attachment sites 0 and 2, so the remaining pentagon ports are $`m=1,n=3,o=4`$. Write $`z`$ for the remaining triangle port. In $`Y`$ take the attachment pairs $`(0,2)`$ and $`(1,3)`$ up to reflection and rotation. The remaining ports are $`u=4`$ and two triangle ports $`z,z'`$.

The following sets count vertices of an internal simple path, equivalently its edge length plus one for the departing link. The table records every attainable value. A turn uses two different ports.

| Block | Ports | Turn | Values |
| --- | --- | --- | --- |
| $`P`$ | adjacent | $`P_1`$ | 2, 5 |
| $`P`$ | nonadjacent | $`P_2`$ | 3, 4 |
| $`T`$ | any | $`T`$ | 2, 3 |
| $`X`$ | $`n,o`$ | $`A`$ | 2, 5, 6, 7 |
| $`X`$ | $`m,n`$ or $`m,o`$ | $`B`$ | 3, 4, 6, 7, 8 |
| $`X`$ | $`m,z`$ | $`C`$ | 4, 5, 7, 8 |
| $`X`$ | $`n,z`$ or $`o,z`$ | $`D`$ | 4, 5, 6, 7, 8 |
| $`Y`$ | $`z,z'`$ | $`E`$ | 6 through 11 |
| $`Y`$ | $`u,z`$ or $`u,z'`$ | $`F`$ | 4 through 11 |

For a direct way to reproduce the small table, start with the first port and append each unused neighbor in turn, stopping at the second port and recording the number of vertices used. The [replay](check_mixed_pentagons.py) implements this recurrence for all pairs. For a cycle of distinct blocks the values can be summed independently. The paths and links form a simple physical cycle even for a return on two blocks.

## Growing the path

Start with any block and a link to another block. Keep a path of distinct blocks. At each new last block prescribe the following departures.

* At $`T`$ allow either other port.
* At $`X`$ entering $`z`$, allow $`n`$ or $`o`$. Entering a pentagon port, allow the other end of any $`B`$ turn from that port.
* At $`Y`$ allow any $`F`$ turn from the incoming port.
* At $`P`$ count the links so far on the path joining two plain $`P`$ blocks. If the incoming link is such a link and its count is a multiple of six, prescribe $`P_2`$. In all other cases prescribe $`P_1`$. There are two possible departures.

Extend if some prescribed departure reaches a new block. Otherwise every prescribed link closes a suffix of the path. At its first block, the turn onto the original outgoing link has no prescription. All other turns, including the turn at the last block, obey the rule. Call the resulting cycle of blocks a return. It is *bad* if its sets in the table give no dyadic sum. We will show the prescribed links cannot all give bad returns.

## Returned lengths

Use $`a,b,c,d,e,f`$ for the counts of the six capital-letter turns $`A`$ through $`F`$ respectively. Let $`w`$ count $`P_2`$ turns. Put

```math
p=\#\{\text{blocks other than }T\},\qquad
t=\#\{T\}+c+d+2e+f,\qquad r=p+t,\qquad s=p-t .
```

Thus $`t`$ counts unabsorbed triangles used plus the number of used ports on absorbed triangles. On the cycle there are $`p+\#\{T\}`$ links, and exactly $`2\#\{T\}+c+d+2e+f`$ have a port on a triangle. Consequently $`s\ge0`$ counts links between pentagon ports and $`r\equiv s\pmod2`$. If $`k`$ links along the suffix before closure join two plain pentagons, $`k\le s`$. Hence

```math
\lfloor k/6\rfloor\le w\le 1+\lceil k/6\rceil\le1+\lceil s/6\rceil,
```

where the extra one is allowed only at the start. The minimum sum $`L`$ and maximum sum $`H`$ in the table satisfy

```math
L=2r+w+b,\qquad H-2L=s-3w+\beta,\qquad \beta=2a+b+3f.
```

### Interval case

For $`t+w+b\ge2`$ all lengths from $`L`$ through $`H`$ occur. Indeed $`D,E,F`$ already supply intervals of width at least two, and otherwise any two rows from $`P_2,T,B,C`$ sum to an interval of width at least two. Every remaining row has consecutive values at most three apart.

If such a return is bad, let $`h`$ be the difference between $`L`$ and the preceding power of two. Then

```math
h\ge1,\qquad 2h\lt 3w-s-\beta,\qquad 2r+w+b-h\equiv0\pmod4.
```

Here $`L\ge4`$ and $`L`$ itself is excluded. There are only the following possibilities.

| Case | $`s`$ | $`w`$ | $`a,b,f`$ | $`h`$ | Power of two |
| --- | --- | --- | --- | --- | --- |
| I | 0 | 1 | 0, 0, 0 | 1 | $`r`$ |
| II | 1 | 2 | 0, 1, 0 | 1 | $`r+1`$ |

To see this, $`s\ge4`$ gives $`3w-s\le2`$ by the ceiling bound (check 4 through 9, then add six). For $`s=0`$ only $`w=1,\beta=0,h=1`$ works. For $`1\le s\le3`$ we need $`w=2`$ and $`\beta\le3-s`$. Hence $`f=0`$. Substitution of $`r\equiv s\pmod2`$ gives $`2s+2+b-h\equiv0\pmod4`$, leaving precisely II. In both rows the power in the last column is at least four. In I, $`r=2`$ would require a plain pentagon with two links to one unabsorbed triangle. In II there are two distinct $`P_2`$ turns and a $`B`$ turn, so $`r\ge5`$.

In I the $`P_2`$ must be the first turn, since $`s=0`$. In II one $`P_2`$ must be first and the other must follow the unique link between pentagon ports, which therefore joins two plain pentagons on the suffix. Thus the closing link in either case goes from a triangle port of the last block to a plain pentagon. The last block can only be $`T`$ or $`X`$ with turn $`D`$.

### Remaining short returns

For $`t+w+b\le1`$ the following table includes every bad return. Words list turns with multiplicity without specifying order.

| Turns | Number of plain pentagons |
| --- | --- |
| All $`P_1`$ | 3 or 6 |
| One $`P_2`$, all others $`P_1`$ | 5 or 10 |
| $`T,P_1,P_1`$ or $`T,A,P_1`$ | 2 or 1 |
| $`C,P_1`$ | 1 |

Here are details of the short calculation. Any $`D`$ or $`F`$ gives an interval with $`w=0`$ and $`H\ge2L`$, and $`E`$ is outside this case. Both $`A`$ and $`C`$ are possible only at the first turn, so $`a+c\le1`$.

If $`b=1`$ then $`t=w=0`$. Subtracting minima, the $`B`$ row gives 0, 1 and 3 through 5. Further $`P_1`$ or $`A`$ turns leave only 2 possibly missing up to the maximum. Since $`L`$ is odd and $`H\ge2L`$, this cannot exclude a power.

If $`a=1,b=0`$ and $`t=w=0`$, the sums cover $`L`$ and $`L+3`$ through $`H`$. Now $`p\ge2`$ and $`H\ge2L+4`$, so even a missed power in the gap can be doubled. With $`a=1,b=0,t+w=1`$, we also get $`L+1`$, leaving just $`L+2`$ possibly missing. For $`w=1`$ this is odd and $`H\ge2L`$. For $`t=1`$ we have $`H-2L=p+1`$. Only $`p\le2`$ needs checking, giving the row with $`T,A,P_1`$ (the two-block sum with $`T,A`$ includes four).

Finally suppose $`a=b=0`$. With $`t=0`$ the return consists of $`p`$ plain pentagons, so $`k=p-1`$ and $`p\le12`$ (at most six if $`w=0`$). With $`t=1`$ we have $`w=0`$ and either one $`T`$ or one $`C`$ with the rest plain. A single $`T`$ leaves at least $`p-2`$ plain-to-plain path links. A $`C`$ must be first and also leaves at least $`p-2`$ such links. Thus $`p\le7`$. For each of these ranges test the sums

```math
2r+w+3i+j,\qquad 0\le i\le p-w,\qquad 0\le j\le t+w .
```

This expression also holds for $`C`$ since its set is the sum of $`P_1`$ and $`T`$. These finite tests give the remaining rows.

## Why extension cannot stop

At $`Y`$ the prescribed $`F`$ is in none of the bad cases. At $`X`$ a prescribed $`B`$ is impossible at the end of a bad return as well. If the incoming port is $`z`$, the two prescribed $`D`$ exits are pentagon ports. A bad return at $`D`$ would need a triangle port for the closing link, again impossible.

### End block $`T`$

The two closing links go to different earlier blocks. A short bad return ending in $`T`$ must have three blocks, with a link between pentagon ports on the path and no $`P_2`$ turn. There is at most one such start. It cannot coexist with a longer bad return. Indeed I has no link between pentagon ports. In II the only such link is between plain pentagons and the following turn on the path must be $`P_2`$, which would still be present on the short return.

Now suppose both closures are of types I or II. Write $`r_1,r_2`$ for their parameters with the earlier start first, so $`r_1\gt r_2`$. Both starts are plain pentagons. The later return is a suffix with the same last triangle. Its internal links between pentagon ports also occur in the longer return. Thus the two types in order can only be I/I, II/II, or II/I.

Take the path from the earlier start to the later start and close it by the two links to the last triangle. This is a cycle of distinct blocks. The turn at the earlier start is unchanged. The turn at the later start may change, but still uses a plain pentagon. The last triangle has the same set for any turn. For the new cycle,

```math
r_3=r_1-r_2+2,\qquad s_3=s_1-s_2.
```

Indeed one plain pentagon and one triangle must be included after subtraction. Put $`\epsilon_i=s_i`$ for $`i=1,2,3`$ and $`M_i=r_i+\epsilon_i`$. Then $`M_1,M_2`$ are powers of two, $`M_1\gt M_2\ge4`$, and

```math
M_1/2\lt M_3=M_1-M_2+2\lt M_1.
```

For equal types we have $`s_3=0`$, $`\beta_3=0`$ and $`1\le w_3\le2`$. In II/II the common $`B`$ and the internal prescribed $`P_2`$ are in the discarded suffix. For II/I we have $`s_3=1`$, $`b_3=1`$, $`\beta_3=1`$ and $`1\le w_3\le3`$. In each case the sums form an interval since there is a $`T`$ and a $`P_2`$.

For $`s_3=0`$, the only possible preceding power under the bad-interval inequalities is $`2r_3`$ (use $`h=1`$ or $`2`$ respectively). For $`s_3=1`$, $`w_3=1`$ already gives a dyadic, and for $`w_3=2,3`$ the only possible preceding power is $`2r_3+2`$ (respectively $`h=1,2`$ by parity). These candidates equal $`2M_3`$, which is not a power. This rules out the two closures.

### End block $`P`$

Only the short table applies. In the mixed rows the first block of a return is the only possible position of $`A`$ or $`C`$. Two bad closing links cannot return to the same block. A pair of links between plain pentagons is impossible, and $`T`$ has distinct neighbors. At $`X`$ the original outgoing port allows at most one closing port of the required kind, $`A`$ for the three-block word with a triangle or $`C`$ for the two-block word. For returns with different starts, a longer mixed word would need three blocks and its last two would have to include a $`C`$ at the middle block. This is impossible. A shorter mixed word cannot be a suffix of an all-plain word.

It remains to consider two pure returns. Their lengths in blocks $`i\gt j`$ are distinct members of $`\{3,5,6,10\}`$. The prescribed last turn must be adjacent. Otherwise the last link of the path triggers $`P_2`$, excluding 3 and 6. A return of length 10 would also include the trigger six path links earlier, giving at least two $`P_2`$ turns, also excluded. Thus only length 5 would be possible.

Close the segment between the two starts through the last block. Its length in blocks is $`i-j+2`$. At the last block the two prescribed departures are at distance two from one another. The new $`P_2`$ count is at least one and at most two plus the longer return's count. The table of sums for the new cycle gives a power in every case below.

| $`(i,j)`$ | Blocks | $`P_2`$ counts that need to work | Attainable power for each count |
| --- | --- | --- | --- |
| $`(5,3)`$ | 4 | 1, 2, 3 | 16 |
| $`(6,3)`$ | 5 | 2 | 16 |
| $`(6,5)`$ | 3 | 1, 2 | 8 |
| $`(10,3)`$ | 9 | 1, 2, 3 | 32 |
| $`(10,5)`$ | 7 | 1, 2, 3 | 16, 16, 32 respectively |
| $`(10,6)`$ | 6 | 1, 2, 3 | 16 |

For $`(6,3)`$ both original returns use only adjacent turns. At the later start, the incoming port of the path and the closing port are distinct neighbors of its original outgoing port, so the new turn is at distance two. Together with the last block this gives exactly two. All table entries follow by using $`2r+w+3i'+j'`$ with $`0\le i'\le r-w`$ and $`0\le j'\le w`$.

Consequently a path that cannot be extended produces a dyadic cycle. Finiteness proves the theorem.

## Checks and limits

Run the [Python checker](check_mixed_pentagons.py) without arguments to reproduce the internal path spectra, interval ingredients, short powers and the two-return arithmetic. These are finite checks of the written argument. The proof for arbitrary order uses the path and power comparisons above. A general cubic graph need not have the stated factor, and the argument gives no reduction of an arbitrary minimum-degree-three graph to this family.
