# Compatible cycles from cycle factors at several scales

**Written partial for [Erdős #64, issue #296](https://github.com/1337isnot1337/solved-conjectures/issues/296), 12 December 2026, eg19.** The last application includes a small finite search. No claim of priority, independent review, formal verification or a general solution.

A length $`j\ge3`$ is *compatible* if $`[2j,3j]`$ contains a power of two. The incompatible lengths are exactly

```math
p\lt j\lt 4p/3
```

for powers of two $`p\ge4`$. A cubic graph $`H`$ has a compatible cycle precisely when replacing every vertex by a triangle, one incident edge per corner, gives a graph with a dyadic simple cycle. Indeed a nontriangle cycle uses two links at each visited triangle, so it projects to a simple cycle of $`H`$. In reverse, each visit contributes two or three edges including the departure.

## Results

Let $`H`$ be a finite nonempty simple graph with a spanning 2-factor. A *ring* is a component of this factor. Call an edge between different rings a *link*. There can be many links between two rings, including links meeting at a common vertex. The results also apply to any graph containing such an $`H`$.

A compatible ring settles the question immediately. Assign each incompatible ring of length $`m`$ the scale $`s`$ given by the power $`p`$ above, **except** that lengths 5 and 10 have scales 8 and 16 respectively. Thus $`m\lt4s/3`$ always.

**Theorem.** Suppose each vertex has a link. Then $`H`$ has a compatible cycle under either of the following hypotheses.

1. Across each link the larger scale is at most twice the smaller. There is no bound on the number of scales.
2. All scales lie in $`\{P,2P,4P\}`$ for some power of two $`P\ge8`$.

In particular the second condition covers ring lengths anywhere in $`[P,8P]`$ for $`P\ge8`$, as compatible lengths in that interval already suffice. Neither condition requires a girth bound or a simple quotient. The two hypotheses can be checked separately on different connected components of the link quotient.

**Application with chords.** If $`H`$ has minimum degree at least three and admits a 2-factor with every ring of length at most 64, then it has a compatible cycle. Here we drop the requirement that every vertex have a link. Chords may exhaust a vertex's external degree. This application uses the finite [chord calculation](check_compatible_turns.py) below.

These are sufficient conditions in the base graph for [Salehi Nowbandegani, Esfandiari, Shirdareh Haghighi and Bibak, Conjecture 8](https://arxiv.org/abs/1109.5398). They yield the power-of-two conclusion for the corresponding triangle expansions of cubic bases, for arbitrarily many triangles. The [original question, item 3](https://revistas.usp.br/resenhasimeusp/en/article/download/74798/78366) also covers graphs unrelated to such expansions.

## Choosing turns

Count a path inside a ring by its number of vertices, thereby charging one edge for its outgoing link. Given the entry, allow either exit at cyclic distance $`d`$ below. The two available counts for either exit are $`a=d+1`$ and $`b=m-d+1`$. Their difference is $`q=m-2d`$.

* For 5 take $`d=1`$, so $`(s,a,b,q)=(8,2,5,3)`$.
* For 10 take $`d=2`$, so $`(s,a,b,q)=(16,3,9,6)`$.
* Otherwise take $`q`$ to be the unique one of $`\lfloor s/3\rfloor,\lceil s/3\rceil`$ with the parity of $`m`$, and $`d=(m-q)/2`$.

There are two distinct exits. The following inequalities hold.

```math
s-2\le 3q\le s+2,\qquad a\le s/2+1,\qquad a\le2q,\qquad b\gt 2s/3-2 .
```

For the ordinary rule use $`2a=m+2-q`$ and $`2b=m+2+q`$. For example, $`a\le2q`$ follows from $`m+2\le5q`$ for $`s\ge16`$ by the displayed bounds on $`m,q`$. At scale 8 the ordinary case is just 9.

**Shift property.** For each integer $`a+1\le j\le2s`$, one of $`j,j+q`$ is compatible. For the ordinary rule $`a\gt s/3`$. An incompatible $`j`$ in this range must lie strictly between $`s/2`$ and $`2s/3`$ or strictly between $`s`$ and $`4s/3`$. Adding $`q`$ puts it in $`[2s/3,s]`$ or $`[4s/3,2s]`$ respectively, using integrality at the endpoints. For 5 the only values to repair are 5, 9, 10. For 10 they are 5, 9, 10 and 17 through 21. Addition of 3 and 6 respectively works.

## First returns

Take a path of distinct rings starting with a link. At its end choose one of the two prescribed exits, using a link there to extend if possible. If no extension is possible, choose a closing link at each exit. A *return* consists of the suffix from the ring hit by a closing link up to the last ring, closed by that link. The first turn has no prescription. All other turns, including the last, are prescribed. Even two rings suffice. Every sum of their chosen counts is a simple cycle length since different rings are disjoint. A return is *bad* if none of its sums is compatible.

Consider a bad return. For its prescribed turns use

```math
A=\sum_i a_i,\qquad Q=\sum_i q_i,\qquad M=\max_i s_i .
```

At the first ring of length $`n`$ take the smaller count $`x`$ and, for distinct ports, the larger $`y=n+2-x`$. For coincident ports take only $`x=1`$. Then

```math
L=A+x\gt2M ,
```

since otherwise the shift property at one turn of scale $`M`$ works with all other counts minimal. From $`L`$ to $`L+Q`$ we may switch the prescribed turns one by one. Each step is at most $`(M+2)/3`$. Between any two incompatible bands above $`2M`$ is a compatible interval of width at least $`4M/3`$. Hence for some power $`D\ge2M`$,

```math
D+1\le L,\qquad 3(L+Q)\lt4D,\qquad 3Q\le D-4 .
```

In particular $`A\le2Q`$ gives

```math
x=L-A\ge D+1-2(D-4)/3=(D+11)/3 .
```

This excludes coincidence and forces $`n\gt4M/3`$, since $`x\le n/2+1`$. The **starting scale strictly exceeds every prescribed scale**. The larger starting count also gives a band $`D'\ge D`$ satisfying the same inequalities with $`A+y`$ in place of $`L`$.

We shall also use the following fact at the last ring $`z`$. The two exits are separated by arcs of lengths $`q_z`$ and $`2d_z`$. If both closing links lead to the very same physical vertex, these arcs give cycles of lengths $`q_z+2,2a_z`$. For $`s_z\ge16`$ the former lies in $`[s_z/3,s_z/2]`$, and for $`s_z=8`$ the latter is 4 or 8. Thus in a graph without a compatible cycle the destinations must differ.

## Links between neighboring scales

Suppose the starting scale is $`2P`$. By the first hypothesis and strict dominance, the first and last prescribed turns have scale $`P=M`$. Since $`n\lt8P/3`$ we have $`x\lt4P/3+1`$. The bound $`x\ge(D+11)/3`$ forces $`D=2P`$. One prescribed turn would give $`A+x\lt P/2+1+4P/3+1\lt2P+1`$ since $`P\ge8`$.

The two end turns thus give $`3Q\ge 2(P-2)`$. We also have $`3Q\le2P-4`$. Equality requires exactly two prescribed turns, both with $`3q=P-2`$, and $`A+x=2P+1`$. For $`A+y`$ the band must also be $`2P`$. Indeed $`y\lt8P/3+2-x`$ and $`A+y\lt 8P/3+2+2A-(2P+1)\le 8P/3+5\lt4P`$. Hence $`y=x`$.

Both bad returns would therefore start exactly two rings back along the path, with both links hitting the antipode of the same outgoing vertex. Their destinations would coincide. This proves the first assertion.

## Three scales

Now assume that all scales are $`P,2P,4P`$. Any bad return starts at scale $`2P`$ or $`4P`$. If it starts at $`2P`$, the previous calculation still applies since all subsequent scales are strictly smaller and at least $`P`$. We consider starting scale $`4P`$ and use

```math
4P\lt n\lt16P/3,\qquad x\lt8P/3+1.
```

By $`x\ge(D+11)/3`$ we have $`D\le4P`$. Since $`A\le 2Q\le (8P-8)/3`$ and $`y\le n`$, also $`D'\le4P`$. In particular $`A+y\lt16P/3`$.

### The smaller band at a start of scale $`4P`$

If $`D=2P`$, all prescribed turns have scale $`P`$. There are one or two since $`3Q\le2P-4`$. In the two-turn case again $`3q_i=P-2`$ and $`A+x=2P+1`$. In both cases $`D'=4P`$, because $`y\ge 2P+2`$ and $`A+Q\ge b_z\gt2P/3-2`$.

Suppose two bad links close to this same starting ring. Use $`x_i,y_i`$ for the starting counts of the two closures. The two short arcs from the fixed outgoing vertex to the two contacts have lengths $`x_i-1`$. Neither contact is antipodal since $`D\ne D'`$. We use the cycle formed from the two closing links and one arc in each of the starting and last rings.

* If the short arcs are on the same side, put $`\delta=|x_1-x_2|`$. The two-turn case fixes $`x_i`$ and would repeat the destination. For one turn $`A=a_z`$. The counts give $`n-\delta=\min(x_1,x_2)+\min(y_1,y_2)-2\ge6P-2A`$. Thus $`n-\delta+2a_z`$ lies in $`[6P,8P]`$, a compatible range.
* For opposite sides the arc lengths between contacts are $`t=x_1+x_2-2`$ and $`n-t=y_1-x_2`$. With one prescribed turn take length $`t+q_z+2=x_1+x_2+q_z`$. This is at least $`4P+2-2a_z+q_z\ge3P`$. The bounds $`x_i=n+2-y_i\lt4P/3+1+a_z`$ and $`x_i+a_z+q_z\lt8P/3`$ give two strict upper bounds, $`8P/3+2+2a_z+q_z`$ and $`16P/3-2a_z-q_z`$. Their mean is $`4P+1`$. Thus our integer length lies in $`[3P,4P]`$.
* For opposite sides and two prescribed turns take length $`y_1-x_2+2a_z`$. Here $`P\equiv 2\pmod3`$ and $`q_z=(P-2)/3`$. This excludes both exceptional rules, and the ordinary rule gives $`2a_z\gt 2P/3`$. Since $`x_2+A=2P+1`$ and $`y_1+A\ge4P+1`$, our length exceeds $`8P/3`$. It is less than $`10P/3-Q-1+2a_z\le 4P`$, using $`Q=(2P-4)/3`$, $`2a_z\le P+2`$ and $`P\ge8`$.

### The larger band at a start of scale $`4P`$

Let $`D=D'=4P`$. Write $`r=\sum_i s_i/P`$ and let $`h`$ count prescribed turns. Since $`A+x\ge4P+1`$ we have $`A\gt4P/3`$. Hence $`r\ge3`$ by $`A\le rP/2+h`$ and $`h\le r`$. Also

```math
r(P-2)\le rP-2h\le3Q\le4P-4 ,
```

so $`r\le4`$ since $`P\ge8`$.

Again suppose both bad closures are to this ring. Let $`\delta`$ be the smaller arc length between their distinct contacts. Each lies at distance at least $`4P-A`$ from the outgoing vertex, so

```math
1\le\delta\le n-8P+2A .
```

If $`A-a_z\le4P/3`$, then $`n-\delta+2a_z\ge16P/3`$, and this length is below $`8P`$ since $`2a_z\le2P+2`$. This works whenever $`r=3`$ or $`s_z=2P`$, since then $`A-a_z\le P+2`$.

In the remaining case $`r=4`$ and $`s_z=P`$. The two starting counts at each contact differ by less than $`4P/3-Q-1`$, by their common band. Hence both contacts lie within half that distance of the antipode, and

```math
1\le\delta\lt 4P/3-Q-1\le5/3 .
```

Thus $`\delta=1`$. This requires $`3Q\le4P-7`$. For $`P=8`$ the four scale units give $`Q\ge10`$ since a turn at scale 8 costs at least 3 in $`Q`$ and one at scale 16 at least 5. For $`P=16`$ we get $`Q\ge20`$ by the respective minima 5 and 10. Both contradict the requirement. For $`P\ge32`$ the other arc at the last ring gives length $`q_z+3\in[P/3,P/2]`$.

### Distinct starting rings

If both links give bad returns with different starts, strict dominance forces the earlier start to have scale $`4P`$ and the later one scale $`2P`$. The later return requires exactly two prescribed turns of scale $`P`$ with $`3q_i=P-2`$ and has an antipodal contact. In particular $`P\equiv2\pmod3`$ and the later ring is even. When it occurs as a prescribed turn in the earlier return, its $`q`$ is even. Thus $`3q\ge 2P+2`$ since the lower possible value $`(2P-1)/3`$ of $`q`$ is odd. This gives $`3Q\ge2(P-2)+2P+2\gt4P-4`$, a contradiction.

If both links return to the same starting ring, both share $`A,Q`$ and must use the same smaller-count band $`D`$. Indeed $`D=2P`$ would give at most two turns of scale $`P`$ and $`A\le P+2`$, whereas $`D=4P`$ requires $`A\gt4P/3`$. All possibilities have now been excluded. A finite graph cannot permit indefinite extensions, proving the theorem.

## Handling chords on rings of length at most 64

The incompatible possibilities now have scales $`8,16,32`$ and lengths at most 42. Work in the subgraph on the vertices of a single ring, with all its chords. An exit with no incident chord has a link by the minimum degree assumption.

Given an entry, call a distinct exit *strong* if the set $`S`$ of available internal counts between these vertices, with $`a=\min S`$, satisfies

```math
2\max S\ge 3a,\qquad
\text{for each }1\le k\le64-a\text{ some }k+j,\ j\in S,\text{ is compatible}.
```

Any bad return containing a prescribed strong turn is impossible. Use this set of counts there, with $`q=\max S-a`$. For the other turns retain their chosen sets, using the same convention for any other strong turns. Again $`A\le2Q`$. A minimal count $`L\le64`$ would be repaired by the strong turn alone. Otherwise all increments are at most 41, smaller than the spacing between incompatible bands beyond 64. The band inequalities hold with $`D\ge64`$, giving $`x\ge(D+11)/3\ge25`$ in a ring where $`x\le22`$. A strong turn used internally on the path but lying at the start of a return is just an ordinary uncontrolled start, where we may ignore all chords.

The finite claim needed is that, for every entry in every such ring without a compatible internal cycle, **either both prescribed exits are chord-free at their vertices or a strong exit has no incident chord**. This also guarantees an initial link, since we may test any vertex as an entry.

The [checker](check_compatible_turns.py) implements the following exhaustive recurrence. Rotate the entry to 0. Begin with no known chords and let $`F`$ be the chords revealed so far.

1. For each possible exit enumerate internal paths by appending every unused neighbor in the ring plus $`F`$, starting at 0. Record the number of visited vertices whenever the exit is reached. If an exit with no revealed incident chord is strong, select the first such exit in numerical order. Otherwise select the two prescribed exits and require neither to have a revealed incident chord.
2. The selected turn or turns remain available after adding chords if no selected exit is touched. Their recorded paths persist. For a strong turn new paths can lower the minimum, but the old subset of counts still suffices.
3. For every not-yet-revealed chord touching a selected exit, either discard it because it creates a compatible cycle with the known edges, or recurse after revealing it. The cycle test takes the counts on simple paths between the candidate ends before adding the chord. Each equals the resulting cycle length after closing that path. The search may discard candidates already failing on the bare ring. There is no assumption that chords form a matching.

Every possible failure would follow one of these strictly increasing branches until all its chords had been revealed. Here are the distinct states visited, counting the empty state per length.

| Length | 5 | 9 | 10 | 17 | 18 | 19 | 20 | 21 | 33 | 34 | 35 | 36 | 37 | 38 | 39 | 40 | 41 | 42 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| States | 1 | 1 | 1 | 5 | 3 | 1 | 5 | 5 | 3 | 4 | 6 | 19 | 15 | 14 | 19 | 14 | 9 | 14 |

There are 139 states. Choose a strong exit whenever that alternative is used. A return through it already succeeds. If the path stalls with the ordinary two exits, either a return uses an internal strong turn or the previous three-scale proof applies verbatim. This proves the application. The checker runs with standard Python and assertions enabled. It also samples the ordinary turn inequalities through 1024, whose general proof is above.

## Sources, comparison and limits

The target in the base is the one in [Conjecture 8](https://arxiv.org/abs/1109.5398), also called compatible in [Yuta110972, 15 November 2026](https://doi.org/10.5281/zenodo.24267487), which proves the assertion for cubic graphs of order below 2182 by controlling short cycles and breadth-first layers. [Gülebay, 4 December](https://doi.org/10.5281/zenodo.24839927) uses a minimum cycle above a power to treat long circumferences. See also [EvanDashRust on half-order circumference](https://github.com/EvanDashRust/Conjecture-Killers/blob/9395a3784e28031f6006cfc873461f359f6784d5/Research/Erdos64/work/structural/2026-11-28_half_circumference.md) and [eg10's compatible-cycle packing result](https://github.com/1337isnot1337/solved-conjectures/pull/2000).

The turn method builds on [Weiqi Jiang §2](https://doi.org/10.5281/zenodo.24088400) for dyadics in a pentagon factor and [our mixed factor note](MIXED-TRIANGLE-PENTAGON-FACTOR.md). [EvanDashRust on eliminating a second scale](https://github.com/EvanDashRust/Conjecture-Killers/blob/9395a3784e28031f6006cfc873461f359f6784d5/Research/Erdos64/work/shore_push/CorridorElimination.md) uses even secondary rings and private paths under further incidence and girth hypotheses. The argument here uses the larger target set from triangle expansion, placing the **difference** of arc lengths at one third of a dyadic scale. This forces the strict inequality of scales on a failed return.

The order and the number of rings are unrestricted. A general cubic graph need not have a 2-factor, and neither suitable ring sizes nor link availability on large rings have been established in general. For widely separated scales even the two local returns can both miss. For example, take a 5-cycle with entry 0 and exits 1 and 4 linked respectively from 0 and to 30 and 35 on a 66-cycle. Each of the three pairs of links fails to give a compatible cycle, using either arc at each end. This is only a local obstruction to the argument. Most vertices there still need links. No conclusion about unrestricted Erdős–Gyárfás follows from this obstruction.
