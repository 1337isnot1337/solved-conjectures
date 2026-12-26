# Nine starts at score 46 via rainbow five-sets

**Partial theorem for [#155](https://github.com/1337isnot1337/solved-conjectures/issues/155).** In every one-factorization of $`K_{16}`$, for any prescribed root $`z`$, at least **38 rainbow five-sets** contain $`z`$. At least **nine distinct six-sets** of ordinary vertices have no tripled colour together with $`z`$ and admit a legal split of score at most **46**.

The [previous guarantee of six](extensions.md) used Cinna Davis's [rooted profiles](rooted-starts.md) to find enough cores. Here we count [rainbow five-sets through prescribed pairs](structure.md#eight-rainbow-five-sets-through-a-prescribed-pair) and use the overlap of the demands from three pairs at once. The final count uses the existing [local extension prices](extensions.md#two-old-doubles) and a parity restriction on the most expensive deletions. Following [Krystian Boruszewski's endgame](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k15/endgame/README.md), the remaining task is to complete a start on the other nine vertices. Order 15 of [Dawkins, Nappo, Tong and Zimbizi, Conjecture 6.1](https://arxiv.org/html/2610.22142v1#S6) remains open.

## Combining the link counts

Let $`r`$ count rainbow five-sets through $`z`$ and $`N_x`$ count those also containing a specified ordinary vertex $`x`$. Thus $`\sum_x N_x=4r`$. Recall [the slot count](structure.md#rainbow-sets-with-a-vertex-excluded). On ordinary vertices the symmetric multiplicity $`w(a,b,c)`$ counts doubles on $`z,a,b,c`$, with $`\sum_c w(a,b,c)=3`$ for each distinct pair $`a,b`$. The link at $`x`$ has multiplicity $`w(x,b,c)`$ on the pair $`bc`$.

Take a rainbow four-set $`z,a,b,c`$. At each exterior point $`y`$, let $`m`$ count the marks, one for each colour repeated upon adding $`y`$. Put

```math
u=w(a,b,y),\qquad v=w(a,c,y),\qquad s=w(b,c,y).
```

Then $`m\ge u+v+s`$ because each double has a unique four-point support. Give two units for each pair of positive entries among $`u,v,s`$ and three units for each repeat within an entry, meaning each occurrence after the first. For example, two entries equal to two and one zero give eight units. The charge is at most $`3\max(m-1,0)`$. Indeed, with $`k`$ positive entries we have $`2\binom{k}{2}\le3(k-1)`$ for $`1\le k\le3`$, and repeats add just three units each.

The twelve exterior points receive twelve marks in total. Hence the total charge on this four-set is at most three times its number of unmarked points. Each unmarked point gives a rainbow five-set, counted over four choices of the deleted ordinary vertex. Thus the sum of all charges over all rooted rainbow four-sets is at most $`12r`$.

For each ordinary $`x`$ define $`P_x`$ as follows.

- In a **simple link**, delete all four-clique components and let the remainder have $`n`$ vertices and $`t`$ triangles. Set $`P_x=6(n-t)`$. There are $`3n-3t`$ two-edge paths with nonadjacent endpoints, each giving two units. Indeed a path $`b,y,c`$ in the link at $`x`$ gives the rainbow four-set $`z,x,b,c`$ and the two positive entries $`w(x,b,y),w(x,c,y)`$. Paths in different links use different pairs of entries.
- For each **nonsimple link**, set $`P_x=33`$. To justify this collectively, call a pair $`ab`$ repeated if $`w(a,b,y)\ge2`$ for some $`y`$. Then $`ay,by`$ are repeated too, so each $`x`$ whose link is nonsimple belongs to at least two repeated pairs. The number of repeated pairs is therefore at least the number of nonsimple links. Each repeated pair has at most two distinct closure points, leaving at least eleven choices of $`c`$ with $`z,a,b,c`$ rainbow. Each choice gives three units from the repeat at $`y`$. These use separate entries for different repeated pairs and are additional to the two-unit charges.

It follows that $`\sum_x P_x\le12r`$. The [pair bound](structure.md#eight-rainbow-five-sets-through-a-prescribed-pair) gives $`N_x\ge8`$ throughout and $`N_x\ge12`$ in the nonsimple case. For a simple link with $`n=10,14`$, the triangle packing there gives $`n-t\ge6`$. For $`n=6`$ the graph is either $`K_{3,3}`$, giving $`n-t=6`$, or the complement of a six-cycle. In the latter case $`n-t=4`$, and the same pair argument gives $`N_x\ge12`$ since each five-set pays for at most one of the twelve paths.

Thus either $`N_x\ge8`$ and $`P_x\ge36`$ or $`N_x\ge12`$ and $`P_x\ge24`$. Consequently

```math
24r\ \ge\ \sum_x(3N_x+P_x)\ \ge\ 15\cdot60=900,
\qquad r\ge38.
```

## From rainbow five-sets to cores

Call a six-set containing $`z`$ a core, and call it productive if it has no tripled colour and at most two doubles. A qualifying extension adds an ordinary vertex to a productive core, producing a seven-set with no tripled colour and a legal split of score at most 46. Recall that a split into triples is legal if no double consists of the root and one triple. The score is $`36+h+3j`$ with $`h`$ doubles touching the root and $`j`$ others meeting each triple twice.

A rainbow five-set $`R`$ through $`z`$ has eleven extensions to cores $`C`$, none with a triple. Write $`d(C)`$ for the number of doubles. Each of the ten colours on $`R`$ sends its three uncovered vertices to distinct exterior mates, so $`\sum_{C\supset R}d(C)=30`$. Give $`C`$ a contribution of $`\max(3-d(C),0)`$ from $`R`$. The sum is at least $`33-30=3`$, all at productive cores.

A productive core receives $`(3-d)k`$ where $`k`$ counts ordinary vertices lying on **every** double of the core. Indeed deleting any such vertex and only such a vertex leaves a rainbow five-set through the root. We show how to pass at least this amount on to qualifying extensions. Give each qualifying extension two units, with just one exception below.

1. If $`d=0`$, the core receives 15 units and has ten qualifying extensions. If $`d=1`$, the core receives at most eight and has at least four qualifying extensions, by [the one-double count](extensions.md#extending-a-five-set).
2. For $`d=2`$, every core has at least one qualifying extension by [the eleven-row table](extensions.md#two-old-doubles). This suffices if $`k\le2`$. If both doubles are ordinary, $`k\le4`$ and rows 10 and 11 give at least two qualifying extensions. If both touch the root and $`k\ge3`$, they have identical supports, which is row 1. Here $`B=8`$ and $`t=2`$ in that table, so at most four of at least six valid extensions miss the score and again two qualify.
3. In the remaining case one double touches the root, the other is ordinary, and the three ordinary vertices of the first lie among the four of the second. This is row 5, with $`k=3`$. Call this case **exceptional** and give each qualifying extension **three** units.

## How many cores can pay three units?

Fix a qualifying seven-set and let $`V`$ be its six ordinary points. Index the doubles by colour. Each root double misses a triple of $`V`$ and each ordinary double misses a pair of $`V`$. A double survives a deletion exactly when it misses the deleted point.

If deleting $`v`$ gives an exceptional core, $`v`$ lies in exactly one missed triple and exactly one missed pair. Moreover the missed pair lies inside that triple, by the nesting of the two supports. Suppose five points had exceptional deletions. Each missed triple meets those five in two or three points, and the sum of the intersection sizes is five. Hence some missed triple lies wholly in those five points. Each of its three points lies in a unique missed pair wholly within that triple. This would partition three points into pairs. Thus **at most four** deletions are exceptional.

If at most five deletions give productive cores, the seven-set receives at most $`2\cdot5+4=14`$ units. If all six do, use [the six-deletion count](extensions.md#how-many-times-can-a-start-be-counted). For $`b\ge6`$ total doubles of which $`h`$ touch the root, the sum of the six surviving counts is $`2b+h\le12`$. Thus $`h=0`$ and none is exceptional. The total received in this case is only twelve units.

The qualifying seven-sets receive at least $`3r\ge114`$ units in all. Since $`8\cdot14=112`$, at least nine distinct seven-sets qualify.

## Scope and verification

[WildStructureCount.lean](WildStructureCount.lean) checks the charge inequality, its sum on a four-set, the aggregate link bound from the stated link estimates, the eleven-extension inequality, the four-exception parity obstruction for indexed families of missed sets, the fourteen-unit bound and the final double count. The colouring interpretations and the classification into link and core types are written arguments. The earlier [local price checks](extensions.md#verification-and-scope) and [pair bound](structure.md#replay-and-scope) supply the inputs. The five-star search at score 44 is independent of this theorem.

Run the following in the repository's pinned Lean environment from the repository root.

```sh
cd lean
lake env lean -j1 ../research/wild-number-complete-graphs/WildStructureCount.lean
```

On 26 December 2026 I compared this with [the open issue](https://github.com/1337isnot1337/solved-conjectures/issues/155), [the earlier extension results](https://github.com/1337isnot1337/solved-conjectures/pull/2961), the linked paper and Boruszewski's [rainbow five-set argument](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k16/rainbow-six/five.md). The new count uses the surplus of rooted mark overlaps and the parity restriction above.
