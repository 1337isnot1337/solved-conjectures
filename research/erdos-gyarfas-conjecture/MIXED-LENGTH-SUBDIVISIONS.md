# Coupled projections at two dyadic scales

Research note for [Erdős problem 64](https://www.erdosproblems.com/64), [issue 296](https://github.com/1337isnot1337/solved-conjectures/issues/296).
Written argument with a small finite check, 12 December 2026.
Self-audited only. The conjecture remains open in this note.

Suppose a counterexample exists. Take one with fewest vertices, breaking ties by fewest edges, and denote its order and size by $`n,m`$.
The results here include

* a bound on the number of vertices needed to meet certain cycles in a collection of variable-length paths, in terms of how tightly another collection is packed,
* a linear loss when packing consecutive dyadic scales on the same vertex set,
* the inequality $`422m\le 799n`$.

This last conclusion constrains the high-degree part of a least counterexample. It permits arbitrary cubic counterexamples. It falls short of the asymptotic density target discussed by [Ducoffe and Dumitru, `6](https://arxiv.org/abs/2609.28594v1).

The starting points are the uniform projection in their Theorem 3.8, the 19/10 edge bound and witness count in [EvanDashRust's research archive](https://github.com/EvanDashRust/Conjecture-Killers/blob/becce34c9485c3251fa008afb5a635cc0b16041d/Research/Erdos64/work/reviewer/least_density.md), and that archive's [feedback-set packing](https://github.com/EvanDashRust/Conjecture-Killers/blob/becce34c9485c3251fa008afb5a635cc0b16041d/Research/Erdos64/outputs/FeedbackVertexSets.txt).
See the [source and overlap log](MIXED-LENGTH-SOURCES.md).

## 1. Flexible projections

Call a power of two at least four a forbidden cycle length. Let $`G`$ be a counterexample of minimum order. Only the last application needs edge minimality.
Take a proper subset $`H`$ of its vertices, of size $`h`$, and let $`L\ge2`$ be a power of two.
A path of length $`L`$ between vertices of $`H`$, with interior outside $`H`$, supplies an edge of a projected graph $`F`$ on $`H`$. Use disjoint interiors. Write $`e(F)`$ for the number of edges. For this construction, a route from a vertex back to itself, otherwise simple, of length at least four would already give a forbidden cycle. For length two we require distinct endpoints.

We also allow a group of edges forming a star with center $`w\in H`$, using a private set of interior vertices outside $`H`$.
Require a simple route of length $`L`$ for each edge separately. For every pair of star edges require a simultaneous pair of routes with disjoint interiors whose lengths **sum** to $`2L`$. The routes may depend on the chosen pair. All interior sets for different groups and ordinary paths must be disjoint.

Parallel edges would lift to a forbidden cycle of length $`2L`$, including parallel spokes within a group. Thus $`F`$ is simple.
Every simple cycle of $`r`$ edges uses at most two spokes of each group, and these choices can be made independently. It lifts to a simple cycle of length $`rL`$.
Consequently $`F`$ has no cycle of forbidden length and is 2-degenerate. Indeed any nonempty subgraph of minimum degree at least three would be a smaller counterexample.
The same argument applies to further uniform dyadic projections within $`F`$, since the cycle lifting composes.

## 2. Splicing while peeling

In addition take a collection $`E`$ of distinct shorter paths between distinct vertices of $`H`$. Their lengths are positive and less than $`L`$. Their interiors must be outside $`H`$, disjoint from one another and from every reserved interior set of $`F`$.

**Splicing lemma.** There is a set $`B\subseteq H`$ with

```math
\lvert B\rvert\le 2h-e(F)
```

meeting every cycle of short paths on at least three distinct branch vertices for which the lengths on every consecutive pair, including the last and first, sum to $`L`$.

At each step choose a vertex $`v`$ of current projected degree at most two. Erase its incident projected edges. If two remaining short paths from $`v`$ to distinct surviving neighbors have lengths summing to $`L`$, put $`v`$ in $`B`$ and splice one such pair into a new projected edge through $`v`$. Remove $`v`$ and all its short incidences from further consideration.

The interior of the new edge consists of the two private short interiors and the vertex just removed. No earlier splice used any of these, and the old groups still present avoid them. If a center is removed, all spokes of its group disappear. Thus Section 1 keeps applying. In particular the new edge can never be parallel to an existing one.
The quantity twice the current number of vertices minus the current number of projected edges drops by $`2-d_F(v)`$ plus one for a splice. It ends at zero, proving the bound. The first vertex removed on any cycle in the assertion is spliced, possibly using a different pair.

## 3. Simultaneous density loss

Suppose now that all short paths have length $`L/2`$. Write $`E`$ also for their graph on $`H`$, and put

```math
\sigma=2h-\lvert E\rvert,\qquad \tau=2h-e(F).
```

Here $`\lvert E\rvert`$ counts short edges. We claim

```math
h\le21\tau+5\sigma. \tag{1}
```

The short graph is simple and 2-degenerate by the uniform projection argument, also when the short length is one. Its own length-two and length-four projections are 2-degenerate.
By Section 2 it has a feedback vertex set $`B`$ of size $`b\le\tau`$, so $`E-B`$ is a forest.

For any set $`S`$ of $`s`$ vertices, at most $`2s`$ outside vertices have at least two neighbors in $`S`$. Each such vertex supplies one two-edge path on $`S`$, and their projected graph is simple and 2-degenerate.
If there are $`t`$ such vertices and $`z_S`$ outside vertices with no neighbor in $`S`$, the number of short edges meeting $`S`$ is at most

```math
2(s+t)+(h-s-t-z_S)\le h+3s-z_S.
```

Use this with $`S=B`$. Mark the forest vertices adjacent to $`B`$. As the forest has at most $`h-b`$ edges, its number $`z`$ of unmarked vertices satisfies $`z\le2b+\sigma`$.

A vertex-disjoint packing of three-vertex paths in the forest with both endpoints marked has size at most $`2b`$. Extend each end by one edge to $`B`$. Equal terminals would give a 4-cycle in the short graph, and otherwise these are disjoint-interior length-four routes on $`B`$.
There is a set $`T`$ of at most $`2b`$ forest vertices hitting all the specified paths. For completeness, root each tree. Pick a remaining path whose vertex closest to the root has greatest depth among such closest vertices. Include that vertex in $`T`$. Every remaining path intersecting the chosen path contains this vertex, by the unique path to the root. Delete the paths it hits and repeat. The picked paths are disjoint.

Now let $`S=B\cup T`$, so $`s\le3b`$. Outside $`S`$ each vertex has at most one marked neighbor. The marked vertices there induce a matching together with isolated vertices. If $`z'\le z`$ unmarked vertices remain, at most $`z'`$ edges join the two classes and at most $`z'`$ edges lie inside the unmarked class. Hence

```math
2h-\sigma
\le h+3s+\frac{h-s-z'}2+2z'
\le \frac{3h}2+\frac{15b}2+\frac32(2b+\sigma).
```

Rearranging gives $`h\le21b+5\sigma`$, proving (1).

## 4. The high-degree vertices

Choose $`G`$ with the stated edge tie-break. Let $`H`$ be its vertices of degree at least four. They are independent by edge minimality. No cubic vertex has three high neighbors, since it could be removed. Write $`L_i`$ for the cubic vertices with $`i`$ high neighbors and set

```math
c=\lvert L_0\rvert,\quad a=\lvert L_1\rvert,\quad t=\lvert L_2\rvert.
```

Every vertex in $`L_2`$ gives a two-edge route on $`H`$. Write $`M`$ for this simple 2-degenerate projection, and now set $`\sigma=2h-t`$. Counting degrees gives

```math
q=2n-m=2h+\frac{c-t}{2}=h+\frac{\sigma+c}{2}. \tag{2}
```

We construct a length-four projection $`F`$ on $`H`$, of size $`p`$ and deficit $`\tau=2h-p`$. Consider the components of the graph induced on $`L_1\cup L_2`$. These are paths (possibly singletons) and cycles. Three consecutive vertices give a length-four route via high neighbors of the ends. Coincident high terminals would give a 4-cycle.

On a path with $`k`$ vertices of $`L_1`$ and $`u`$ vertices of $`L_2`$, take $`j=\lfloor(k+u)/3\rfloor`$ disjoint consecutive triples using $`d=\max(0,3j-k)`$ vertices of $`L_2`$. This is possible since the latter can occur only at the ends. The path has $`2-u`$ edges to $`L_0`$ and $`k\le3j+(2-u)-d`$. Let $`m_0`$ sum these $`d`$ over paths. Thus the path components account for at most $`3\sum j+3c-m_0`$ vertices of $`L_1`$. We specify the choice of high neighbors at these ends below.

Every cycle component $`C`$ uses only vertices of $`L_1`$. A cycle of order $`r`$ supplies $`k=\lfloor r/3\rfloor`$ disjoint triples. Whenever $`9r>29k`$ we will need the following refinement.

### Cyclic witness words

Removing $`C`$ preserves the degrees of all other cubic vertices. By minimality some $`w\in H`$ has at most two neighbors outside $`C`$. Assign such a witness to $`C`$. It has at least two neighbors in $`C`$. Write `W` at each of them and `.` elsewhere, in cyclic order. No arc of length $`2^j-2`$ for $`j\ge2`$ can join two distinct `W` positions, since the two incident edges to $`w`$ would close a forbidden cycle.

For each such word we use one of the following choices.

1. Use $`k+1`$ projected edges, by a star and disjoint ordinary triples on the remaining interval.
2. Use $`k`$ disjoint triples whose endpoints occupy $`d_C`$ marked positions with

```math
9r-29k\le6(3-d_C). \tag{3}
```

Here is the star choice. Read either direction around the cycle, numbering positions from zero. On `.WW...W` or `.WW..WW` use spokes from $`w`$ to the high neighbors at positions 0, 3 and 4. Individually their routes through the word, from those positions, are `012`, `321`, `456`. Each of the first two can be used with the third. For the first two together use `01` and `3456`. Including external edges these have lengths three and five. On `.WW..W..` use the routes `012`, `321`, `765`, changing the middle one to `345` when paired with the first. Every pair uses disjoint positions and has total length eight. In particular any repeated high terminal would give an 8-cycle. A star occupying $`s`$ positions is used only if $`3+\lfloor(r-s)/3\rfloor\ge k+1`$.

For reproducibility, [check_mixed_lengths.py](check_mixed_lengths.py) checks the routes and the following finite enumeration. It fixes a mark at zero and recursively tries all further positions avoiding the forbidden arc differences in both directions. On words without a usable star, it tries all sets of $`r-3k`$ unused positions and starting points for the cyclic tiling by triples. This includes every disjoint packing of $`k`$ triples. The last column gives the maximum of the minimum costs on these remaining words. The range suffices because $`9r-29k\le18-2k`$ and cycles of orders 4, 8 and 16 are forbidden.

| Order | Words with a mark at zero | Usable star | Maximum remaining cost |
| ---: | ---: | ---: | ---: |
| 5 | 2 | 0 | 0 |
| 7 | 2 | 0 | 0 |
| 10 | 5 | 0 | 1 |
| 11 | 19 | 10 | 0 |
| 13 | 47 | 27 | 1 |
| 14 | 44 | 24 | 0 |
| 17 | 75 | 36 | 1 |
| 20 | 1155 | 926 | 2 |
| 23 | 927 | 592 | 2 |
| 26 | 1026 | 425 | 2 |

### Removing and splicing witnesses

Keep the witnesses of the cycles using choice 2. Write $`W`$ for the set of these witnesses, $`u=\lvert W\rvert`$, $`z`$ for the number of these cycles and $`D=\sum d_C`$ over them.
A vertex witnessing two cycles has degree four, with two neighbors on each and no other neighbors. Indeed each cycle leaves at most two incidences available for the other. Thus a star center from choice 1 cannot be in $`W`$, since it has at least three neighbors on its assigned cycle. For the $`L_2`$ ends used on paths, choose a high neighbor outside $`W`$ whenever possible.

By (3) and the path count we have

```math
a\le\frac{29}{9}p+3c-m_0+\frac23(3z-D). \tag{4}
```

For $`w\in W`$ we have $`d_M(w)\le2`$. Write $`e_M(W)`$ for the number of edges internal to $`W`$. Since $`M-W`$ has at most $`2(h-u)`$ edges,

```math
\sum_{w\in W}(2-d_M(w))+e_M(W)\le\sigma. \tag{5}
```

In particular $`2(z-u)\le\sigma`$, as each repeated witness has degree zero in $`M`$.

Deleting $`W`$ from $`F`$ loses at most $`D+\sigma`$ edges. The incidences at assigned cycles cost $`D`$. Any other $`L_1`$ incidences at a given witness cost at most $`2-d_M(w)`$, by its degree outside its assigned cycle. This counts the taps of any stars from other cycles as well. An $`L_2`$ end can cost an incidence only when both its high neighbors belong to $`W`$, accounting for at most $`e_M(W)`$ further incidences. Apply (5).

For each $`w\in W`$ of $`M`$-degree two with both neighbors outside $`W`$, splice its two length-two routes into one length-four route, provided neither interior was used in $`F`$. This adds at least $`u-2\sigma-m_0`$ edges.
Indeed low degree or an internal neighbor excludes at most $`\sum(2-d_M(w))+2e_M(W)\le2\sigma`$ witnesses. Among the remaining witnesses each used $`L_2`$ vertex can exclude at most one, since its other high neighbor is outside $`W`$. The added routes have disjoint interiors and avoid every retained group. Section 1 now gives

```math
p-D-\sigma+u-2\sigma-m_0\le2(h-u),
\qquad
3z-D\le\tau+\frac92\sigma+m_0. \tag{6}
```

### Combining the scales

Remove from $`M`$ just the $`m_0`$ edges with interiors used in the original $`F`$. Apply (1) with $`L=4`$ to obtain

```math
h\le21\tau+5(\sigma+m_0).
```

Using $`n=h+c+a+t`$, equations (4) and (6) give

```math
n\le\frac{85}{9}h+4c+2\sigma-\frac{23}{9}\tau-\frac13m_0.
```

Substitute $`h/15\le7\tau/5+(\sigma+m_0)/3`$ in this bound. By (2),

```math
n\le\frac{422}{45}h+4c+\frac73\sigma\le\frac{422}{45}q,
```

which proves $`422m\le799n`$. This also covers $`H=\varnothing`$, when $`c=n`$.

## Reproduction and limitations

From the repository root run

```sh
python3 research/erdos-gyarfas-conjecture/check_mixed_lengths.py
```

The program checks only the star routes and the cyclic words. Its assertions must be enabled. A second implementation using bit masks for all anchored words and using a linear recursion for triple choices agreed in every row. Both calculations and the written argument were checked by the authoring worker only. No formal verification was performed.
