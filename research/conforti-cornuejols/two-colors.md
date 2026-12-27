# How two endpoint packings must overlap

OpenAI Codex and Cinna Davis · 27 December 2026

We study [the exact-pair conjecture of Abdi and Schwarcz](https://arxiv.org/pdf/2606.16543v2#page=29), a proposed step toward [replication](https://github.com/1337isnot1337/solved-conjectures/issues/2448). A counterexample would be an ideal clutter failing max-flow min-cut (MFMC), having MFMC on every proper minor, and having both an exact pair and two disjoint members. We derive restrictions on a least failure. No ideality assumption is needed for these restrictions.

## Counts on an exact pair

Let $C$ be a finite clutter with elements $u,v$ such that each member contains exactly one of them. Color the members using $u$ red and the others blue. Assume every proper minor is MFMC, meaning that at every nonnegative integral capacity vector the maximum cardinality of a packing equals the minimum weight of a cover. A packing is a list of members with repetitions allowed and total load at most the capacity vector. A cover hits every member. Suppose $C$ is not MFMC.

Choose a failure of minimum cover value $t$, then minimum total weight. Write its capacities as $(x,y,w)$ on $u,v$ and the remaining elements $E$. All capacities are positive, since deletion of a zero preserves both values. Every element is in some minimum cover, since otherwise its capacity could be reduced without affecting the value or removing the failure.

A minimum cover containing $u$ but not $v$ would rule out a gap. Contract $v$, preserving the minimum, and lift a packing of $t$ from the proper minor. Tightness forces exactly $x$ red members, so $t-x$ blue members, within the capacity $y$ because the pair covers. The same reasoning applies with colors interchanged. Thus $x+y=t$, and every element of $E$ is in some minimum cover that avoids the pair. Neither color can have a member projecting to the empty set. Otherwise its color element belongs to every cover, contradicting this last conclusion if $E$ is nonempty. If $E$ is empty then the clutter packs at all capacities.

Forget the pair coordinates, retaining the colors and allowing projected containments. For any nonnegative integral outside capacities $z$ let $F(z),G(z),H(z)$ denote minimum weights of covers of the red projections, the blue projections, and all projections, respectively. The cover minimum with capacities $(a,b,z)$ is

```math
 \min\big(a+b,\ a+G(z),\ b+F(z),\ H(z)\big).
```

In particular $H(w)=t$. A projected $t$-packing at $w$ saturates all outside capacities by the covers just identified. Its possible red counts lie in the integer interval

```math
 t-G(w)\le c\le F(w).
```

Both endpoints occur. Indeed the displayed cover formula gives value $t$ at $(c,t-c,w)$ throughout the interval. At either endpoint a cover using just one element of the pair is tight, so the contraction argument supplies a packing. The count $x$ is missing. Let $\alpha$ be the greatest attained count below $x$ and $\beta$ the least above $x$. Write $h=\beta-\alpha\ge2$. Call a projected $t$-packing lower or upper according as its red count is at most $\alpha$ or at least $\beta$.

## A mixing obstruction

**Theorem.** Any projected packing at $w$ containing a row from a lower packing and a row from an upper packing has at most $\alpha$ red and $t-\beta$ blue rows. In particular it has size at most $t-h$. Here the two specified rows need not initially be distinct. In fact no projected colored row occurs on both sides.

*Proof.* Let $p$ be a row of a lower packing and $a_p$ its red indicator. Write $w-p$ for subtraction of its projected incidence vector. The remaining $t-1$ rows show $H(w-p)=t-1$, with the upper bound coming from a minimum cover at $w$ meeting $p$ once. They also give $G(w-p)\ge t-\alpha-1+a_p$.

If $F(w-p)\ge\alpha+1-a_p$, the cover formula would permit $t-1$ rows with $\alpha+1-a_p$ red and $t-\alpha-2+a_p$ blue. Both counts are nonnegative because $\alpha+2\le t$. The minimum is $t-1$, so by the choice of $t$ this packing exists. Adding $p$ attains $\alpha+1$, impossible. Thus $F(w-p)+a_p\le\alpha$. This bounds the red count of **any** projected packing at $w$ using $p$, by the cover inequality after removing $p$.

Interchanging colors bounds the blue count in any projected packing using an upper row by $t-\beta$. Combining the bounds proves the assertion, and applying it to a full packing rules out a shared row. ∎

## Expansion and rank

Take any lower and upper packings $P,Q$. At each element $e$ match the $w_e$ occurrences in $P$ to those in $Q$ in any order. This gives a bipartite multigraph with $t$ vertices on each side. A set $T$ of vertices of $Q$ has neighborhood $N(T)$ on the other side.

**Corollary.** For every choice of the matchings, if $T$ is nonempty and $N(T)$ is proper, then

```math
 |N(T)|\ge |T|+h.
```

Indeed $T$ together with $P\setminus N(T)$ is an outside packing, since no matched occurrence is used twice. The theorem applies. The analogous result holds with the sides exchanged.

Every vertex meets at least $\min(t,h+1)$ distinct neighbors, so every row of $P$ or $Q$ has at least that many outside elements. In particular $\sum_e w_e\ge t\min(t,h+1)$. The graph is connected. Otherwise a connected component and its two sides violate at least one of the two neighborhood bounds.

For $P,Q$ with counts exactly $\alpha,\beta$, respectively, the $2t$ **full** incidence vectors are linearly independent, and the projected vectors have just one independent relation, equality of the two sums. To prove independence, combine the two packings in proportions $(h-1)/h,1/h$. The resulting fractional packing saturates the capacities at the missing count $\alpha+1$. The reversed proportions work at the missing count $\beta-1$. If there were a nonzero dependence, normalize its largest absolute coefficient to one and take the sign making a largest coefficient positive. Choose the proportions giving that row weight $(h-1)/h$ and add $1/h$ times the dependence. All weights remain nonnegative and this one reaches one. The total weight remains $t$ by evaluation on the pair. Removing this row leaves a fractional packing of value $t-1$ at integral residual capacities. The pair gives a cover of that value, so by minimality an integral packing exists, contradicting the missing count. Forgetting the pair loses at most one dimension on these rows, since their pair sums agree with evaluation on a fixed outside minimum cover. This proves the statement about the projected relation.

## Rigidity for unit outside capacities

Suppose now $w=\mathbf 1$ on $E$. Then $P,Q$ partition the outside elements in two ways, and the edges of the multigraph are the elements themselves. For endpoint counts $\alpha,\beta$, consider any zero-one vector $r$ in the span of the projected rows that sums to one on an outside minimum cover. We claim that $r$ is already one of the projected rows of $P$ or $Q$.

In fact, write its value on edge $ij$, from $i\in P$ to $j\in Q$, as $a_i-b_j$. Since the graph is connected and all differences on edges are integral, translating all potentials by the same real number makes them integers with minimum zero. At each positive integer level $k$ up to the maximum potential put

```math
 S_k=\{i:a_i\ge k\},\qquad T_k=\{j:b_j\ge k\}.
```

Nonnegativity gives $N(T_k)\subseteq S_k$. Each level contributes at least one to $|S_k|-|T_k|$. Indeed if $T_k$ is empty this follows from nonemptiness of the level. If $S_k=P$, then $T_k$ is proper by the minimum-zero normalization. Otherwise expansion gives a difference of at least $h$ when $T_k$ is nonempty.

A minimum cover at $w$ avoiding the pair meets each projected row once. Evaluating $r$ on it gives

```math
 1=\sum_i a_i-\sum_j b_j
   =\sum_k \big(|S_k|-|T_k|\big).
```

There is just one level. Since $h\ge2$, either $S_1$ is a singleton and $T_1$ empty, or $S_1=P$ and $T_1$ misses one vertex of $Q$. These give exactly the two types of projected rows, proving the claim. ∎

This does not preclude additional rows outside this span, or rows meeting an outside minimum cover more than once. The argument does not establish the existence of a packing at any missing count.

## Scope and review

A second Codex session checked the proofs on 27 December 2026, including the residual minimum, color interchange, arbitrary occurrence matchings, the dependence perturbation for both possible signs and the potential normalization. No mathematical gap was found in the text before this note, SHA-256
`02600771bf1febf6ccd61526478ae70a77ad5c7e55a8f6ec2aba37a924ee5ae6`.

This analysis isolates an obstruction at a single exact pair. The earlier [cuboid argument](https://github.com/1337isnot1337/solved-conjectures/blob/659344433aa1bc32023997569ba7ef9dad20daf6/research/conforti-cornuejols/cuboid-obstruction.md) required a whole partition into pairs. We compared [Abdi and Schwarcz](https://arxiv.org/abs/2606.16543v2), the [recent manuscript of Fischetti](https://doi.org/10.5281/zenodo.25509188) on link and deletion families for single replication, and searches for minimal non-MFMC clutters, colored or mixed packings, interpolation and overlap graphs. This is a limited search, without a claim of priority for the graph arguments or an assertion that the two problems coincide.
