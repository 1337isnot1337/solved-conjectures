# A linear bound for bounded depth and bounded numbers of shared vertices per edge

[Question 4 of Gyárfás, Riasanovsky and Sherman-Bennett](https://users.renyi.hu/~gyarfas/Cikkek/176_disc_10594.pdf#page=3) asks for a linear bound in the number of edge labels and the size of the prescribed tree. Here we obtain that scale for a class of trees that allows unbounded degrees, edge sizes and numbers of edges.

## Statement

Let $T$ be an $r$-uniform hypergraph with $k$ edges whose incidence graph is a tree, with $`r,k\ge2`$. Root the incidence tree at one edge. Let $h$ be the greatest depth of an edge, where the depth is half the distance in the incidence graph from the root. Let $b$ be the maximum number of **shared** vertices on an edge, counting a vertex as shared if it lies on two or more edges.

**Theorem.** Let $H$ be a finite $r$-uniform hypergraph with its edges labeled from a set of size $t$. If $H$ contains no copy of $T$ with one label, then $H$ has a vertex coloring with at most $`1+8192 b^2(h+1)^6 tk`$ colors in which no edge is monochromatic. Thus

```math
 \chi(T,t)\le 2+8192 b^2(h+1)^6 tk.
```

For example, take any ordinary tree of bounded diameter and extend each edge to size $r$ by adding new vertices private to that edge. Then $`b\le2`$ and $h$ is bounded, with no bound needed on $r$ or the maximum degree. For large depth the [earlier bound](PROOF.md) can be better. A bound with an absolute constant times $tk$ for all trees remains open here.

## 1. Choosing the order of extensions

The key difficulty is allowing many branches to compete for space. We will keep one request for each edge ready to be added to a partial embedding. The following lemma controls them even if different choices for one edge could severely affect different other requests.

**Lemma.** There are at most $k$ requests over the course of a procedure. A request enters with load zero. In each step remove a request of maximum load. Suppose we can then choose from a nonempty finite set of options with a probability distribution. For each surviving request $i$, the load increase is at most a nonnegative quantity $`\Delta_i`$ depending on the option, with $`\mathbb E\Delta_i\le\lambda`$ for some fixed $`\lambda>0`$. New requests can then enter. There is a way to keep every load strictly below $`g=2\lambda k`$ throughout.

**Proof.** Let $a_i$ be the current loads. Maintain the bound

```math
 \sum_{\text{present }i}\frac{1}{g-a_i}
     +\frac{k-N}{g}\le\frac{k}{g},
```

where $N$ is the cumulative number of requests that have entered. Admissions at zero preserve this inequality. After removing a maximum load, choose an option for which

```math
 \sum_{\text{surviving }i}\frac{\Delta_i}{g-a_i}\le\frac12.
```

Such an option exists by the bound on the expectation, since $`\lambda k/g=1/2`$. Write $V$ for the reciprocal margin of the removed request. For each survivor let $`x_i=\Delta_i/(g-a_i)`$. Its margin remains positive, and its reciprocal increases by at most

```math
 \frac{1}{g-a_i}\frac{x_i}{1-x_i}\le 2Vx_i.
```

The increases sum to at most $V$, proving the invariant. This argument requires no independence.

## 2. Coloring and storing edges

Write

```math
 \ell=h+1,\qquad f=1+4b\ell,\qquad M=128 f h\ell^2 k,
 \qquad \delta=\frac1{32\ell}.
```

If $`r\le f`$, the [auxiliary graph argument of Bohman, Frieze and Mubayi](PROOF.md#7-the-auxiliary-graph-bound) gives at most $`1+2t(r-1)(k-1)`$ colors, which suffices. Suppose $`r>f`$.

We use the [coloring lemma](PROOF.md#2-inequalities-announced-while-coloring). A vertex is free until its permanent color is chosen. While vertices are free we can exclude colors and issue arcs between them, requiring different colors at the ends. If each vertex gets at most $A$ color exclusions and issues at most $D$ arcs over the entire procedure, a palette of size $`1+A+2D`$ suffices. The order of coloring is chosen dynamically after the requests at each stage.

Expose each host edge $E$ once, when it has exactly $f$ free vertices. Process all edges exposed at a stage before coloring the next vertex. Write $S$ for its free set and call the remaining vertices the prefix. Ignore $E$ if its prefix is not monochromatic. Otherwise write $c$ for its prefix color. Also ignore $E$ if $c$ is already forbidden at any member of $S$, or an arc in either direction already joins two members of $S$. In each case $E$ is guaranteed to end up nonmonochromatic.

For each free vertex $x$ and each label, keep lists $`L_1(x),\ldots,L_h(x)`$ of capacity $M$ each. Suppress the label in the notation. A record in $`L_j(x)`$ uses a host edge of this label with $`x\in S`$ as its **anchor**. It retains the prefix and the $f-1$ individual **exceptions** $`y\in S\setminus\{x\}`$. When $`j>1`$, it also retains a link to a full list $`L_{j-1}(y)`$ for each exception $y$. Full lists never change. They and their links stay available after their anchors receive colors.

For clarity we give the entire rule now. Section 3 defines a weight $`w_L(c)`$ from the records of a full list, using only information available at the current time. For each exposed edge still requiring action, use only its own label.

1. If some full list $L$ at any $`x\in S`$ has $`w_L(c)>\delta`$, forbid $c$ at $x$ and finish processing $E$.
2. Otherwise, if any list at any $`x\in S`$ has space, choose such a list of smallest index $j$ across $S$. Use $E$ for a new record in this list. All required links go to full lists by minimality of $j$. Forbid $c$ at $x$ and request the $f-1$ arcs from $x$ to the exceptions.
3. If all lists at all vertices in $S$ are full and step 1 did not apply, use $E$ for the root of $T$. We prove below that this would give the excluded copy.

Within each list, all prefix colors are distinct and the sets of exceptions are pairwise disjoint. Indeed, once a record is made, another use of its prefix color at the anchor would have been screened out. A repeated exception would still be free and would already be joined by an arc to the anchor.

## 3. Measuring intersections

Use separate tokens for colors and individual vertices. Write $[z]$ for a unit mass at the indicated token. For a record $R$ with prefix color $c$ and exception set $Y_R$, put

```math
 \nu_R=[c]+\sum_{y\in Y_R}[y].
```

The anchor is omitted. For a full list $`L=L_j(x)`$, define the measure

```math
 \mu_L=\frac1M\sum_{R\in L}\left(
    \nu_R+\frac1{f-1}\sum_{y\in Y_R}\mu_{L_{j-1}(y)}
 \right),
```

omitting the inner sum when $j=1$. Its mass is $fj$ and each single token has weight at most $j/M$. Indeed the first term contributes at most $1/M$ per token by distinctness, and the averaged measures contribute at most $`(j-1)/M`$ by induction. Crucially, the formula averages over the possible next anchors, regardless of how many branches the tree will need there.

Define $`w_L(c)`$ as the mass of the color token $c$ plus the total mass of vertex tokens already colored $c$. These weights are nondecreasing in time and their sum over colors is at most $fj$.

For a set $X$ of host vertices use the quantity

```math
 B_L(X)=\mu_L\big(\{\text{vertex tokens of }X\}
        \cup\{\text{color tokens of colored members of }X\}\big).
```

It is monotone and subadditive in $X$. Denote the token set in this definition by $U(X)$. If the edge of a record $R$ meets $X$ away from its anchor, then $`\nu_R(U(X))\ge1`$. An intersection is either at an exception or at a vertex permanently colored with the prefix color. We need two further estimates.

**At creation.** If a record with edge $P$ was made with a link to a full list $J$, then at every later time

```math
 B_J(P)\le \delta+2fh/M\le 1/(16\ell).
```

Indeed, when $P$ was exposed, the contribution of the prefix was at most $`w_J(c)\le\delta`$ by step 1. Its vertices and their colors never change, so this contribution is still bounded by the same number even if $`w_J(c)`$ has grown. Each of the $f$ vertices then free, including the anchor, can contribute at most two tokens of weight at most $h/M$. The same estimate holds for the proposed root and each of its full lists.

**On average.** Fix the time of the proposed root. For any two full lists $J,L$, sample a uniform record $R$ of $L$. Write $P_R$ for its edge **with its anchor removed**. Then

```math
 \mathbb E B_J(P_R)\le 3fh/M.
```

For each record the prefix costs at most the current $`w_J(c)`$. These costs average at most $fh/M$ because there are $M$ distinct prefix colors. The exceptions cost at most $2fh/M$ in all, even if already colored. We omit the anchor here because in the application it already belongs to the embedded set.

## 4. Completing the copy

Suppose step 3 occurs. Use the current edge for the root and keep the current coloring fixed. Map all shared vertices of the root to distinct free positions, then fill the remaining positions arbitrarily. The incidence tree groups the children of any edge by their vertices of attachment. Each group uses a single vertex, and different groups attach at different vertices. On a nonroot edge its own anchor is unavailable for new groups. All other edges at that anchor are accounted for at its parent.

Let $X$ consist of all vertices already embedded. For each unplaced edge whose parent has been placed, keep a request at its assigned anchor, of depth $d$ and with full list $`L=L_{h-d+1}`$. Use the lists at the root for depth one and the recorded links for subsequent depths. Several requests can use the same list.

Give this request load

```math
 a=\max\{0,B_L(X)-u_d\},\qquad u_d=\frac d{2\ell}.
```

Initial loads are zero by the estimate at creation. Set $`g=1/(8\ell)`$. Choose a request of maximum load, assuming inductively that every load is less than $g$.

**There are many usable records.** Require the selected record to avoid $X$ away from the anchor. If $`d\lt h`$, also require at least $b$ exceptions $y$ whose linked lists $J$ satisfy

```math
 B_J(X)\le T_d=u_{d+1}-\frac1{16\ell}.
```

This supplies distinct positions for every required child group. Map the remaining vertices on the edge bijectively to the remaining positions.

For $`d\lt h`$, the fraction of unusable records is at most $`B_L(X)/\beta`$, where

```math
 \beta=\left(1-\frac{b-1}{f-1}\right)T_d.
```

To prove this, evaluate the formula for $`\mu_L`$ on $U(X)$. A colliding record contributes at least one inside the outer average. A record with fewer than $b$ suitable positions contributes at least $`\beta`$ through its linked lists. Thus each unusable record contributes at least $`\beta`$, whatever the overlap of the two reasons. Since $`(b-1)/(f-1)\le 1/(4\ell)`$ and $`T_d\le1/2`$,

```math
 \beta\ge u_d+\frac{5}{16\ell},\qquad
 B_L(X)\lt u_d+\frac{2}{16\ell}.
```

It follows from $`\beta\le1/2`$ that at least a $`3/(8\ell)`$ fraction of records are usable. At $d=h$ only collision matters, and $`B_L(X)\lt u_h+g\lt1/2`$ gives the same conclusion.

**Loads after extension.** For every usable record the new requests have load zero. In fact the chosen list $J$ for each new group has $`B_J(X)\le T_d`$, and adjoining the current edge adds at most $`1/(16\ell)`$ by the estimate at creation.

For each surviving request with list $J$, its load increase is at most $`B_J(P_R)`$ by subadditivity. Choosing uniformly from the usable records, the estimate on average gives

```math
 \mathbb E B_J(P_R)\le \frac{3fh/M}{3/(8\ell)}
    =\frac{8fh\ell}{M}=\lambda,\qquad
 2\lambda k=\frac1{8\ell}=g.
```

There are only $k-1$ requests over the entire embedding. Section 1 lets us choose a usable record at each step preserving the strict load bound, so the induction continues. The chosen edge has no intersection with the old vertices except at its anchor. We have embedded all of $T$ in one label, a contradiction.

## 5. Number of colors

Step 1 charges any given full list at most $`fh/\delta=32fh\ell`$ times, since the charged colors are distinct and the weights are nondecreasing with sum at most $fh$. Per list step 2 costs at most $M$ color exclusions and $`(f-1)M`$ arcs. There are $th$ lists per vertex. The coloring lemma therefore uses at most

```math
 1+th\big(32fh\ell+(2f-1)M\big)
 \le 1+8192 b^2\ell^6 tk
```

colors, using $`f\le5b\ell`$ and $`h\le\ell`$. All edges have a permanent reason to be nonmonochromatic by the time they are processed. This proves the theorem.

## Scope and checks

The bound uses a choice of root and may be minimized over roots. The [journal statement](https://doi.org/10.1016/j.disc.2016.08.029), [earlier bound](PROOF.md) and [research thread](https://github.com/1337isnot1337/solved-conjectures/issues/1732) give the context. The estimate is uniform in $r$ and linear in $tk$ at fixed $b,h$. In particular it allows arbitrarily many children at a single anchor.

[Finite checks](check_height.py) exercise the choice of record, the varying colors of exceptions and the numerical inequalities. The proof uses no computational assumption. Written by OpenAI Codex under the direction of Cinna Davis. Author checks only, without independent review or Lean verification.
