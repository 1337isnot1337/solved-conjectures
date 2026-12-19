# One triangle can supply the separator for another

**Theorem.** For any word-representable graph on $`n\ge3`$ vertices,

```math
 R(G)\le\left\lfloor\frac{21n+23}{38}\right\rfloor .
```

The main step is a saving of one copy per pair in a family of triangles. It works even when none of the separators in the [earlier construction](triangles.md) can be matched to this family. The estimate improves the [previous linear coefficient](rate.md) by $`1/703`$. The [two-mark bound](pairs.md) is still useful at smaller orders.

## Setup and local bound

Use the [assignment and orientation](pairs.md#choosing-an-orientation) and the [triangle notation](triangles.md#setup). In particular $`A`$ is the source set, $`B`$ its complement, and $`\pi`$ a minimum assignment with the fewest cycles. Assume there is a cycle $`H`$ of density greater than half with no three consecutive sources. Its sources are partitioned into the tails $`S`$ and heads $`F`$ of its source-to-source arcs and the remaining sources $`U`$. A triangle cycle has order $`p_i,y_i,v_i`$, starting at its source. Let $`e`$ be the sum over the other light cycles, excluding triangles, of their costs minus one **per cycle**.

Take any set $`W`$ of $`w`$ triangles such that for distinct indices in the set

```math
 c(y_i,v_j)=1,\qquad c(v_i,p_j)=2 .
```

Thus the two nonsource vertices in one triangle are incomparable to both in another. Indeed $`v_j\not\prec y_i`$ by the swap argument in [fact 3](triangles.md#setup), and $`y_i\prec v_i`$. Let $`j`$ be the size of any matching from $`F_0`$ to $`W`$ along the relations $`a\prec y_i`$ of the [matching lemma](triangles.md#matching-lemma). The empty matching is allowed. We prove

```math
 R(G)\le |B|+3+|U|+e-\left\lfloor\frac{w+j}{2}\right\rfloor .
 \tag{1}
```

In particular the right side need only be at most $`\lfloor n/2\rfloor`$ to prove the conjecture for this graph.

## Assigning the separators

Keep the $`j`$ matched triangles and their usual separators $`t_a=\pi(a)`$. Order the other triangles in $`W`$ topologically for the arrows $`i\to h`$ when $`i\ne h`$ and $`p_i\prec y_h`$. These arrows are acyclic by reassigning successors around any directed cycle, as in fact 3. Write $`l=\lfloor(w-j)/2\rfloor`$. Pair each of the first $`l`$ triangles with one of the last $`l`$. If $`h`$ is the earlier and $`i`$ the later member of a pair, select $`i`$ for shortening and take **the full visit to $`y_h`$** as its separator. We have $`p_i\not\prec y_h`$.

Let $`I`$ be the set selected for shortening, including the originally matched triangles, and $`K`$ the set of earlier members of the new pairs. Thus $`|I|=j+l`$. Use the matched schedule with its set $`F`$ of sources whose moves may be delayed replaced everywhere in the triangle blocks and witness orders by

```math
 E=F\cup\{p_h:h\in K\}.
```

The reason this works is that **every** $`a\in E`$ satisfies $`c(v_i,a)=2`$ for every $`i\in I`$. For $`F`$ this is [fact 1](triangles.md#setup), and for the new sources it is precisely the second cost hypothesis on $`W`$. Also no member of $`S`$ precedes a selected mark $`y_i`$.

Here are the details of the route, using the [count vectors](tour.md) and adjusting costs only for $`S`$ as in the matched schedule. Denote the adjusted costs by $`D`$, with $`P_x=D(x,\cdot)`$ and $`M_x=2\mathbf1-D(\cdot,x)`$. A full visit means $`P_x,M_x`$ at the same level.

1. For each $`i\in I`$, take its full separator visit and then, at the next level, $`P_{p_i}`$ and the matched triangle block for $`i`$. The new transition from $`M_{y_h}`$ to $`P_{p_i}`$ costs one by $`p_i\not\prec y_h`$. The next separator may follow $`M_{v_i}`$ at a cost of one by incomparability, using fact 2 for the original separators. The block itself is
   $`P_{y_i},Q_i,\max(Q_i,M_{y_i}),M_{v_i}`$,
   where $`Q_i`$ is the maximum of $`P_{y_i}`$ and the $`M_a`$ with $`a\in A`$, $`D(v_i,a)=2`$, excluding members of $`E`$ incomparable with $`y_i`$. As in the [original block](triangles.md#matched-schedule), $`Q_i\le P_{v_i}`$.
2. For every triangle outside $`I\cup K`$ take $`P_{p_i}`$ followed by a full visit to $`y_i`$ at that same level. Include also one such pair $`P_a`$ and a full visit to $`\pi(a)`$ per nontriangle light cycle, choosing a source with successor in $`B`$. Such a source exists since the cycle contains both kinds of letter. Order all these pairs topologically by the arrows from a pair to another when its source precedes the other's successor. As the chosen arcs lie on different cycles, the same successor reassignment forbids a directed cycle. Each transition then takes just one level.
3. Give the remaining members of $`B`$ full visits in a linear extension. These include $`v_h`$ for every $`h\in K`$.

Each nonempty part starts and ends at equal counts and takes one copy more than its number of levels. The levels total $`|B|-|I|`$. Append the first vectors of all sources in $`U`$ and of the $`e`$ remaining sources on nontriangle light cycles. Each costs at most one between equal counts. If $`I`$ is empty use the [one-copy improvement](half.md#the-one-copy-improvement) directly.

## Why the additional omissions work

All members of $`B`$ outside the selected pairs $`y_i,v_i`$ have full visits, so every nonedge meeting one of them is witnessed. Within the selected pairs we have all the first vectors of the marks, all the second vectors of the upper vertices and, for $`i\ne k`$, the two opposite unit leads of $`v_k,y_i`$ at $`P_{y_i},P_{y_k}`$. The two letters of a single selected pair are adjacent. Within $`A`$ choose the initial source permutation in reverse order of last copies. It fits below the first separator vector. These arguments are those of the [matched construction](triangles.md#verifying-all-the-nonedges).

For sources with a first vector, the two first vectors cover every nonedge to a mark. Against $`v_i`$ the needed opposite extreme is at $`Q_i`$ if the cost from $`v_i`$ is two and at $`P_{y_i}`$ otherwise. For $`S`$ the same proof as in that construction applies. In particular a source in $`S`$ missing an edge to a mark either gets a lead of two at the mark's first vector or has a neighbor above the mark. If this is $`v_i`$, the mark gets its lead at $`\max(Q_i,M_{y_i})`$. At an outside neighbor use its first vector or order the mark before the source inside its full visit. Against $`v_i`$ use $`Q_i`$ and initial equality for cost two, or the opposite unit leads at $`P_{y_i},M_{v_i}`$ for a missing pair of cost one.

Finally consider $`a\in E`$. If $`ay_i`$ is missing and $`a\prec y_i`$, initial equality and $`P_{y_i}`$ suffice. If they are incomparable, the source gets ahead at $`P_{y_i}`$ and the mark gets ahead at $`\max(Q_i,M_{y_i})`$, since $`a`$ was excluded and other sources have unit costs to it. For $`av_i`$ use initial equality and $`Q_i`$ unless $`a`$ was excluded. In the latter case use any interior vertex $`z`$ on a directed path from $`a`$ to $`v_i`$. Such a vertex exists because $`c(v_i,a)=2`$ in the **original** costs. It cannot be $`y_i`$ by incomparability, or another selected letter by the hypotheses on $`W`$. At its full visit use $`P_z`$ if $`az`$ is missing, $`M_z`$ if $`zv_i`$ is missing, and otherwise place $`a`$ before $`v_i`$ between the two moves of $`z`$. In every case the source gets two ahead.

These are simultaneous orders. The extra requirements go from $`E`$ to selected upper letters and from marks to $`S`$. No tight path can run from a selected upper letter to $`E`$, from $`S`$ to a mark or from $`S`$ to $`E`$, since those pairs are all nonedges and the endpoints of such a tight path among the moving neighbors must be adjacent. See the [order argument](triangles.md#simultaneous-orders). Thus both kinds of requirement can coexist, proving (1).

## The general coefficient

We use the [reduction and notation](rate.md#reduction-and-notation) of the preceding bound. Reduce to connected graphs as there and put $`v=2R(G)-n-2`$. If $`v\lt0`$, then $`R(G)\le\lceil n/2\rceil`$, which suffices. For $`v\ge0`$ we want

```math
 4n\ge38v+29.
 \tag{2}
```

The earlier reduction already gives $`v=0`$ with $`n\ge20`$, or $`n\ge11v+20`$, or the remaining case with the high cycle as above and

```math
 n=9v+18+2k+3f+4s+3\delta+2e,\qquad
 L=2v+5+f,\qquad J\le s,\qquad |U|\le k .
```

Here $`L`$ counts the light cycles, $`J`$ counts those other than triangles, and all the parameters on the right are nonnegative. The first two alternatives imply (2). In the last case [the two-color path argument](rate.md#joining-directed-paths) supplies a set $`W`$ satisfying our hypotheses with

```math
 4w\ge L-J-3\delta-12.
```

Use (1) even with the empty matching. Since $`|B|+1-R(G)=(L-2v-1-\delta)/2`$, this gives

```math
 w\le L-2v+4-\delta+2k+2e.
```

Combining and substituting for $`L`$ yields

```math
 2v\le 3f+J+43-\delta+8k+8e
 \le 4(n-9v-18)+43 ,
```

which proves (2). Replacing $`v`$ by its definition gives $`76R(G)\le42n+47`$, hence the theorem by parity.

## Scope and checks

[The direct checker](check_triangles.py) now tests 150 more words, with one to five marked triangles, one to five new separators and all mixtures with the original matched separators in that range. The tests check the local costs, semi-transitivity, multiplicities and all two-letter projections. They exercise the route under its local hypotheses. The general estimate follows from the written argument, without any assumption that these examples have the fewest possible assignment cycles.

Research toward [Kitaev's half-order question](README.md), [issue 1451](https://github.com/1337isnot1337/solved-conjectures/issues/1451), 12 December 2026. This improves a universal upper bound. The [subsequent argument](sharp.md) proves the bound at every order from four on. No independent mathematical review or Lean verification.
