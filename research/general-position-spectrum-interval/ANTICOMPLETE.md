# Anticomplete end segments of a Hamilton path

Write $`c(W)`$ for the largest size of a subset of $`W`$ inducing a transitively orientable graph, and $`c(G)=c(V(G))`$. A transitive orientation has a forward shortcut for every two consecutive arcs. The score of an orientation is the largest size of a set meeting every directed geodesic in at most two vertices.

**Theorem.** Let $`G`$ be a finite simple graph with a Hamilton path. Let $`U,V`$ be disjoint initial and terminal segments, with no edge between them. Suppose the first three vertices lie in $`U`$ and induce a three-vertex path, and likewise for the last three vertices in $`V`$. Then every score from two through $`c(U)+c(V)`$ occurs. If at most two vertices lie between the segments, the spectrum is exactly $`[2,c(G)]`$.

**Corollary.** A traceable triangle-free graph has spectrum $`[2,c(G)]`$ if deleting two consecutive vertices of a Hamilton path disconnects the graph. The [cut-vertex theorem](CUT-VERTEX.md) and the [more general consecutive-pair theorem](CONSECUTIVE-PAIR.md) allow triangles.

This is a partial result for [#878](https://github.com/1337isnot1337/solved-conjectures/issues/878). There is no degree bound. We use the [result through five](FIVE-CYCLE.md), which gives scores two through $`\min(5,c(G))`$ for every traceable graph of order at least two.

## The missing-score bound

We recall the [ordering argument](BRIDGE.md). Let $`B`$ be a vertex set whose complement admits a spanning path $`A`$ or is empty. Orient $`A`$ forward and its chords backward, and direct all boundary edges into $`B`$. Then $`A`$ is geodesic since no arc advances more than one position and no path leaves $`A`$ and returns.

Within $`B`$ we can attain $`c(B)`$ by orienting a largest induced comparability subgraph transitively and its boundary outward. Its vertices stay in general position since no path can leave that set and return. Conversely every general position set induces a transitive orientation, since a directed two-edge path without a forward shortcut is geodesic. Thus the maximum score on $`G`$ is $`c(G)`$.

Suppose $`t`$ is missing and some orientation of this cut scores at least $`t`$. For each component of $`G[B]`$ containing an induced three-vertex path, the [one-path ordering lemma](BRIDGE.md#an-order-excluding-all-maximum-transitive-sets) gives an order in which directing all edges forward excludes every transitive subset of maximum possible size in that component. Concatenate these orders, taking arbitrary orders elsewhere.

Among orientations of this cut scoring at least $`t+1`$, maximize the weight of forward arcs in $`B`$, giving an edge of earlier rank $`i`$ weight $`(|B|+1)^{|B|-i}`$. Making a selected vertex in $`B`$ a sink, using a maximum set of the full orientation, keeps the cut and drops the score by at most one. Indeed no shortest path between other selected vertices used it, and every path between them after the move already existed. Since $`t`$ is missing the threshold is preserved. If that vertex sent an arc to an earlier vertex, the weight gain would outweigh all losses on edges to later vertices. Hence all edges between selected vertices in $`B`$ point forward.

Since $`c`$ adds over components and at most two vertices of $`A`$ are selected, if $`r`$ components contain an induced three-vertex path then

```math
t+1\le \min(2,|A|)+c(B)-r.
```

Taking $`A`$ empty shows that the score just below the maximum occurs whenever $`G`$ contains an induced three-vertex path.

## Splitting the target between the ends

Take $`6\le t\le c(U)+c(V)`$. Both capacities are at least three, so write $`t=i+j`$ with $`3\le i\le c(U)`$ and $`3\le j\le c(V)`$. Adding one vertex changes $`c`$ by zero or one. Thus we can take an initial segment $`C`$ in $`U`$ of capacity $`i`$ and a terminal segment $`D`$ in $`V`$ of capacity $`j`$. Each contains the corresponding end triple.

Put $`B=C\cup D`$. The remaining vertices lie on the middle path. The two segments are precisely the components of $`G[B]`$, so $`c(B)=t`$ and $`r=2`$. Attaining $`t`$ within $`B`$ gives a score at least $`t`$ on $`G`$. If $`t`$ were missing, the bound would give $`t+1\le 2+t-2=t`$. This proves the asserted range. With at most two middle vertices, $`c(G)\le c(U)+c(V)+2`$, so the maximum and the score just below it complete the interval.

More generally one may start with end segments $`C_0,D_0`$ within $`U,V`$ respectively, each containing an induced three-vertex path anywhere. The same argument gives all scores from $`c(C_0)+c(D_0)`$ through $`c(U)+c(V)`$.

## A consecutive separating pair

Deleting two consecutive vertices of a Hamilton path leaves at most two components. If there are two, they are precisely its two nonempty end segments and there is no edge between them. If both have order at least three, triangle-freeness makes both end triples induced paths and the theorem applies. A singleton component is a leaf, since the two deleted vertices are adjacent. The [leaf theorem](BRIDGE.md) applies.

For a two-vertex component reverse the Hamilton path if necessary, and write its order as $`a,b,u,v,W`$ with $`u,v`$ deleted. Triangle-freeness and the separation give $`N(b)=\{a,u\}`$. Fix $`5\le t\le c(G)-2`$. Since deleting the first four vertices costs at most four in capacity, take a terminal segment $`D`$ in $`W`$ of capacity $`t-2`$. It contains an induced three-vertex path.

Set $`B=\{a\}\cup D`$. Orient the remaining path toward $`b`$, with chords backward and cut edges into $`B`$. Attain $`c(D)`$ inside $`D`$. Then $`a`$ is a sink and the only arc out of $`b`$ goes to $`a`$. Neither of them can reach or be reached from $`D`$. Both therefore join the selected set in $`D`$, giving a score of at least $`t`$. If $`t`$ were missing, we would get $`t+1\le 2+c(B)-1=t`$. The scores through four and the two highest scores finish the proof.


## Verification

The [end-segment proof](GPAnticomplete.lean) applies the [separated-path lemma](SEPARATED.md) inside the two ends. For score five it uses a direct first-entry argument, so it does not depend on the written through-five result. The [second-vertex bound](GPAnticompleteSmall.lean) and [separator proof](GPAnticompleteCuts.lean) cover all component sizes. See the [Lean replay](INTERVAL.md#lean-verification).

As a finite check, run `python3 -I -B check_anticomplete_cases.py` here. The [script](check_anticomplete_cases.py) checks separator classifications and capacity arithmetic on 13,811 ordered triangle-free graphs through order nine. It includes 133 one-vertex and 235 consecutive two-vertex separations with two large sides and checks 804 target splits.
