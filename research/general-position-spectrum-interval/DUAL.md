# Two induced paths separated by one vertex

This ordering lemma supplies the first high-score case in [the separated segment proof](HIGH.md). Write $`c(A)`$ for the maximum order of a transitively orientable subset of $`A`$ and $`d(H,q)`$ for the same maximum with $`q`$ required to be a sink if selected. An order is **forward transitive on** $`S`$ when directing the edges of $`S`$ towards later vertices gives a transitive orientation.

**Proposition.** Let $`H=A\cup B\cup\{q\}`$ be the union of three disjoint vertex sets in a finite simple graph. Assume there is no edge between $`A`$ and $`B`$, and each contains an induced three-vertex path. Then there is an order on $`H`$ beginning with $`q`$ such that every forward transitive $`S\subseteq H`$ satisfies

```math
|S|\le d(H,q)-2\le c(H)-2.
```

In addition, each side $`X\in\{A,B\}`$ satisfies both inequalities

```math
|S\cap X|\le c(X)-1,\qquad
|S\cap(X\cup\{q\})|\le d(X\cup\{q\},q)-1.
```

Neither side needs to be connected or have a Hamilton path.

**Proof.** Write $`c_X=c(X)`$ and $`d_X=d(X\cup\{q\},q)`$. Then $`c_X\le d_X\le c_X+1`$ by omitting or deleting $`q`$. If $`d_X=c_X`$, use the prescribed-first ordering lemma from [the consecutive pair proof](CONSECUTIVE-PAIR.md) in the form proved in [GPPairOrder.lean](GPPairOrder.lean). The induced path in $`X`$ suffices. It bounds the whole selection on $`X\cup\{q\}`$ by $`d_X-1=c_X-1`$, even when $`q`$ is absent. If $`d_X=c_X+1`$, put $`q`$ first and use the ordinary excluding order of [the bridge proof](BRIDGE.md) on $`X`$. This bounds the selection on $`X`$ by $`c_X-1`$, hence the whole selection by $`c_X=d_X-1`$. Merge the orders at $`q`$ by placing $`q`$ first and concatenating the two remaining lists.

For the capacity calculation, use the assignment argument of [the endpoint case](ENDPOINT-CUT.md). In fact

```math
d(H,q)=\min(d_A+c_B,d_B+c_A).
```

Restriction gives both upper bounds. If either side has $`d_X=c_X`$, omit $`q`$ and combine optimal subsets of $`A,B`$. Otherwise both anchored optima contain $`q`$. Their orientations fit together because no directed two-edge path can pass through a shared sink and there are no edges across the two sides. Their union has order $`c_A+c_B+1`$. This proves the identity. Adding the second inequality on one side to the first inequality on the other now proves the proposition.

**Terminal sets.** Suppose $`V(G)\setminus H`$ admits a spanning path or is empty. Then every integer $`t`$ with

```math
d(H,q)\le t\le c(H)
```

is an orientation score of $`G`$. Use the [missing-score construction](BRIDGE.md#using-a-missing-score) with the path directed forward, chords backward and boundary into $`H`$. Starting by attaining $`c(H)`$ inside $`H`$ gives a score at least $`t`$. If $`t`$ is missing, forcing the specified order on $`H`$ produces a score of at least $`t+1`$ with a forward transitive selection in $`H`$. Its size is at most $`d(H,q)-2`$, and at most two more vertices can be selected on the exterior geodesic. This would force $`t+1\le d(H,q)\le t`$.

In particular, after removing one attachment and any adjacent prefix of the separated middle block, the other attachment is a possible $`q`$. Whenever the two remaining sides each contain an induced three-vertex path, the argument gives their terminal anchored and ordinary capacities as exact scores.

**Additive splits.** A related argument works without a separation. Suppose $`H=A\cup B`$ with disjoint parts containing induced three-vertex paths and $`c(H)=c(A)+c(B)`$. Concatenate ordinary excluding orders on the two sides. Every forward transitive subset loses at least one vertex against each capacity. Thus if $`H`$ is terminal the same argument attains $`c(H)`$. This includes a part consisting of a clique with one extra vertex adjacent to some but not all of the clique. It contains an induced three-vertex path and is transitively orientable by making the extra vertex a sink and ordering its neighbours first in the clique.

**Scope.** The [earlier distance bound](SEPARATED.md) uses disjoint closed neighbourhoods. Here the paths may have a common neighbour $`q`$. Anticompleteness of the two triples alone does not suffice even in a traceable graph. Start with the chordless cycle $`a,b,c,d,e,a`$ of length five and add a triangle $`b,c,f`$ and a path $`d,g,h`$. The sequence $`f,c,b,a,e,d,g,h`$ is a Hamilton path. The triples $`a,b,f`$ and $`d,g,h`$ are anticomplete induced paths. The capacity is seven, since its induced five-cycle cannot be transitively oriented and deleting $`c`$ leaves a forest. On the cycle, a transitive orientation would have to alternate sources and sinks. Deleting $`b,d`$ leaves the three disjoint edges $`ae,cf,gh`$, a six-vertex forward transitive set in every order.

**Verification.** [GPDual.lean](GPDual.lean) proves the order bound in `dual_order`, the score interval in `dual_score` and the additive case in `dual_mixed`. It uses [the assignment inequality](GPEndpointUpper.lean), which supplies the necessary direction of the capacity identity. The eight-vertex counterexample and the reverse inequality in the displayed identity are written arguments.
