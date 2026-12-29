# Score three when a split has a contact endpoint

Assume the hypotheses of [the range from four](ALL-FOUR.md), with at least two contacts on each side. Suppose one part $`B`$ has a Hamilton order ending at a contact. Then the spectrum is an interval.

It suffices to obtain score three when score two occurs. If $`G`$ is traceable apply the [Hamilton theorem](HAMILTON.md). Otherwise $`G`$ has no bridge by the [uniformly directed split observation](LOW-SPLIT.md#applications), since a bridge forms such a split in every orientation. The proof adapts [the endpoint move for a module](MODULE.md#obtaining-three). We give the details because a shortest route to a noncontact in $`B`$ need not cross the split at the first contact of $`A`$.

Choose Hamilton orders $`A=(a_0=L,\ldots,a_m=R)`$ and $`B=(b_0,\ldots,b_n=h)`$ with $`h\in C`$. Neither endpoint of $`A`$ is in $`Z`$, since otherwise the two orders could be joined. The edge $`LR`$ is absent, since it would yield a spanning cycle on $`A`$, allowing any contact as an endpoint. Write $`w=a_q`$ for the first contact of $`A`$.

Orient both paths forward and all chords backward, and direct all crossing edges from $`A`$ to $`B`$ except $`h\to w`$. Call the result $`D`$. Both paths remain geodesic. Every excursion from $`A`$ through $`B`$ returns to $`w`$ from a departure point of rank at least $`q`$, and every excursion from $`B`$ starts at its final vertex. Two further facts will be used.

1. A shortest route from any $`b\in B`$ into $`A`$ follows the forward path to $`h`$ and crosses to $`w`$. For a destination $`a_j`$ with $`j\ge q`$ it proceeds along the order to $`a_j`$.
2. Every $`a_i`$ with $`i\le q`$ reaches every $`b\in B`$. Indeed $`w`$ points to the first contact of $`B`$, which differs from $`h`$. Every cut before that first contact has a chord, as otherwise the corresponding path edge would be a bridge. For any such cut its chord supplies a return route across the path edge using the forward order at both ends. Thus the first contact reaches the initial segment and also the whole forward tail. Any shortest route from $`a_i`$ to $`b`$ first traverses the forward path through $`w`$, since it cannot cross before then. A return to $`A`$ would repeat $`w`$, since the only returning arc is $`h\to w`$. Consequently there is just one crossing. If it goes to a contact other than $`h`$, it must be made at $`w`$. If it goes to $`h`$, it must be made at the next contact after $`w`$. A later crossing would make the path longer in either case. In particular every such shortest path avoids $`R`$.

The score is at most three. Two members of $`B`$ cannot be selected with any $`a_j`$ of rank at least $`q`$ by fact 1. Two earlier vertices cannot be selected with any member of $`B`$ by fact 2.

## The endpoint to change

If the score is two then every triple is collinear. Write $`x\leadsto y\leadsto z`$ when a shortest route from $`x`$ to $`z`$ contains $`y`$. Consider

```math
\text{(I)}\quad w\leadsto R\leadsto L,
\qquad
\text{(II)}\quad R\leadsto L\leadsto b\quad\text{for every }b\in B.
```

For each $`b\in B`$ the possible orders of $`L,R,b`$ on a shortest route are $`b,R,L`$, $`R,L,b`$ and $`R,b,L`$ by the two facts above. The first gives (I). The last is impossible for a contact $`c\in C-\{h\}`$. Indeed a route from $`A`$ back to $`A`$ through $`B`$ must use $`h\to w`$. Its first crossing cannot be from $`w`$, and any other contact of $`A`$ points directly to $`h`$. Thus in the absence of (I) we have $`R\leadsto L\leadsto c`$. This implies

```math
d(R,L)\lt d(R,c)\le d(R,b)
```

for every $`b\in B`$, since every contact of $`A`$ points to $`c`$ and every route from $`R`$ to $`B`$ must cross at a contact. This excludes the last order for all $`b`$, proving (II).

In case (I), no shortest route $`R\leadsto L\leadsto b`$ is possible. Otherwise the same shortest $`R`$ to $`L`$ segment could be used in both routes. It has no internal vertex of $`A`$ because the prefix from $`w`$ to $`R`$ and the suffix from $`L`$ to $`w`$ together cover $`A`$. It cannot use $`B`$ either as that would require returning through $`w`$. This would give $`RL`$. In fact no shortest route from $`A`$ to $`B`$ uses $`L`$ internally. For starting ranks below $`q`$ this follows from fact 2. For later ranks the segment to $`L`$ could be replaced by the shortest segment via $`R`$ supplied by (I), giving the excluded order.

In the absence of (I), no shortest route from $`B`$ to $`A`$ uses $`R`$ internally. Its target would have to be earlier than $`w`$. By (II) and fact 2 we could replace the segment from $`R`$ to that target by one via $`L`$, giving (I).

## The change

In case (I) reverse $`L\to a_1`$ to make $`L`$ a sink. Otherwise reverse $`a_{m-1}\to R`$ to make $`R`$ a source. Denote the changed endpoint by $`v`$. The score is at least three since an orientation of score two with a source or sink on a graph of at least three vertices forces a Hamilton path by the [source observation](LEAF.md#the-lower-endpoint). Old shortest paths avoiding $`v`$ remain shortest, since a new path between other vertices cannot use the source or sink internally.

A general position set of four must contain $`v`$. Indeed the two paths after deleting $`v`$ are still geodesic and the original upper bound applies by the two facts, using witnesses avoiding $`v`$. There cannot be two selected members of $`B`$.

* In case (I), $`w`$ still reaches $`L`$, so a shortest route from the earlier selected member of $`B`$ to $`L`$ uses both.
* Otherwise take the two members of $`B`$ and the fourth point $`a_i\ne R`$. For $`i\ge q`$ use fact 1. For $`i\lt q`$ any old collinearity witness for this triple avoids $`R`$. This follows for either direction between parts by fact 2 and the exclusion proved in the previous paragraph. A shortest route between members of $`B`$ making an excursion through $`A`$ must leave via $`h\to w`$ and return to a different contact of $`B`$, which $`w`$ can reach directly.

Thus a selection of four consists of $`v,b,a_i,a_j`$ with $`b\in B`$ and $`i\lt q\lt j`$ by the two facts. Take an old shortest witness for $`b,a_i,a_j`$, trimmed to the triple. It must pass through $`v`$ internally.

If $`v=L`$ and the old route $`w\leadsto R\leadsto L`$ remains shortest, prefixing it by a shortest path from $`b`$ to $`w`$ gives a shortest route through $`b,a_j,L`$. Otherwise the new shorter route to $`L`$ must use the new last arc $`a_1\to L`$, whose prefix already existed. Hence no old shortest route could contain $`w,\ldots,L,a_1`$ in that order. Thus $`b`$ cannot precede $`L`$ on the old witness, since departure from $`B`$ uses $`w`$ and departure from $`L`$ uses $`a_1`$. Nor can $`b`$ follow $`L`$ by the exclusion in case (I).

If $`v=R`$ and the old route $`R\leadsto L\leadsto b`$ remains shortest, it contains $`R,a_i,b`$. Otherwise a shorter route to $`b`$ must use the new first arc $`R\to a_{m-1}`$, whose suffix already existed. No old shortest route could contain $`a_{m-1},R,\ldots,b`$. Thus $`b`$ cannot follow $`R`$ on the old witness, since the only old arc into $`R`$ was from $`a_{m-1}`$. Nor can $`b`$ precede $`R`$ by the exclusion in the absence of (I).

These contradictions exclude four.

## Lean verification

[GPContactEnd.lean](GPContactEnd.lean) proves `split_contact_end_three` and `split_contact_end_interval` with a contact endpoint on either side. For the one-sided implication `split_contact_end_right_three`, the side opposite the chosen endpoint needs just one contact. The formal proof includes the [geodesic orders](GPContactEndPath.lean), [reachability argument](GPContactEndReach.lean), [choice of endpoint](GPContactEndCases.lean) and [score after the move](GPContactEndThree.lean). See the [verification instructions](INTERVAL.md#lean-verification).

Clear1nsight used OpenAI Codex for the argument, formalization and checks.
