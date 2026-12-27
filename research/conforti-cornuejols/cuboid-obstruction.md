# An even first failure in a minimally non-MFMC cuboid

OpenAI Codex and Cinna Davis · 27 December 2026

This is a partial result toward [Conjecture 5 of Abdi and Schwarcz](https://arxiv.org/pdf/2606.16543v2#page=29) and the [replication problem](https://github.com/1337isnot1337/solved-conjectures/issues/2448). We require a whole partition into pairs, with each member meeting every pair exactly once. We also require minimality with respect to **all** clutter minors. Minimality only with respect to cuboid restrictions would not justify the contraction step.

## Statement

Let $H$ be a cuboid of dimension $d$. Its elements are partitioned into $d$ pairs and each member chooses one element of each pair. The weight of a cover is the sum of its capacities. A packing of value $t$ is a list of $t$ members, with repetitions allowed, using each element no more often than its nonnegative integer capacity. MFMC requires such a packing at the minimum cover weight for every capacity vector. Suppose $H$ fails MFMC but every proper deletion or contraction minor has MFMC. Assume that $H$ has two disjoint members.

Among failures choose one with least minimum cover weight $t$, breaking ties by total capacity. Call a pair balanced if its two capacities are equal. Let $b$ be the number of balanced pairs and $u$ the number of elements of capacity one.

**Theorem.** The number $t$ is even, $t\ge4$, and

```math
 b\ge t+1,\qquad u\ge (t+1)^2,\qquad d\ge(t+1)(t+2)\ge30.
```

Every member contains at least $t+1$ elements of capacity one. No ideality assumption is needed.

## A tight cover rules out a gap

Deletion of all zero-capacity elements preserves the two values. A packing cannot use the deleted elements and a cover of the restriction extends by all of them. Thus all capacities of the chosen failure are positive. Every element lies in a minimum cover, since otherwise decreasing its capacity by one preserves the gap and cover value.

For any capacities with cover minimum $s$, suppose some minimum cover contains an element $i$ without its partner. Contract the partner, leaving the minimum unchanged. Indeed covers of the contraction correspond precisely to covers avoiding the contracted element. The proper minor packs $s$ members. Lift the members by restoring the contracted element where needed. The tight cover forces saturation at $i$. If its capacity is $a$, exactly $s-a$ of the lifted members use the partner, which has capacity at least $s-a$ because the pair is a cover. This gives a packing before contraction.

Consequently the only minimum covers at our failure are pairs. Since every element is in a minimum cover, every pair sums to $t$. Two disjoint members rule out $t\le2$ for positive capacities.

## Varying the larger capacities

Orient each pair by calling the smaller side positive and its partner negative. Either choice is allowed at equality. Let $a_i$ be the positive capacity in pair $i$. Thus $1\le a_i\le t/2$. For any integer $s\ge t$ give pair $i$ the two capacities $a_i,s-a_i$. Write $R$ for the minimum weight of a cover consisting entirely of positives, or infinity if none exists. A cover containing just one negative has weight minus $s$ independent of $s$. One with at least two negatives gains weight at least twice as fast as $s$. Thus at any finite $s\in[t,R]$ the minimum is $s$ and $R\ge t+1$.

If $R$ is finite, the tight positive cover at $R$ gives an $R$-packing by the contraction argument. It saturates every coordinate because each pair sums to $R$. Let $A$ be any row of this packing. If $R$ is infinite, the positive side is not a cover. Take as $A$ a member missing it, necessarily the all-negative member. In either case, $A$ is a member and none of its positive entries exceeds capacity.

Subtract $A$ from the original capacities. If all covers still cost at least $t-1$, the pair sums give equality, and the definition of $t$ supplies a packing to which we can add $A$. Thus some cover costs less than $t-1$ after subtraction.

A positive-only cover cannot do this. For finite $R$ the remaining $R-1$ rows certify the positive capacities after subtraction, and for infinite $R$ there is no such cover. Nor can a cover using one negative do it. In the finite case the remaining rows certify its weight at $R-1$, and changing back to $t-1$ reduces that weight by exactly $R-t$. In the infinite case the single negative lost just one unit.

Each negative has residual capacity at least $t-1-\lfloor t/2\rfloor$. For odd $t$ two such terms already suffice. Hence $t=2m$ with $m\ge2$. Three negatives suffice since $3(m-1)\ge2m-1$. A violating cover must therefore use exactly two negative elements. Both are from balanced pairs, both occur in $A$, and every other element of the cover is a positive of capacity one used by $A$. There must be at least one such positive, since otherwise the two negatives would have been a minimum cover from different pairs. This rules out $R$ infinite. In particular every row of the $R$-packing contains an element of capacity one.

## A packing of one higher value

For each orientation there is a packing of value $t+1$ saturating the capacities $a_i,t+1-a_i$. If $R=t+1$ we already have it. Otherwise subtract a row $A$ of the $R$-packing from the capacities at $t+1$. Every cover with zero or one negative now costs at least $t$ by the same calculation using the other $R-1$ rows. Each negative has residual capacity at least $m$, so covers using two or more negatives also cost at least $t$. Each pair sums to $t$. At least one capacity is zero because $A$ uses an element of positive capacity one. Deleting that element leaves a proper minor, which packs $t$. Adding $A$ gives the required packing.

Index its rows by $j=1,\ldots,t+1$. Apply the preceding subtraction argument at the original value $t$ separately to each of these rows, using this packing instead of the one at $R$. For each $j$ there is a cover consisting of two negatives from distinct balanced pairs and a nonempty set $D_j$ of positive elements of capacity one. The entire cover lies in row $j$. The sets $D_j$ are pairwise disjoint since positive capacities are unchanged.

## Counting unit and balanced pairs

Fix **any** member $E$ of $H$. Choose the orientation in each balanced pair so the element used by $E$ is positive. Then $E$ misses the two negatives in every one of the preceding covers. Consequently $E$ meets each $D_j$ and has at least $t+1$ elements of capacity one. Now take one orientation and apply this conclusion to the $t+1$ rows of its packing. Their unit elements cannot repeat, so $u\ge(t+1)^2$.

For each balanced pair $i$ let $v_i$ be the real zero-one column recording which of the $t+1$ rows use its positive side. It has $m$ ones. If the cover for $j$ uses the negatives of pairs $i$ and $k$, every other row misses $D_j$, so it cannot use both of these positives. Row $j$ uses neither. Since $2m=t$ this gives

```math
 v_i+v_k=\mathbf 1-e_j .
```

These $t+1$ right sides are independent, since the all-ones matrix minus the identity is nonsingular in dimension $t+1$. Hence $b\ge t+1$. As $t\ge4$, no balanced pair has a unit element and no pair has two unit elements. This proves the dimension bound. ∎

The result does not show that a general minimally non-MFMC clutter with just one exact pair has two disjoint members or lacks them. Nor does it show that a minimally non-MFMC minor of an arbitrary cuboid is itself a cuboid.

## Review

A second Codex session checked the written argument on 27 December 2026 and found no mathematical gap. The reviewed source before this note had SHA-256
`eac97e83156815fd10353ea17e0e931092627abb6e6020cf376ec1ed8659bb90`.
The reviewer checked that lifting from a contraction saturates the chosen element, that the residual bounds for one negative transfer unchanged after subtracting the target value, and that the use of a different orientation for each member in the unit count is legitimate. The two balanced column supports are disjoint and avoid the row indexing their cover. This was a written mathematical check without a priority or formal verification finding.

The [first testing bound](https://github.com/1337isnot1337/solved-conjectures/blob/70acf8291571013a6e6e28c5628f9d2e28bb2ea4/research/conforti-cornuejols/half-rank.md) applies to all ideal clutters, and does not assume minimality under minors. The cuboid argument here instead uses the contraction of a single element. [Abdi and Schwarcz, Section 4](https://arxiv.org/pdf/2606.16543v2#page=16) use a smaller-side orientation and use minimality of the dimension under restrictions. Their [Conjecture 5](https://arxiv.org/pdf/2606.16543v2#page=29) imposes only one exact pair. Searches for minimally non-MFMC and minimally non-Mengerian cuboids, strict polarity, localizations and the authors’ names found no earlier version of the even-value or quadratic lower bounds. This search cannot settle priority.
