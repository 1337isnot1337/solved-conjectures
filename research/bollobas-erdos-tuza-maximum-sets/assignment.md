# Assigning targets after arbitrary deletions

This part of the [amplification proof](amplification.md) describes the sender groups and their edges to the rest of the graph. The [network](routing.md) checks distinctness, so a sender only needs to certify its own target.

## 1. Parameters and objects

Take large integers $N,Q$ with $\lceil\log_2(4N)\rceil\le Q\le N^{1/30}$. Use

```math
 H=\lfloor N/Q^{24}\rfloor,\qquad
 d=\lceil\log_Q(2N+1)\rceil,\qquad
 D=Q^2.
```

Fix an inner graph $J$ on $b\le Q$ vertices with independence number $m\ge1$ and hitting number $h(J)>d^2$. There are $N$ disjoint copies of $J$, called blocks. The other objects are the ordinary units of all sender and relay groups. Give each object its own identifier in $[2N]$, numbering the blocks first. In the [size calculation](amplification.md) there are fewer than $N$ ordinary units. Each block $x$ has $m$ possible targets $(x,r)$, $1\le r\le m$. Each ordinary unit $x$ has the single target $(x,1)$. Encode these pairs by the positive integers $m(x-1)+r$.

Start with $K_1=H$, and after each stage use $K_{i+1}=\lfloor K_i/Q\rfloor$. Include exactly the stages with $K_i\ge1$. There are at most $d$ since $K_1\le N$. In the following, fix a stage and write

```math
 K=K_i,\qquad G=KQ^3,\qquad L=\lceil H Q^3/K\rceil .
```

There are $G$ buckets, with one sender group for each $(z,r)$ in $[G]\times[m]$. Each group gets $4L$ private input addresses in the network. These numbers are fixed before choosing the objects to be targeted. A **pin** means a vertex deleted by an adversary.

## 2. An allocation lemma

There are $D$ maps $f_s:[2N]\to[G]$ with the following properties.

1. For each bucket $z$ at most $4ND/G$ records $(s,x)$ satisfy $f_s(x)=z$.
2. For every set $T$ of at most $K$ identifiers there is a seed $s$ for which at most $K/(4Q)$ identifiers need be removed to make $f_s$ injective on the rest of $T$.

Choose all values independently and uniformly. A fixed record count is binomial with mean $2ND/G=2N/(KQ)$. As $K\le mH\le N/Q^{23}$, this is at least $2Q^{22}$. The binomial upper tail at twice the mean, summed over the buckets, is $o(1)$.

Fix $T$ and one seed. Expose its values on $T$ successively. The conditional probability of a repeated value at any step is at most $K/G=Q^{-3}$. The number of repeats is exactly the excess over the number of occupied buckets. For $u=\lfloor K/(4Q)\rfloor+1$, the probability of at least $u$ repeats is at most

```math
 \binom K u Q^{-3u}
 \le \left(\frac{eK}{uQ^3}\right)^u
 \le (4e/Q^2)^u .
```

For these fixed identifiers all $D$ seeds are independent. Since $uD>KQ/4$, the probability of failure at every seed, summed over the at most $(2N+1)^K$ possible sets, tends to zero. Indeed $Q\log Q$ dominates $\log(2N+1)$. This also covers $K<Q$, when we may need a completely injective map on $T$. Fix good maps separately for each stage. Only after fixing the graph will the claims to be served be chosen.

## 3. Which vertices a sender marks

Choose a prime $Q<p<2Q$. Represent each identifier $x$ by its base-$`p`$ digits as coefficients of a polynomial $P_x$ over $\mathbf F_p$, starting with the constant term. It has degree less than $d$, since $p^d>2N$. Use distinct arguments $1,\ldots,b$. Each block vertex has the number $j$ of its position in the block, with $1\le j\le b$.

Use the path conventions of [Section 5 of the routing proof](routing.md#5-accounting-for-a-failed-route). For each ordinary unit give a coordinate in $[b]$ to the vertices whose availability depends on that unit. Specifically this applies to

* its ordinary slot,
* both endpoint slots for a positive unit, or the first active slot for unit 0 of a relay,
* each port label pointing to that relay, for unit 0.

A label with several such coordinates has a separate **variant** for every combination. At most two coordinates come from the group's own units and at most one from the port destination. A port choice fixes that destination before taking variants. A block vertex needs no variants.

For each $j\in[b]$ there is one test slot in sender $(z,r)$ with labels $(s,v)$ in $[D]\times\mathbf F_p$. A full sender with target $(x,r)$ must certify

```math
 f_s(x)=z,\qquad v=P_x(j)
```

using the same valid record $(s,x)$ at every test. The edges of test $j$ with label $(s,v)$ mark all objects $y$ satisfying

```math
 f_s(y)=z,\qquad P_y(j)=v.
```

That is, join every representative and variant of the label to vertex $j$ of each such block and to every vertex taking coordinate $j$ for each such ordinary unit. Use only pairs of distinct vertices, as in a simple graph. The table below disallows a sender's own ordinary units as its target. Its test slots and its outgoing port are separate. Thus the test vertex never needs a loop to forbid itself at its actual target, including when it targets unit 0 of a relay at its own port. Marks on unrelated objects need no consistency in an arbitrary independent set.

All $b$ tests of a full sender mark its target object. This makes the whole block unavailable, or forbids exactly the required slots and port choices for that unit, possibly with further exclusions elsewhere. On the other hand, consider a construction with a common seed in each stage, with at most one distinct assigned object in each bucket of that stage. For any object $y$ **never assigned**, in a stage only the senders at bucket $f_s(y)$ can mark it. All of them use the same polynomial $P_x$ for some $x\ne y$, if there are any. There are at most $d-1$ coincidences with $P_y$. Over all stages at most $d(d-1)$ positions of $y$ are marked. This leaves

* an independent set of size $m$ on an otherwise untouched block, since $h(J)>d^2$,
* a free coordinate on an ordinary unit, since $b\ge h(J)>d^2$.

It is important that the $m$ different targets at a block use the same polynomial. Counting a separate error bound for every target would lose this conclusion.

## 4. Certifying the record under pins

For each sender use the records for its bucket from Section 2, with a validity bit, target message, seed and $b$ evaluation values. Declare unused identifiers, invalid values of $r$ and the sender's own ordinary units invalid. Use fixed lengths for all strings, independently of their contents. There are $O(Q^2)$ bits in the output of the lookup, with $O(Q)$ for the message. The number of records is bounded by

```math
 B=\lceil 4ND/G\rceil .
```

Take a square array of side $S=\lceil 2\sqrt{BL}\rceil+2L$. Each record will occur in $L$ cells with all rows different and all columns different. For each cyclic diagonal $(u,u+j\bmod S)$, $0\le u\lt S$, split its cells into disjoint groups of $L$, leaving a final remainder. This supplies $S\lfloor S/L\rfloor\ge S^2/(2L)\ge B$ groups. Use one per record. Unused cells are invalid.

Give the sender one row slot and one column slot with $S$ labels each. For each output bit add a slot labeled by (column, bit). Require the column to agree with the chosen column and the bit to equal the entry at that row and column, by edges to the row slot. Require the validity bit to be 1. For each output bit use an ordinary binary encoding in an additional **active** bit slot, requiring agreement with the pair label. Check test labels and forwarding labels against these bits for the appropriate fields. Thus a full sender has the correct message, and every test is forced by the record. There is no requirement to implement the maps $f_s$ by a small circuit.

Use one representative per variant of each row, column and (column, bit) label. Use $L$ representatives per variant of the ordinary slots, the individual active bit labels and the test labels. Use the port and forwarding slots of [the network](routing.md#3-passing-messages) with one representative per variant for each destination choice and its forwarding labels.

If the sender has fewer than $L$ pins, any prescribed valid record can be read. A pin among the array labels spoils at most one of its $L$ cells, since the cells have distinct rows and columns. Use a cell without any such damage. All other required bit and test labels survive in every variant by multiplicity. For the outgoing port, a pin on the port or on a forwarding label can spoil at most one destination. These choices leave the free coordinates to be selected later.

## 5. Serving all requests

Suppose there are at most $H$ pins. Form the requests once, before the first stage.

* For every block with at least one pin, request all its $m$ targets.
* For each ordinary unit of a sender in stage $i$, request it if its ordinary slot has at least $L_i$ pins.
* For each relay unit request it if its ordinary slot has any pin. A relay uses one representative per variant in each ordinary slot.

There are at most $mH$ requests on at most $H=K_1$ distinct objects. A sender group is set aside from active use if it has at least $L$ pins anywhere in it, or if at least $L$ of its input addresses were excluded by [the routing lemma](routing.md#1-routes-after-deletions). For that lemma forbid every position having any pin in any relay there. The sets of input addresses are private, so at most $5H/L$ groups in this stage are set aside. Every group still usable has at least one allowed input address with its port and all forwarding labels untouched. Every sender containing a requested ordinary unit is set aside.

Inductively suppose the remaining requests concern at most $K$ **objects**. Apply Section 2 to their identifiers. Put aside the requests on at most $K/(4Q)$ objects for the next stage, leaving the rest in distinct buckets. For each remaining request $(x,r)$ use the sender $(f_s(x),r)$ unless it was set aside. Such an assignment is unique at each sender. It is valid even for an ordinary unit, since a sender containing a requested unit cannot be used. The request stays pending if its sender is set aside.

Thus the number of objects with requests still pending is at most

```math
 \frac K{4Q}+\frac{5H}{L}
 \le \frac K{4Q}+\frac{5K}{Q^3}
 \le \frac KQ .
```

Taking integer parts gives the induction, with zero remaining after the final stage. It is harmless for different values of $r$ at one object to be served in different stages. A stage uses at most one distinct object per bucket, as required in Section 3. Each requested pair is assigned exactly once.

The chosen inputs are distinct and allowed. The sorted matching to allowed outputs and the selection of variants are completed in the [assembly](amplification.md).
