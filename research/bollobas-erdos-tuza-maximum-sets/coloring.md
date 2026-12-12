# A deletion-resistant graph with few colors

This lemma is for the [construction with linear hitting number](lines.md). Here $h(F)$ is the smallest size of a vertex set meeting all maximum independent sets of $F$. Call vertices to be deleted **pins**. The proof changes how the [routing construction](routing.md) assigns replacements. It needs no large clique to look up a record. This matters because later we will put each independent color class on a prescribed set of lines.

**Lemma.** There is a constant $a$ such that for every sufficiently large integer $N$ there is a graph $F$ satisfying, with $L=\lceil\log_2(2N+1)\rceil$,

```math
 N\le |V(F)|\le NL^a,\qquad \alpha(F)=N,\qquad
 h(F)\ge N/L^a,\qquad \chi(F)\le L^a .
```

In this proof all occurrences of polynomial bounds in $L$ have **absolute** exponents.

## 1. A sparse assignment relation

For each $1\le K\le N$ we use a bipartite graph on identifiers $[2N]$ and buckets, with these properties.

* There are at most $K D$ buckets and each identifier has at most $D$ neighbors, for a common $D=L^{O(1)}$.
* Every set of at least $\lceil K/2\rceil$ identifiers has at least $4K$ different neighbors.
* Adjacency, on input an identifier and a bucket, is decidable by a Boolean circuit of size polynomial in $L$.

Indeed take [Ta-Shma, Umans and Zuckerman, Definition 1.3 and Theorem 1.4](https://www.cs.utexas.edu/~diz/pubs/condenser.pdf#page=5). Use $L$ input bits, error $1/2$ and threshold $T$ the largest power of two at most $\lceil K/2\rceil$. The left degree $D_0$ is polynomial in $L$. The number $m$ of right vertices is at least $\Omega(TD_0/L^3)$ and at most $2TD_0$, the latter by the disperser condition on a set of size $T$. Keep the identifiers on the left, and take $\lceil 8K/m\rceil$ distinct copies of the right side, repeating all incidences to each copy. Since $T\ge K/4$ the number of copies is polynomial in $L$. The neighbor algorithm in that definition runs in polynomial time in $L$ for these parameters. Enumerating its $D_0$ answers and checking for the specified neighbor, ignoring the copy index within range, gives the circuit bound by unrolling the computation. Take $D$ to be a common integer polynomial bound. For $K=1,2$ one can just join each identifier to all $4K$ buckets.

## 2. Graph and certificates

Take $H=\lfloor N/L^u\rfloor$ for an absolute integer $u$ large enough as explained below. Start with at most $N$ disjoint cliques, called basic objects, each having

```math
 b=2DL^2+10
```

positions. Their value in an independent set is at most one each. A stage has parameter $K$, running through $H,\lfloor H/2\rfloor,\ldots$ down to the last positive integer. There are at most $L$ stages. In this stage put

```math
 B_K=\lceil 100 H/K\rceil
```

separate senders at each bucket from Section 1. Give each sender **one** private input. Use the [network and slot rules](routing.md) with $Q=L$, $M$ the least power of two at least the number of senders and $L$ bits per message. Thus a sender has one more active slot than ordinary slots and each relay has equal counts. A slot is a clique. Ordinary and active modes within a group are completely joined. An ordinary slot is called a unit.

Number the objects consecutively, first the basic objects and then the units of all senders and relays. A sender at bucket $z$ may name any existing object $x$ adjacent to $z$ in the assignment relation, except for the units in that sender itself. This positive integer is the message sent through the network.

Choose a prime $b<p<2b$ and encode $x$ by a polynomial $P_x$ over $\mathbf F_p$ with its base-$`p`$ digits as coefficients, starting with the units digit. Thus $\deg P_x<L$. In addition to the message, port and forwarding slots use the following active slots in a sender.

1. Provide a circuit to check the conditions on $x$ and compute all $P_x(j)$, $1\le j\le b$. These are polynomial-size circuits in $L$ by Section 1 and ordinary integer arithmetic. The units in a sender have consecutive identifiers. All range endpoints are hardwired into fixed-length fields. One can fix the circuit shape first, using inputs for the constants and later requiring those inputs to take the prescribed values.
2. Use binary slots for bits and a slot for each gate of fan-in at most two, labeled by its possible input and output tuples satisfying the gate. By edges for disagreement check the entries against the corresponding bit slots. Require acceptance. The message bits are shared with the forwarding checks.
3. For each $j$ take a separate test slot, distinct from the port, with labels $v\in\mathbf F_p$. Require agreement with the bits for $P_x(j)$, again by pairwise edges. Every full sender therefore gives a valid message and the right test values. Conversely every valid message admits these choices.

Number the active slots as in [the unit accounting rule](routing.md#5-accounting-for-a-failed-route). Give the ordinary slot of each unit a coordinate in $[b]$, and also give such a coordinate for the unit to each of its dependent choices. These are the two endpoint slots for a positive unit. For unit 0 they are the first active slot and every port choice pointing to that relay. A vertex is one variant of its label with the appropriate coordinates, at most three. Include all combinations, with the following restriction.

**At a test slot of index $j$, discard variants having coordinate $j$ for any incident unit.** Each unit has at most two test endpoints, and a port is never a test slot.

For a test vertex of index $j$ and value $v$ in a sender at $z$, consider every object $y$ adjacent to $z$ in this stage with $P_y(j)=v$. For a basic object join the test vertex to position $j$. For a unit join it to every vertex taking coordinate $j$ for that unit. Call these edges marks. As usual only distinct vertices form edges. A full sender makes its target unavailable, since it uses all tests and its target is never a unit of that sender. In particular for a targeted unit 0 this forbids all incoming ports. Even when further marks occur, this implication holds.

## 3. Sizes and colors

The total number of senders is at most $101 HDL$, so $M=H L^{O(1)}$ and $\log_2 M\le L$ for $u$ large enough. Also $M\ge100H$ by the bucket count. The number of relays is $O(ML^3)$. Every group has only $L^{O(1)}$ slots, labels and variants in total by the circuit description and [the relay counts](routing.md#6-filling-the-network-and-counting-labels). Thus the total outside the basic objects is at most $H L^v$ for an absolute $v$ independent of $u$. Here all circuit bounds were uniform over $K\le N$, even at the last stage. Fix $u>v+2$ large enough also for the bound on $M$. In particular the number $U$ of ordinary units is less than $N$. First allocate all the slots, with the circuit sizes fixed as in Section 2. Use **exactly** $N-U$ basic cliques so that the number of objects is $N$. Then number all objects and fix the constants, labels and edges. Neither $U$ nor the sizes of the circuits depended on how many basic cliques were used.

Use separate palettes for basic cliques, senders and each column of relays. Within a basic clique use the position. Within each group give all vertices distinct local numbers, reusing numbers across groups. Refine these colors by the following data, all of polynomial range in $L$.

* Distinguish tests by index $j$ and from all other vertices. A mark edge cannot have two test endpoints of the same index, by the discarded variants.
* For ports include their rank among the possible predecessor **groups** at the specified destination, using a fixed ordering at each destination. There are at most $2L^2$ such groups, or a single sender at a private input. This separates port conflicts.
* For output cut bit slots include the bit value. Between output groups the only comparison edges are for disagreement on such a bit.

All other edges are internal to a group or basic clique, or go between different palettes. This proves the color bound.

## 4. The optimum before and after pins

Let $A=(N-U)+U=N$. Ordinary mode everywhere and one position per basic clique give $A$. Conversely start a path at each full sender as in [the routing proof](routing.md#3-passing-messages). The successful ones have distinct messages, each costing one basic clique or unit by the marks. Each failure costs one **additional** vertex at a different triggered nonfull relay, even after deducting the unavailable units there, by [Section 5 of that proof](routing.md#5-accounting-for-a-failed-route). Only full senders can gain one. Thus $\alpha(F)=A$.

Fix any set of at most $H$ pins. Request one replacement for every basic clique with a pin and for every unit with a pin in its ordinary slot. There are at most $H$ requests. Forbid every network position with a pin anywhere in its relays. By [the routing lemma](routing.md#1-routes-after-deletions) at most $4H$ inputs and $4H$ outputs must be excluded. Set aside senders containing a pin or having an excluded input. There are at most $5H$ such senders.

At stage $K$ suppose there are at most $K$ requests left. Ignore buckets with all senders set aside, at most $5H/B_K\le K/20$ of them. Greedily match requests to distinct remaining neighboring buckets until no further pair is possible. If at least $\lceil K/2\rceil$ requests remained unmatched, their at least $4K$ neighbors would be covered by the ignored buckets and at most $K$ used buckets, impossible. In each matched bucket choose one sender still usable. Its message is valid because a requested unit belongs to a group with a pin. This leaves at most $\lfloor K/2\rfloor$ requests and hence none at the end.

Route the selected senders to allowed outputs with messages in increasing order. There are enough outputs since $M\ge100H$, and the lemma gives disjoint routes avoiding forbidden positions. Use the full active choices in these groups, ordinary mode elsewhere omitting just the requested units, and omit the requested basic cliques.

Each unrequested object $y$ belongs to at most $D$ buckets in each stage. Only one sender per such bucket is active and it names some $x\ne y$. The two polynomials agree at at most $L-1$ arguments. Thus the marks on $y$ exclude at most $DL(L-1)$ positions or coordinates in total. Use a remaining position in each unrequested basic clique. For each unrequested unit choose a remaining coordinate also avoiding its at most two test indices. All active groups are free of pins and none of their units were requested. The same holds at the destinations of their chosen ports. The coordinates just chosen therefore give available variants throughout, with neither a marked edge nor a discarded variant. The ordinary slots in use are free of pins by definition. This independent set attains $A$, as every request costs one vertex and every matched sender gains one. Hence $h(F)>H$, proving the lemma. $\square$
