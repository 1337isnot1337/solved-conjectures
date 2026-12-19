# Amplifying resistance to vertex deletion

Let $h(G)$ be the minimum number of vertices hitting every **maximum** independent set of a finite simple graph $G$. Thus $h(G)>H$ means that deleting any $H$ vertices leaves $\alpha(G)$ unchanged. We prove a construction lemma. Its [application](logarithms.md) gives $h(G)$ within a power of $\log n$ of $n$ at any fixed independence ratio below one half. The question whether $h(G)=o(n)$ remains open.

## 1. The amplification lemma

Let $N,Q$ be integers, $N$ sufficiently large and

```math
 \lceil\log_2(4N)\rceil\le Q\le N^{1/30},\qquad
 H=\lfloor N/Q^{24}\rfloor,\qquad
 d=\lceil\log_Q(2N+1)\rceil.
```

Let $J$ have $b\le Q$ vertices, $\alpha(J)=m$ and $h(J)>d^2$. There is a graph $G$ with

```math
 |V(G)|=Nb+o(N),\qquad
 \alpha(G)\ge Nm,\qquad h(G)>H .
```

The error is uniform. In fact all vertices outside the $N$ blocks isomorphic to $J$ number $O(N/Q)$.

### Why use a network?

An independent set takes ordinary vertices of value one. It can gain one in a sender group by naming a target it makes unavailable. A single block can pay for $m$ distinct targets. A relay or sender unit can pay for one. The difficulty is making sure the same target never pays twice.

Instead of storing a common list in each sender, the graph sends the names through relays to ordered outputs. Each path that reaches a full output certifies a different name. Each path that fails costs an extra vertex at its first incomplete relay. The graph also has to survive deliberate deletions of the checking vertices. The relay rule makes the two losses additive even when a successful path names an ordinary unit at the very relay where another path fails.

## 2. Building the graph

Use the [slot rules, network and accounting](routing.md) together with the [assignment and marks](assignment.md). We give the order of construction to keep the choices of sizes and identifiers independent of later decisions.

1. Take $N$ blocks, each a copy of $J$, with no edges between them. For stage sizes $K=H,\lfloor H/Q\rfloor,\ldots$ down to the last positive term, take $mG_i$ senders, where $G_i=K Q^3$ and $L_i=\lceil H Q^3/K\rceil$. Each sender gets $4L_i$ private inputs. Let $M$ be the least power of two at least the sum of all these input counts, and take the network with $M$ inputs and $M$ outputs. Write $t=\log_2 M$. In particular $M\ge mH Q^3$.
2. Choose the slot counts in each sender and relay. Reserve a common message length $\lceil\log_2(2Nm+1)\rceil$ bits. The seed and evaluation lengths, record capacity, array sizes and number of tests in [the assignment](assignment.md#4-certifying-the-record-under-pins) depend only on the displayed parameters and $J$. The slot counts do not depend on the contents of the arrays or the number of ordinary units. Allocate the ordinary units, including unit 0 at each relay.
3. Number the objects, first the blocks and then all ordinary units. Choose the maps on $[2N]$ and fill the tables, specifying the described validity conditions. Make all the variants, representatives and edges of the two constructions. In particular a port label has a coordinate for the destination's unit 0. The links from sender tests to positions of blocks and coordinates of units use these labels. No edges other than those specified are needed.

The count below gives $t\le Q$ and enough space for the identifiers. There is no ordering condition on which group can target another. An assignment can refer to any ordinary unit except one in the very sender claiming the gain.

## 3. Size

There are at most $d\le Q$ stages. Since $K\le H$, $L_i\le 2HQ^3/K$. In particular

```math
 \sum_i mG_i L_i=O(HQ^8),\qquad M=O(HQ^8)=O(N/Q^{16}).
```

Thus $t\le Q$. By [the relay count](routing.md#6-filling-the-network-and-counting-labels) there are $O(MQ^3)$ relay groups, each with $O(Q^2)$ slots and $O(Q^3)$ labels. No relay label requires more than $b^3\le Q^3$ variants or more than one representative of a variant. All relay vertices together number $O(HQ^{17})$.

For a sender in stage $i$ the array capacity and side length in [the table construction](assignment.md#4-certifying-the-record-under-pins) satisfy

```math
 B=O(N/(KQ)),\qquad
 S=O(\sqrt{BL_i}+L_i)=O(\sqrt{NH}\,Q/K).
```

Here $L_i=O(HQ^3/K)$ and $H\le N/Q^{24}$. There are $O(Q^2)$ active slots and no more ordinary slots. The array uses $O(Q^2 S)$ labels. The bit and ordinary slots use $O(Q^2 L_i)$ representatives before variants, and the tests use $O(b D p L_i)=O(Q^4 L_i)$, with $D=Q^2$ and $p<2Q$. Forwarding uses $O(Q L_i)$. Including the variants costs at most

```math
 O(Q^5 S+Q^7 L_i)
```

vertices per sender. There are at most $KQ^4$ senders in this stage. Summing over at most $Q$ stages gives

```math
 O(\sqrt{NH}\,Q^{11}+H Q^{15})=O(N/Q).
```

The counts also bound the numbers of ordinary units, independently of the actual array contents. For large $N$ there are fewer than $N$ of them, justifying the numbering in Section 2.

## 4. No independent set can gain overall

Let $A$ be $Nm$ plus the number of ordinary units. There is an independent set of size $A$ by using maximum sets in the blocks and ordinary mode everywhere. In particular each ordinary slot has at least one choice. The test and port rules make no demand on this set.

In any independent set, start a path at each full sender as in [the routing proof](routing.md#3-passing-messages). Let $f$ be their number, with $u$ successful paths and $f-u$ failures. Only use the targets of the $u$ successful paths for the deductions that follow. Their messages are valid and pairwise distinct. A block named in those targets loses all $m$ vertices of its potential contribution by the tests, and it occurs at most $m$ times. Each named ordinary unit is unavailable and occurs just once. So the deductions from these targets are at least $u$.

In addition, the $f-u$ failures give $f-u$ **different** triggered nonfull relays. Each subtracts at least one more, even after all the ordinary units named at that relay have been counted. This is [the extra loss at a triggered relay](routing.md#5-accounting-for-a-failed-route). Since the only possible gains are the $f$ full senders, the size is at most

```math
 A+f-u-(f-u)=A .
```

Thus $\alpha(G)=A$. Truncated certificates and paths starting spontaneously inside the network cause no problem. They earn no gain.

## 5. Reaching the optimum after any deletion

Fix at most $H$ pins. Apply [the request procedure](assignment.md#5-serving-all-requests) to every block with a pin and to the damaged ordinary units there specified. We get one full sender for each requested pair, with a valid certificate and an allowed input. There are at most $mH$ such senders. None of their own ordinary units were requested. The routing construction excluded at most $4H$ outputs, so there are at least $mH$ allowed outputs. Take that many or just as many as needed. Order the assigned messages increasingly at them.

The [routing lemma](routing.md#1-routes-after-deletions) supplies disjoint routes for this matching using no position containing a pinned relay. Use active mode on the assigned senders and the relays of their routes, including the output certificates of Section 4 of the routing proof. Use ordinary mode elsewhere. In ordinary mode omit every requested unit and use each other slot. Omit every block with a pin entirely.

We check the choices of vertices.

* On every remaining block at most $d(d-1)$ positions are marked by the chosen tests, as shown in [the polynomial calculation](assignment.md#3-which-vertices-a-sender-marks). The block has no pins. Its surviving independence number is still $m$.
* Each unrequested unit has an unmarked coordinate. On an ordinary slot taking that coordinate there is a surviving representative, by the request thresholds. For each active slot take the free coordinates of its incident units. All such units are unrequested because the corresponding group is active. For a port also take the free coordinate of the destination's unit 0, which is unrequested since the relay has no pins.
* All these variants are available. The relays used have no pins. Each assigned sender has fewer than $L_i$ pins, a surviving array choice, all required test and bit values, and a choice of input undamaged in all its forwarding labels. Choosing the free coordinates changes no bit or test value.

Every ordinary unit requested was in a group which is now in ordinary mode. Thus precisely one unit of the baseline $A$ is lost for each distinct requested pair, including all $m$ for a block with a pin. There is exactly one gain for each of those pairs. The resulting independent set has size $A$ and avoids the pins. This proves the amplification lemma. $\square$
