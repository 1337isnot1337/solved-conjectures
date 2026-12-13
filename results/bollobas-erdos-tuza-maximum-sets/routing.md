# Checking distinct targets with a network

This is the routing part of the [amplification proof](amplification.md). It uses the random intermediate vertex idea of [Valiant and Brebner](https://doi.org/10.1145/800076.802479). We give the network argument here, including the effect of arbitrary deletions. The second part shows how to force distinct messages in a graph while allowing **any** subset of the checking vertices to be omitted.

## 1. Routes after deletions

Let $M=2^t$ with $1\le t\le Q$, let $R=Q^2$ and suppose $Q$ tends to infinity. There are $2t+1$ columns numbered from 0 to $2t$. A position is a column and a $t$-bit address. Each position has $R$ copies except that inputs and outputs have one copy. Every step can keep the address or flip a particular bit, with the bit numbers taken in order

```math
 1,\ldots,t,1,\ldots,t .
```

A step can go to any copy at the chosen next position.

**Lemma.** After forbidding at most $H$ positions, one can exclude at most $4H$ inputs and at most $4H$ outputs so that **every** partial matching from the remaining inputs to the remaining outputs admits simultaneous routes avoiding the forbidden positions and sharing no copies.

For an input $u$ and output $v$ take a uniform address $z$ in the middle column. Go from $u$ to $z$ and then to $v$, writing successive bits of the destination of each half. For uniform independent $u,z$ the address in any given column of the first half is uniform. Thus summing over $u$ the probability over $z$ of encountering a forbidden position in that half gives at most $H$. Exclude inputs for which this probability exceeds $1/4$. Do the same for the second half with $v$. This proves the stated bounds on the exclusions, counting the middle column in both tests.

Now fix any partial matching on the remaining ends. For each matched pair independently choose $z$ conditioned on avoiding all forbidden positions. The conditioning event has probability at least $1/2$. Before conditioning, the sum over the matched inputs of the probabilities of visiting a particular first-half position is at most 1, by the same uniformity calculation and distinctness of inputs. For the second half use distinctness of outputs. Thus after conditioning the expected load at each position is at most 2. The indicators for different routes are independent. The probability of load at least $R$ is at most $(2e/R)^R$, by summing the probabilities of all $R$-fold intersections and using $R!\ge(R/e)^R$. There are at most $(2Q+1)2^Q$ positions. For large $Q$ the union bound tends to zero, so give the routes different copies wherever necessary. At each end the load is at most one by the matching condition. This proves the lemma.

## 2. Graph conventions

A **slot** is a clique, with a label on each vertex. A label can have several representatives. The choice of an independent set selects at most one vertex of each slot. We enforce any specified pairwise compatibility rule by putting edges between incompatible vertices.

A **group** has ordinary slots and active slots, with all edges between these two modes. Ordinary slots within a group have no edges to each other. We call each ordinary slot a unit. A group is **full** if every active slot is used. There are two kinds of groups.

* A sender has $b_0$ ordinary slots and $b_0+1$ active slots. Its full use gives a gain of one and an integer message identifying one target. It has an outgoing slot, called its port, among the active slots. The [assignment construction](assignment.md) specifies its other active slots.
* Each copy in the network is a relay with $b_0$ ordinary and $b_0$ active slots. Its full use has zero gain. It has one active bit slot for each message bit. A nonterminal relay has a port. Output relays instead have additional active slots for the comparisons in Section 4.

The number $b_0$ may differ between groups. It is fixed by counting the active slots. Padding by slots with a single label is allowed. The message length is a common $O(Q)$ bits, using leading zeros.

## 3. Passing messages

A port label specifies a destination relay. A sender has a private set of admissible inputs, disjoint from those of all other senders. A relay port has the choices of a single network step, including the next copy. Impose the following rules.

1. Two selected ports cannot specify the same relay.
2. A port to a relay forbids the ordinary slot numbered 0 of the destination, defined below. Such a relay will be called *triggered*, even if the group sending to it is incomplete.
3. If both the sending group and the destination are full, their messages must agree.

For the third rule include an active slot for each bit in the sending group carrying a pair (destination, bit). Require agreement with the port on the destination and with the corresponding message bit in the group. Compare the bit with that bit of the indicated relay by an edge for disagreement. Thus no rule tests three vertices at once. No additional outgoing choices are required at an output.

Starting at every full sender, follow its selected port. At a full relay continue with the same message. Stop at the first relay which is not full, or at a full output. These paths cannot merge because of rule 1 and the order of the columns. In particular, each path of the first kind ends at its own triggered nonfull relay. Section 5 shows why the gain at its sender can safely be ignored.

## 4. Ordering the outputs

Use the complete binary tree on the $M$ output addresses in their natural order. At an output include, for each strict ancestor, bit slots for a cut value $c$ of the same length as the message $w$. Require agreement of the cuts for that ancestor at every pair of outputs below it. At a left descendant require $w\le c$, at a right descendant $w>c$.

For instance, one slot names the most significant differing bit or equality. At each bit make a slot carrying the pair of bits from $w,c$, checked against their bit slots. Check the pair against the named position, enforcing equality above it and the required strict direction there. In the equality case check all pairs for equality. Allow the equality option just on the left. These constraints use $O(Q^2)$ slots and at most $O(Q)$ labels per slot. The comparison between two output groups only requires bit agreement at common ancestors.

Any two full outputs have strictly ordered messages by their lowest common ancestor. Conversely a set of distinct messages placed in increasing order at any set of outputs can pass all checks. Take the greatest used left message as cut when the left side is occupied. With only the right side occupied, take zero, using **positive** integers for actual targets. In the unused subtrees no cut needs to be chosen.

## 5. Accounting for a failed route

The [marking rule](assignment.md) can make a unit unavailable. Here are the precise effects required. Number the active slots of each group consecutively starting at 1 in an arbitrary fixed order. In a sender number the ordinary slots $1,\ldots,b_0$. In a relay number them $0,\ldots,b_0-1$.

* For an ordinary unit $j\ge1$, unavailability forbids its ordinary slot and active slots $j,j+1$.
* For unit 0 of a relay, unavailability forbids its ordinary slot, its first active slot, and **every port label pointing to that relay**.

The second rule is essential. A triggered relay cannot have unit 0 unavailable, since the incoming port itself would be forbidden.

Suppose $s$ distinct units in a group are unavailable. A sender contributes at most $b_0-s$, with one extra allowed if full. Indeed for $s>0$ there are at least $s+1$ distinct endpoints of the corresponding edges in the path of active slots. A relay always contributes at most $b_0-s$. To see this in active mode, the positive indices exclude their consecutive endpoints, and index 0 by itself excludes at least slot 1. Equivalently, the map from each unavailable index $j$ to slot $j+1$ already excludes $s$ distinct slots.

**A triggered nonfull relay contributes at most $b_0-s-1$.** In ordinary mode slot 0 is missing in addition to the unavailable units. In active mode all unavailable indices are positive, so if $s>0$ use the $s+1$ path endpoints. If $s=0$ use nonfullness.

Consequently every path which fails to reach a full output costs at least one vertex **in addition to** all deductions for unavailable units. At each successful output the distinctness check applies. This argument does not assume that a partial message, port or comparison certificate is consistent.

## 6. Filling the network and counting labels

For a matching as in Section 1, use just the relays of its disjoint routes in active mode, put the same message on each route and put the messages in increasing order at the chosen outputs. Use ordinary mode elsewhere. This obeys the rules above as long as the required vertices are available. The [assembly](amplification.md) handles marks and deletions, including the ordinary units of unused relays.

Each internal relay has at most $2R$ destinations. Each output has the comparison slots above. Thus a relay uses $O(Q^2)$ slots and $O(Q^3)$ labels in total counting the ordinary slots, before the variants for marks. A sender with $4L$ admissible inputs uses $O(Q)$ slots and $O(QL)$ labels for its port and message forwarding. **Only its port** carries the extra mark coordinate for unit 0 of the chosen relay. Bit slots carrying a copy of the destination are used just for agreement. The construction gives each forwarding label one representative per variant. If fewer than $L$ vertices of the group are deleted, fewer than $L$ destinations can have even one such label damaged.
