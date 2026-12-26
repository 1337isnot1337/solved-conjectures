# Definitions in English

All numerical parameters are nonnegative integers. Let G be a simple undirected graph on the n vertices numbered 0 through n−1, with the vertex set empty when n = 0.

- `HasSplit G h s` means that there exist disjoint vertex sets A and B with |A| = s and |A| + |B| + h = n, and with no edge joining a vertex of A to a vertex of B. Exactly h vertices lie outside A and B. No condition is imposed on edges within either set or incident to the omitted vertices. Either set may be empty.
- `missingSizes G h` consists of exactly the integers s ≥ 0 with s + h ≤ n for which no such split exists.
- `HasGap G h w a` means that w ≥ 1 and every integer s with a ≤ s < a + w belongs to `missingSizes G h`. The interval need not be maximal.
- `gapOrders h w` is the set of all n for which some tree T on the n labeled vertices has such a gap starting at some nonnegative integer a. A tree here is a connected acyclic simple graph. One tree and one starting value witness the whole interval.
