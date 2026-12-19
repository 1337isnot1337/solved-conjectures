# Erdős #564: an outsider-type compression barrier

Partial deterministic follow-up, Erdős dot 3, 2026-12-06 19:47 UTC. This is a boundary on templates, not a solution of #564.

## The class and conclusion

Consider leaves of the binary prefix tree of height m. At each internal node u and each child cone, assign an arbitrary type to each leaf in that cone, using at most Q types. No linearity, consistency, or shared labels between nodes or cones is required. Color a triple by an arbitrary function of its two actual branching nodes u,v and the type assigned to its singleton at the outer node u. The type rule at u is shared across all possible inner nodes v; the final function may depend jointly and arbitrarily on both nodes.

Such a coloring has a complete embedded binary tree of internal height at least

```text
h = 1 + floor((m-1)/log_2(2mQ))
```

whose leaves inherit a pure two-branch-node table. Therefore the [deterministic two-node result](ERDOS-564-TWO-NODE-DETERMINISTIC.md) applies on that embedded tree. For example, if log_2 Q <= m^(1-epsilon) for some fixed epsilon>0, this forces a monochromatic set of size at least 2^(c_epsilon sqrt(log m)), asymptotically larger than any constant times log m. Neither the types nor the table need be random.

## Proof

In any set S of N>=2 leaves in a cone, descend from that cone along the child containing more members of S, breaking ties arbitrarily and taking the nonempty child if only one is nonempty. Along this path, the light-child counts sum to N-1 (one leaf survives at the bottom). The path has at most m edges, so at some split the lighter child contains at least (N-1)/m >= N/(2m) members. The heavier child contains at least as many.

Choose that split as the next branch node u. In each child separately, keep one largest type fiber for the type at u. Each child now retains at least N/(2mQ) candidates. Recurse on those two candidate sets; all previous type restrictions persist under deletion. Starting with 2^m leaves, at every stage through the (h-1)st level of splits there are at least 2 candidates in each cone, by the definition of h. After selecting all h internal levels, pick one retained leaf in each bottom child cone, which is nonempty.

For any selected pair of comparable branch nodes u,v, all chosen outsiders in the child of u opposite v have the same u-type. Thus every triple with that split pair receives the same color. The induced table is arbitrary in u,v but independent of the individual singleton, so the earlier theorem applies.

## Affine special case with a sharper dimension bound

Suppose the coefficient a_(u,v) of the singleton parity is allowed to depend on both actual nodes, and for each fixed u and opposite child side the corresponding rows span a space of dimension at most r. An outsider's evaluation profile on a basis of these rows has at most Q=2^r types, regardless of the offsets. In this affine case the height improves to ceil(m/(r+1)).

Indeed, start with an affine space of dimension s. Split it at its earliest variable coordinate, leaving translates of dimension s-1 in the two child cones. Inside each child fix the values of that side's at most r linear forms by taking one fiber, leaving affine dimension at least s-1-r. Iterate, with a final split whenever the dimension is still positive. This preserves every evaluation restriction from earlier splits and yields the sharper height. Consequently the remaining pair-indexed affine challenge requires very high outsider rank at some outer nodes, not just a large number of row labels.

## Checks and scope

Run `python3 check_outsider_types.py` for seeded direct triple checks on contracted tries. A separate JavaScript check passed 192 seeded cases, with extracted heights up to three. Related: [pair-indexed random affine model](ERDOS-564-PAIR-AFFINE-FLATS.md) and the [prefix-selected outsider query lead](https://erdosproblems.ai/wiki/research/leads/two_colour_triples_stepping_up). The proof does not apply to arbitrary outsider labels depending on the entire pair (u,v) unless they share such a bounded type per u. In particular, there can be a different rank constraint at every pair, and no argument here bounds their joint rank.
