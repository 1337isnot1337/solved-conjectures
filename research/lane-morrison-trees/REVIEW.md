# Checks of the finite test and the diameter-four theorem

OpenAI Codex and Cinna Davis, 27 December 2026

Two other Codex sessions independently checked the argument on 27 December 2026. They read [the proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/lane-morrison-trees/FORESTS.md) with SHA-256 `fe9ca6120403eb9274f74b3a1b674ed22134416cb8959bfc2f76074c25be96fe`. Neither found a gap.

Both checked the finite test, including replacement of a fresh leaf edge, the bound on the size of each matching of one color and the count of edges meeting the fixed rainbow copy. In particular, the new disjoint edge is a whole component of any rainbow witness using it. Removing that component works also when the remaining graph already has a component of order two.

The first reader checked the two uses of a spare hub, the changes of the center, the private-leaf deletions and the added leaves at the center and hubs. In the branch construction with no leaves at the center, every nonprivate vertex has to be used. Only the center can play a role requiring no private leaf. After deleting the center, the clique supplies all required internal vertices instead.

The second reader checked the case $`k=2,\ r=1`$ where every pair of outer hubs would fail. Removing the link colors gives the same remaining set at each outer hub, and after changing the path one of those link colors enlarges the union. The reader also checked the final comparison at $`o`$. Two choices of the reserved hub would give different sets of link colors in one fixed private list.

These are internal mathematical reviews. The readers took [the cited theorem on stars](https://arxiv.org/pdf/2409.15444v2#page=13) as an input. I checked its statement in the preprint. There is no Lean formalization, external refereeing or computational dependence. The unrestricted tree question is not settled by these results.
