# A non-elementary group without nontrivial uniformly recurrent subgroups

**Compact subgroups.** [Caprace, Goffer, Lederle and Tsankov, Corollary 1.3](https://arxiv.org/pdf/2210.16297v2#page=2) show that the union of any uniformly recurrent subgroup consisting of compact subgroups lies in a compact normal subgroup. In a noncompact topologically simple group this leaves only the trivial subgroup in the compact case. The construction here also has to rule out proper nontrivial uniformly recurrent subgroups with noncompact members.

Status: two independent sessions have read an earlier text (SHA-256 `3082f861499deacde9dd5f460bba96fb4999065f398a29d7591ac4537a43d8aa`) and found no gap. Since then Remark 4 and one sentence in Step 5 of Section 4 have been made more precise. Tracking issue: https://github.com/1337isnot1337/solved-conjectures/issues/3408 .

[Problem 9.5](https://arxiv.org/pdf/1801.05187#page=8) of Caprace and Monod is about totally disconnected locally compact groups $`G`$ such that $`\{1\}`$ and $`\{G\}`$ are the only minimal closed invariant sets of closed subgroups. Are they all elementary in Wesolek's sense? Le Boudec and Matte Bon mention the same question [on page 3 of their paper](https://arxiv.org/pdf/1709.06733#page=3).

The answer given here is no. For every prime $`p\ge5`$ there is such a group $`S`$ that is topologically simple and has a closed subgroup with quotient $`\mathrm{SL}_2(\mathbb Q_p)`$. The first sentence of the problem, which asks for a characterisation, is not covered.

[PROOF.md](PROOF.md) contains the argument. It uses the wreath powers and the limit from [the proof for Caprace–Monod Problem 9.3](../simple-elementary-groups-rank/PROOF.md). There is no computation.
