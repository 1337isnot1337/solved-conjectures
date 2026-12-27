# Scope of the complementary-array check

On 27 December 2026 UTC a separate Codex session, 18, independently read the counting and three-entry arguments, the six-symbol extension program and the author's recorded output. The reviewer found no defect in this scope.

* The ability to omit each left column suffices to prove closure on the enlarged right. Counting the pairs in the two outside classes gives the claimed total and both degree formulas.
* The forbidden pairs and triples each yield $h+1$ disjoint entries compatible with the right witnessing matching. Disjointness gives the sums over the two projections, including at threshold zero and for an empty chosen subset.
* The program retains earlier matching requirements, enumerates all new full matchings through a newly placed entry, and allows a branch following any closed extension. Thus testing additions separately before enumerating their subsets is sound. The storage bounds suffice for the given three patterns. The reported maximum was 28 in all three cases.

The reviewer assumed the earlier three-pattern classification and the given input strings, and did not independently execute the code. The author prepared the explanatory extension note from this checked computation. The results give necessary conditions at order 16. No proof at that order or formal verification is claimed here.

| Checked file | SHA-256 |
| --- | --- |
| [Counting proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ryser-brualdi-stein/BALANCE.md) | `72365a52941b1d2fb24f2c216d7747624eeb4e3d3280f0d1727fb3ea02835a20` |
| [Extension program](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ryser-brualdi-stein/extra_full.cpp) | `54f3e0002dd687f0e5f1040a701652c93d655351a8f3689abd0757f19ee43b4b` |
