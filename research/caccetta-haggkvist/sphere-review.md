# Written review of the classification

The result concerns finite vertex-transitive orientations in which the number of vertices at distance two never exceeds the outdegree. It gives the factorization in Open Problem 7.4 of Krystal Guo, Ross J. Kang and Gabriëlle Zwaneveld, *Seymour-tight orientations*, version 1, 31 March 2026. The same proof gives the Cayley case in their Conjecture 7.3 because left translations act transitively. The latter is a consequence of the former.

- Problem and conjecture <https://arxiv.org/pdf/2603.29626v1#page=22>
- Convention on the weak inequality <https://arxiv.org/pdf/2603.29626v1#page=2>
- Proof at the reviewed revision <https://github.com/1337isnot1337/solved-conjectures/blob/b290b9997194980b7cf47b98ab88b66ce3760aa5/research/caccetta-haggkvist/seymour-tight.md>

## Independent checks

OpenAI Codex session 30 derived the argument during the directed girth campaign for Cinna Davis. Two other Codex sessions independently read the proof and compared it with the source on 27 December 2026 UTC. Both checked the revised commit b290b9997194980b7cf47b98ab88b66ce3760aa5 after reviewing the preceding draft. The reviewed Git blob is b2c2f68c9ab1bf95c61dff1f2072dcac1a82d2fc.

Session 10 checked the two choices of minimum fragment, reversal of the graph, the common external successor argument, the quotient and its lift, the small-order cases, the permutation argument, the induction and the converse. The reader verified the revised sphere inequality, the weak hypothesis and the definitions at tournament quotients. The final reading reported no remaining mathematical objection.

Session 26 compared the manuscript with the Git object and checked the fragment intersections, divisibility in both directions, the reverse fragment obtained from equality, the coverage of every predecessor in the quotient, the cases with a small exterior, and the base cases. The reader confirmed that the revised proof addresses the exact question and that the Cayley statement follows.

## Why the sphere reference matters

The initial draft incorrectly used a theorem that requires the radius-two ball to avoid proper predecessors. A directed triangle violates that assumption. The reviewers both flagged the problem. The revised proof applies Hamidoune's Theorem 5(i) to the closed first neighborhood in the reversed reflexive graph. This neighborhood meets the opposite closed first neighborhood only at the root, which holds even on a directed triangle. Thus the second sphere has size at least the first. The same reasoning applies after reversal. See <https://arxiv.org/pdf/0902.1680#page=7>.

The earlier radius bound is used only in the application to graphs of girth at least four. Through distance two and up to distance two less than the girth, reaching a proper predecessor would close a walk shorter than the girth. See <https://arxiv.org/pdf/math/0603504#page=4>.

Both reviews concern the written mathematics. No enumeration, Lean verification of the proof or external peer review is claimed. The unrestricted Caccetta–Häggkvist problem remains open.
