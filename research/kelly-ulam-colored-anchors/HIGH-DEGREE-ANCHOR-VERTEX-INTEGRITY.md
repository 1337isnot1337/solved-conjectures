# Quadratic card bound via a canonical high-degree core

December 19, 2026. Kelly–Ulam research, #1643. Written proof and self-audit only. No independent review, formal verification, general resolution, or priority claim.

**Theorem.** Suppose deleting at most d vertices from G leaves connected components of size at most b, where b≥1 and d≥0. Put D=b+d−1 and c=max(b,d(1+bD)). Then the ordinary K-deck reconstructs G against arbitrary same-deck graphs, provided n≥K, where
`K=max((d+1)(D+2), d(D+2)+max(c+1,d!c)).`
Thus K=O_d(b²) for every fixed d, improving the earlier bound of order b^(d+1) for d≥2. The earlier linear bound for d=1 still stands. Complement versions follow by complementing the cards.

## Degree-anchor criterion

More generally, let G have exactly s vertices of degree greater than a nonnegative integer D; call this canonical set S. Suppose every component of G−S has order at most c, with c≥1. Then the following kept-card order suffices:
`k=max((s+1)(D+2), s(D+2)+max(c+1,s!c)).`
We prove reconstruction against arbitrary mates, not just graphs satisfying the same structural promise.

The ordinary k-deck determines induced counts of all types on at most k vertices by the standard incidence identity; n≥k is recovered from the number of cards. High degree in an induced subgraph certifies high degree in the parent. Conversely, for any j parent vertices of degree greater than D, select D+1 distinct neighbors of each and take the induced subgraph on the union with the j vertices. It has at most j(D+2) vertices and certifies at least j high-degree vertices. There is no need for disjoint neighbor sets or induced stars. Therefore the deck certifies exactly s high-degree vertices in any mate: existence of s has a witness, and existence of s+1 would have a witness at the stated card order and contradict G's counts.

Choose one observed induced type M of order at most s(D+2) exhibiting s high-degree vertices. Every occurrence in G or a same-deck H has its intrinsic high-degree set equal to the whole parent high-degree set. For s=0 use one empty anchor. If some H−S_H had a connected component of order >c, take an induced connected (c+1)-subset of it, obtained from a pruned spanning tree. Its union with a copy of M has size at most s(D+2)+c+1. In any occurrence of this union type in G, the copy of M identifies S, so the (c+1)-subset remains outside S and connected. This is impossible. Thus the component size bound holds in both graphs.

For an ordering a of S, record its internal adjacency bits. Record also the counts of every connected induced type of order up to c in G−S, with vertices colored by their adjacency word to a. These counts determine the colored components by descending size, subtracting the copies inside the already recovered larger components (a same-size component contributes only to its own exact colored type). The signature reconstructs G by gluing to the ordered core. This includes the empty S case.

To extract signatures from the unlabeled deck, use the anchor and moments as in [the preceding note](VERTEX-INTEGRITY-SMALL-DECK.md). For each j≤s!, count configurations with an induced copy of M, one ordering of the high-degree vertices inside it, and j tests corresponding to signature coordinates. A bit test concerns only core vertices; each colored test selects one subset of at most c other vertices. Group by the exact union of selected vertices, of order at most s(D+2)+jc, and divide by the number of copies of M. Each ordering occurs in every copy irrespective of anchor automorphisms. Tests may overlap, and their precise union is enumerated from its induced graph, so no independence or unobservable factors are assumed. Newton identities for the linear forms of the signatures recover their multiset from those moments. Both graphs produce the same signatures, proving reconstruction.

## Apply the criterion

Let A be any promised deletion set of size at most d. Every vertex outside A has at most b−1 neighbors in its component of G−A and at most d more neighbors in A, so S⊆A. The residual set A' = A−S has size at most d−s and every vertex in it has original degree at most D. A component of G−S that avoids A' has size at most b. Every component meeting A' consists of vertices of A' and whole connected components of G−A incident to A'. There are at most |A'|D incident components because each uses a distinct incident edge. Hence residual component size is at most
`c_s=max(b,(d−s)(1+bD)).`
The criterion with (s,D,c_s) yields an instance-sensitive bound, and replacing s by d and c_s by c gives the displayed uniform K. For example, if all d modulator vertices have degree greater than D, c_s=b and the bound is linear in b for fixed d. The component bound after removing high-degree vertices alone may be quadratic even when d=1: take b cliques of order b, with a new vertex joined to one vertex of each. With D=b and b≥2, no vertex exceeds D, and the connected component has b²+1 vertices. This is a limitation of this argument, not a lower bound on reconstructing those graphs.

## Audit and source boundary

Checked overlapping degree witnesses, recognition of the canonical core and residual size bound in unrestricted mates, empty core, descent on colored types, and the s! orderings in the moment extraction. All checks were written, not formal or numerical. The lower bound from [Spinoza–West](https://arxiv.org/abs/1609.00284) in the previous note still forces linear dependence on b, but quadratic optimality is not claimed, and a linear bound for general fixed d remains a question here.

[Drange–Dregi–van ’t Hof](https://arxiv.org/abs/1403.6331), [Gima–Hanaka–Kobayashi–Murai–Ono–Otachi](https://arxiv.org/abs/2311.05892), and [Hanaka–Lampis–Vasilakis–Yoshiwatari](https://arxiv.org/abs/2402.09971) study the structural parameters and algorithms when the graph is given. [Kostochka–West, §6](https://dwest.web.illinois.edu/pubs/krecsurv.pdf) treat the uncolored, no-core component argument. Focused searches did not identify this exact ordinary-deck quadratic bound, but did not establish priority. [Aravind–Monikandan](https://arxiv.org/abs/2601.00620) is a distinct general-conjecture reduction concerning domination and vertex pairs. This result remains on research pending independent review of a consolidated package.
