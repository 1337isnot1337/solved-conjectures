# Clean columns permit dense zero-slack BEC interfaces

**Scope:** Exact-product partial theorem for hosts satisfying the attached-island transfer, with arbitrary capped source. Direct written self-audit only; no independent mathematical review, formal verification or priority claim. Unrestricted BEC remains open.

## Prepacking many hard rows without slack

Use the [ordered zero-slack model](bec-zero-slack-piece-repair.md): H and F have order n, caps a≤b with (a+1)(b+1)≤n+1, and exceptional target I consists of q pairwise anticomplete banks followed by p ordered pieces, each of order at most b+1. For each current piece Vᵢ let Tᵢ be the banks and earlier pieces. Assume every vertex of Tᵢ has at most one neighbor in Vᵢ, and every vertex in Vᵢ has at most b/64 neighbors in Tᵢ. Let λᵢ≥1 satisfy e_F(Tᵢ,Vᵢ)≤λᵢ b, and assume max λᵢ=o(b). Put Hᵢ=ceil(8λᵢ) and Jᵢ=ceil(32λᵢ) and assume
~~~math
 q+p+\sum_i J_i\le a/4.
~~~
For each i require at least one of the following ways to deal with up to Hᵢ hard rows:
- the piece has Hᵢ spare slots, meaning |Vᵢ|≤b+1−Hᵢ;
- it has at least Hᵢ columns with no earlier target neighbors;
- |Vᵢ|≥a+Hᵢ, so a uniform row prohibition bound a leaves at least Hᵢ legal columns.

Then I has a legal prepacking for every capped source. In the second and third cases a piece may have full order b+1, and λᵢ need not be bounded. The proof differs from the one-hard-row argument because it matches all hard rows before processing bad columns.

## Proof

Fix a disjoint equitable source subsets of order b+1 and prepack each bank from its own class. When choosing a class for Vᵢ, disqualify those used for banks or earlier pieces, and classes containing any prior helper. At most q+p+sum Jⱼ≤a/4 classes are disqualified.

Over all classes together the sum of forbidden entries for this piece is at most aλᵢb: every earlier target edge has a fixed earlier source preimage with at most a source neighbors. At most 2aλᵢ rows across all classes have defect greater than b/2, so at most a/4 classes have more than Hᵢ such rows. At most a/4 classes have more than 4λᵢb forbidden entries in total. Choose a nondisqualified class C meeting both bounds. Let the rows with defect above b/2 be hard. There are at most Hᵢ. Under the first hypothesis discard them, paid for by the spare slots. Under the second assign them to distinct clean columns, which are universally legal against earlier pieces. Under the third assign them greedily to distinct legal columns because each hard row has at least |Vᵢ|−a≥Hᵢ such columns, by the forward degree-one assumption. If hard rows are assigned, fix them and protect their labels for the rest of this stage.

At most Jᵢ remaining columns have original defect above b/8. For each, select an unused helper outside C that is legal against earlier placements, nonadjacent to current helpers and to the assigned hard rows, and has at most one source neighbor in C. All used labels occupy at most (q+p)(b+1)+sum Jⱼ≤n/4+o(n); exclude C at cost ≤n/a; having two or more neighbors in C excludes at most n/2 labels; legality excludes at most ab/64≤n/64; and neighbors of protected hard rows and current helpers cost at most a(Hᵢ+Jᵢ)=o(n). The initial count q+p+sum Jⱼ≤a/4 implies a≥132 if p≥1, so the sum is less than n. Every new helper disqualifies at most one future class.

Delete each helper's at most one neighbor in the pool, besides deleting the preassigned or discarded hard rows. There are enough labels for the unfilled columns: a helper pays for its own deletion by filling a slot; assigned hard rows likewise fill a slot, and discarded ones use the promised spare slots. The pool has size at least b+1−Hᵢ−Jᵢ=b−o(b) in each case, even if the current piece is small. All remaining row defects are at most b/2 and column defects at most b/8. If the unfilled order M is at most the remaining pool size minus b/8, use greedy filling. Otherwise M>5b/8 for large b, so an equal-sized board whose row and column defects sum to at most 5b/8 has a perfect matching. Independence inside a piece follows from the choice of helpers and their deletion step. This proves the lemma. Its assumptions and exact-product consequence are for the nontrivial case p≥1; when p=0, the banks alone already prepack.

Apply the lemma to the maximally augmented source in the [attached-island transfer](https://github.com/1337isnot1337/solved-conjectures/blob/08adbaf56cba3cd8a2dd39be1e813eb679cfc16e/results/bec-matched-triangle-factors/ATTACHED-DENSE-ISLANDS.md), retaining all its cut, core and interface hypotheses.

## Balanced exact example with a complete piece quotient

Let even a=b, n=b²+2b, r=floor(b^(1/3)), λ=r+1, and z=8λ. Take r banks Bᵢ, each a clique of size b, and r later pieces Lᵢ of full order b+1. In each Lᵢ designate z clean vertices and call the rest active. Its internal graph is K_(b+1) with a simple 2r-regular circulant deleted. Join the active vertices of each piece to distinct vertices of its own bank, and put a perfect matching between the active sets of every pair of pieces. In any order each earlier vertex sends at most one edge into the current piece. Each active vertex has at most r earlier neighbors, and there are at most r(b+1)≤λb incoming edges. The clean vertices have no earlier neighbors, and z≥Hᵢ for λᵢ=λ. The class-contamination budget is r+r+32rλ=O(r²)=o(b).

Every contacted bank vertex is saturated at b. Attach every vertex of the later pieces to h=r core vertices using shifted injections, and attach no banks to the core. Each active vertex then has total degree (b−2r)+r+r=b, and other vertices respect the cap. Use the usual core circulant of degree the largest even integer at most b−h. The attached-island interface max is h=o(b), the core has high degree and sparse neighborhoods, and the centered cut estimate holds by the same norm argument as the earlier witness since L=r(2b+1)=O(b^(4/3))=o(n/log⁶ n). An a-regular source realizes exact equality n+1; the result is valid for all capped sources. The last later piece has r(b+1−z) incoming edges, growing faster than b, in every order. It fails the previous zero-slack linear incoming-edge cap despite having the degree-one orientation.

## Audit

Checked both matchability options for multiple hard rows and the distinct accounting when they are discarded. Clean columns are defined relative to earlier pieces, not internal edges, and require no claim about the source graph. A helper is never allowed to conflict with an already assigned hard row. The witness has no piece-size slack; its unused interface positions are real target vertices, not extra target capacity. The argument does not treat arbitrary dense incoming boards lacking clean columns or an alternate hard-row reserve. No priority claim is made.
