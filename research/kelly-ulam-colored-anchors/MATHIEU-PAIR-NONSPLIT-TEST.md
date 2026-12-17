# Kelly–Ulam: a sharp simple-factor threshold that does not yield a graph

**2026-12-17 · Issue #1643 · Restricted research result.** For every t≥10 there is a faithful permutation group on t+10·binom(t,2) vertices with natural alternating port action, a nonsplit port extension, and kernel consisting of one orbit of binom(t,2) nonabelian simple factors. This attains the [simple-factor splitting threshold](SIMPLE-FACTOR-LIFT-BARRIER.md). But every permutation of the ports extends into the 2-closure of this action. Thus it cannot supply an even-only graph on those vertices. The obstruction also holds with any common faithful action of the local group in place of its 10-point action.

## Local nonsplit extension

Use the classical twisted Mathieu group M10 on the projective line over F_9. In projective semilinear notation its elements are [A]φ^ε, where φ is the field involution and ε is 0 for square determinant and 1 for nonsquare determinant. Scaling A does not change determinant parity, and the involution preserves it, so these elements form a subgroup. The map ε has kernel T=PSL(2,9), a nonabelian simple group. The projective-line action is faithful: fixing the points infinity, zero and one forces the projective linear part to be the identity, and φ moves points outside F_3.

No element with ε=1 has square equal to the identity. Otherwise Aφ(A)=λI for a nonzero scalar λ. Conjugating by A shows φ(A)A=λI; applying φ to the first equality shows φ(A)A=φ(λ)I. Thus λ∈F_3 and λ²=1. Taking determinants gives dφ(d)=λ² for d=det(A). But φ(d)=d³, so for nonsquare d∈F_9* the left side is d⁴=−1. This is impossible. In particular the outside coset contains no involution.

## Pair fibers and nonsplitting

Index auxiliary fibers by unordered pairs of ports, and choose an order on every pair. Let ε(q,i) indicate whether a permutation q carries the chosen order on pair i to the opposite of the chosen order on q i. This order-change bit satisfies ε(qr,i)=ε(q,r i)+ε(r,i) modulo two.

Let W consist of all permutations with arbitrary q∈S_t on the ports, carrying fiber i to q i by an element f_i of M10 with parity ε(q,i) under the preceding local quotient. Fiber labels are independent: for each i any element of the specified coset works. The arrow composition rule and the bit identity show W is a permutation group. Surjectivity to S_t follows from the two nonempty cosets. Let E be the preimage of A_t in W. Its kernel is the direct product of the T actions on the individual fibers; A_t acts transitively on the factors. Faithfulness follows from the port action and the faithful local permutation action.

If E→A_t had a section, take q to be a product of two disjoint transpositions and i to be the two-set of the first one. The section would send q to an involution preserving i as a set. Its restriction to that fiber would have square 1 and parity 1 because q reverses the two ports of i. This contradicts the local calculation. Hence the port extension does not split.

## Full symmetric action in the 2-closure

For any w∈W and any ordered pair of vertices x,y, mark the port itself for a port vertex, and its indexing two-set for an auxiliary vertex. At most four ports are marked. Choose an even α agreeing with the port action of w on all marked ports, by composing on the right with a spare transposition if necessary. For each marked fiber, α carries it to the same target fiber with the same order-change bit as w. Choose exactly the same local arrow as w on those fibers and choose any allowed arrows on all other fibers. This gives an element of E agreeing with w on x and y. Thus every W element preserves every ordered-pair orbit of E. An E-invariant graph has adjacency a union of such orbits, so W acts by graph automorphisms and supplies odd port permutations.

## Scope and attribution

The local group is classical; see [Tits's semilinear description](https://www.numdam.org/item/SB_1969-1970__12__187_0.pdf) and the broader [Lucchini–Menegazzo–Morigi complement study](https://www.research.unipd.it/handle/11577/2459926). [Guralnick–Liebeck](https://arxiv.org/abs/1710.10838) already construct quadratic-degree nonsplit alternating extensions with different kernels. The exact tight threshold here counts simple factors, not the minimum permutation degree over all kernels. The negative graph test uses both the independence of the fiber arrows and the spare ports; it does not rule out other permutation actions of E or correlated nonabelian kernels. The selector motivation follows [Ivanov](https://arxiv.org/abs/2608.11930v1) on strong deck overlap. Written self-audit only; no independent verification or priority claim. Ordinary Kelly–Ulam remains open.
