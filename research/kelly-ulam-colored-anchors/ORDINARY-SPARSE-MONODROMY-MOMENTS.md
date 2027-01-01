# Sparse and short-signature monodromy reconstruction

1 January 2027. Follow-up to [ORDINARY-FOLDED-JOINT-MONODROMY.md](ORDINARY-FOLDED-JOINT-MONODROMY.md), for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). Under the same deck-recognized equitable matching-core hypotheses, this reduces joint word costs by conditioning on the support of individual generators, and gives arbitrary-order, arbitrary-cycle-rank special cases using only a constant number of short generator words per test. Not a general resolution; written self-audit only, no independent review or priority claim.

## 1. Conditioning on moving points

Keep the normalized tuple $(P_i)_{i=1}^s$ on an $m$-element fiber, using right action notation $a\cdot w$ for a word. Write

$$I_w(a)=\mathbf1_{\{a\cdot w=a\}},\qquad S_i=\{a:I_{P_i}(a)=0\},\qquad b_i=|S_i|.$$

Each $b_i=m-\operatorname{tr}P_i$ is known as soon as the single generator's fixed count is known. For any finite word list $\mathcal W$ and $J\subseteq\mathcal W$, the moment of its Boolean fixed signature within $S_i$ is

$$\sum_{a\in S_i}\prod_{w\in J}I_w(a)
=f(J)-f(J\cup\{P_i\}),$$

where $f(J)$ is the count of points fixed by all members of $J$. No negative weighted indicators need to be represented directly in the graph; both counts on the right are joint fixed tests from the preceding folded-pattern construction.

For $b_i>0$ put $t_i=\lfloor\log_2 b_i\rfloor+1$. The elementary Boolean trade bound proved in the preceding note implies that the signature multiset on $S_i$ is determined by these conditional moments through degree $t_i$, since its positive difference mass could be at most $b_i<2^{t_i}$. Thus only sets of at most $t_i+1$ words need be jointly fixed, and **one** of the words can be required to be the generator $P_i$. If $b_i=0$, its conditional multiset is empty without further tests.

If $\mathcal W$ contains all generators, these individual support-conditioned multisets determine the entire $m$-point signature multiset. Indeed for any signature with a zero at generator $i$, its population equals its population within $S_i$, which is known. All points fixed by every generator are fixed by all words, so the only remaining signature is the all-ones signature, whose population follows from the total $m$. This argument counts a chosen signature once, not once per support in which it occurs.

Consequently, taking $\mathcal W$ to be all reduced words of length at most $2m-1$ still determines simultaneous conjugacy by the preceding rooted-orbit proof, but the required maximum joint order can now be

$$2+\lfloor\log_2(\max_i b_i)\rfloor$$

instead of $1+\lfloor\log_2 m\rfloor$, whichever is smaller. More precisely the conditional approach only needs each $i$'s own $t_i$ test words plus $P_i$. This can be a substantial budget reduction for large fibers with sparse generator motion. If every generator is identity, the tuple is known directly. The length bound is unchanged for this general variant.

## 2. Short distinguishing signatures and generator transitions

Let $\mathcal W_0$ be any fixed short word family containing the generators. Put

$$\sigma_0(a)=(I_w(a):w\in\mathcal W_0).$$

Suppose the entire signature multiset is reconstructible by Section 1 (or the unconditioned trade criterion), and that these signatures distinguish all points moved by at least one generator. This condition is recognized by the reconstructed multiset: each signature that has a zero generator bit must have multiplicity one. Globally fixed points may remain indistinguishable.

For a given generator $P_i$ use the larger family

$$\mathcal W_i=\mathcal W_0\cup\{P_i w P_i^{-1}:w\in\mathcal W_0\}.$$

The fixed status of $P_i w P_i^{-1}$ at $a$ is the fixed status of $w$ at $a\cdot P_i$, by the action convention. Thus the joint signature in $\mathcal W_i$ gives precisely the ordered pair

$$(\sigma_0(a),\sigma_0(a\cdot P_i)).$$

Reconstruct the multiset of these pairs **on $S_i$ only**, using the conditional moments of Section 1 for $\mathcal W_i$ and $t_i$. Both endpoints are moved by $P_i$ (its support is invariant under it), hence both are uniquely named by their $\sigma_0$ signatures. This recovers the full permutation on its support exactly. On the other signatures it is the identity, and the globally fixed points are separate singleton orbits. Doing this for every generator gives the entire normalized tuple up to simultaneous conjugacy.

Thus if the signature family uses words of length at most $d$, no words longer than $d+2$ are needed, regardless of $m$ or orbit diameter. The recognition and transition tests require at most $t_i+1$ words per joint fixed count, with one word the conditioning generator. In particular one can try the signatures consisting only of generator fixed bits: if they separate all moving points, length-three words suffice. This is not an assertion that such a family separates every permutation action (regular actions, for example, may have no such distinction with short words). The earlier general bounded-word theorem handles repeated stabilizer signatures using orbit types instead.

## 3. Transposition monodromy: triple generator tests suffice

Suppose that the single-generator counts show every $b_i$ is zero or two. The tuple consists of identities and transpositions, a recognizable condition: a permutation with exactly two nonfixed letters swaps them. Use $\mathcal W$ consisting of just the generators. For nonempty $S_i$ we have $b_i=2$, so $t_i=2$. The conditional multiset of generator fixed signatures on $S_i$ is determined by single, pair and triple common fixed counts of generators, with no longer words. Recover the full signature multiset as in Section 1.

Align the $m$ points of two tuples by any bijection preserving these generator signatures and their multiplicities. Each transposition is uniquely determined by its two-element support, and this bijection takes each support to the corresponding one. Thus it conjugates every generator at once, even if some signatures repeat. This proves:

**Transposition criterion.** For any number of letters and any number of named generators, if every generator is an identity or transposition, the common-fixed counts of all single generators, pairs and triples determine simultaneous conjugacy within all permutation tuples of the same degree. The hypothesis is itself certified by those data, not imposed on an unknown competitor.

In the graph reconstruction setting this means that only bouquets of at most three fundamental base loops need fit the folded cost test of the preceding note. Neither their number of repetitions nor generator-word length grows with $m$. The transposition support graph can have an arbitrary pattern of intersecting edges and repeated named transpositions; no triangle/star exception or line-graph recognition assumption is needed, because the triple intersection information is retained.

For example individual transposition characters reveal only whether a generator is identity or nonidentity, not whether two of their support edges meet. Pair counts distinguish their intersections, and the triple counts distinguish arrangements such as three pairwise-intersecting edges with a common center versus a triangle of edges. No equal-deck counterexample is suggested.

## 4. Disjoint supports: separate short cycles suffice

Another condition recognizable with only pairs of generators is that their supports are pairwise disjoint: by inclusion-exclusion,

$$|S_i\cap S_j|=m-f(\{P_i\})-f(\{P_j\})+f(\{P_i,P_j\}).$$

If all these intersections vanish, the simultaneous conjugacy type is determined by the cycle type of each restriction to $S_i$ and the number $m-\sum_i b_i$ of globally fixed points. Indeed each generator acts only on its own support, so separate conjugacies of these disjoint restrictions glue into a common conjugacy. The condition is checked for every candidate by the same pair counts.

To recover the cycle types of the restrictions, for each $i$ it is enough to know $\operatorname{tr}(P_i^j)$ through $j=\lfloor b_i/2\rfloor$ together with the known $b_i$. Subtract the $m-b_i$ fixed points off the support, recurse on divisor sums for the short cycle counts, and note that at most one larger cycle remains, its length given by the remaining number of letters. If $b_i=0$ no count is required; the impossible $b_i=1$ does not arise. When $b_i=2$ the single generator count already suffices. This works for arbitrary permutations on those disjoint supports. It removes all mixed longer words, and allows the lap budget to depend on moved rather than total fiber size.

## 5. Bringing the tests back to the ordinary vertex deck

Under the named equitable quotient and matching-core conditions of the preceding file, each word is represented by the corresponding fundamental closed base walk. For each required joint count, form its common-root bouquet, fold duplicate next-class edges, and prune nonroot leaves as described there. A folded positive-indicator cost less than $n$ (or the sharper quotient-conditioned full-walk class palette cost) reconstructs the count by Rutz's weighted homomorphism lemma. All decisions in Sections 1–4 depend only on such counts. In particular:

- If all single, pair, and triple generator bouquets fit and the counts show identities/transpositions, then the graph is reconstructed after extending through the uniform-fiber trees.
- If the support-disjoint pair tests and individual power loops through the stated support-dependent cutoffs fit, reconstruction follows by Section 4.
- If a chosen short word family with its support-conditioned tests fits and moving-point signatures are unique, add just the transition conjugate tests of Section 2. This gives a deck-recognizable sparse or short-signature criterion, not requiring globally discrete full walk rows.
- For unrestricted monodromy, Section 1 reduces the joint order when support sizes are small, though the general length and folded pattern budget can still be large.

In each case reconstruct the normalized core up to class-preserving simultaneous conjugacy, extend the core labels through attached uniform-fiber trees, then restore the saturated blocks. There is no independent hypothesis on the monodromy tuple of a deck mate: the fixed data force the stated recognition property or the same signature distribution. The precondition that the named equitable quotient itself is reconstructed remains essential.

## 6. Attribution and audit

The prior [Ghorbani–Kamali–Khosrovshahi–Krotov minimum trade volume](https://arxiv.org/abs/1810.02296) is the explicit Boolean moment input (proved directly in the preceding file). Fixed-set marks and simultaneous permutation conjugacy are classical; transpositions have unique two-element supports, and the coset/Schreier covering and folding foundations are Gross–Tucker and Stallings, credited in the preceding file. The weighted ordinary-deck count input is Rutz's pinned Section 2 lemma, likewise credited. The new combination is conditioning the ordinary-deck monodromy tests on known moving sets and using the short-signature transition reconstruction and triple-generator special case. Targeted searches for transposition-support graphs, simultaneous conjugacy, and graph-covering voltage methods found classical adjacent ideas but no verified identical ordinary-deck certificate. No priority claim.

Audit: the support indicator is the complementary fixed bit, so every conditional moment is exactly a difference of two positive joint tests. Within $S_i$ positive difference mass is at most the actual $b_i$, giving the strict trade threshold. Signature reconstruction counts each nonzero generator-move pattern once by choosing an index where it moves; all remaining points are globally fixed. For right actions, the conjugate word $P_i w P_i^{-1}$ gives exactly the target signature after applying $P_i$. A moved point cannot be sent to a fixed point of that same permutation. A transposition is forced by its support including in repeated-signature cases. All graph count budgets and word-folding restrictions remain as in the preceding file. This result is structural partial progress, not a solution of general Kelly–Ulam.
