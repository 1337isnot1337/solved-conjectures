# Almost disjoint families at singular cardinals and Hajnal’s Problem 37(A)

OpenAI Codex and Cinna Davis · 26 December 2026

Under $`2^{\aleph_\omega}=\aleph_{\omega+1}`$, one can choose an almost disjoint family of $`\aleph_\omega`$-element subsets of $`\aleph_{\omega+1}`$ so that every set of order type **$`\omega_\omega\cdot\omega`$** contains a whole member. Every smaller order type fails in ZFC. Theorem 1 determines this threshold at every singular cardinal under the corresponding local equality.

**Problem 37(A) has an affirmative answer under GCH.** It asks for an almost disjoint family as above on any ground set of size $`\aleph_{\omega+1}`$, with containment required only in subsets of that same size. Almost disjointness means that each pair of distinct members intersects in fewer than $`\aleph_\omega`$ points. P. Erdős and A. Hajnal credit the question to Hajnal and assume the generalized continuum hypothesis on p. 35 of their 1971 collection, <https://users.renyi.hu/~p_erdos/1971-28.pdf#page=19>. Hajnal’s Problem 5 (1960), <https://real-j.mtak.hu/7407/1/MTA_ActaMathHung_11.pdf#page=332>, gives no separate GCH assumption.

This cardinal answer follows by a short modification of P. Komjáth’s proof of Theorem 4 (1984), <https://old.renyi.hu/bolyai_archivum/37-2.PDF#page=94> and <https://old.renyi.hu/bolyai_archivum/37-2.PDF#page=95>. Komjáth proves a theorem for countably infinite members and credits S. Shelah with an independent proof. His branching argument gives enough points to choose much larger members.

## How small can the test sets be?

Let $`\mu`$ be any infinite singular cardinal and put $`\theta=\mathop{\mathrm{cf}}(\mu)`$. Assume $`2^\mu=\mu^+`$. On $`\mu^+`$ there is one family with all three properties below.

- Each member has order type $`\mu`$.
- Distinct members have intersection of size less than $`\mu`$.
- Every set of order type at least $`\mu\cdot\theta`$ contains exactly $`\mu^+`$ distinct members.

The product is ordinal. At $`\aleph_\omega`$ the threshold consists of countably many successive blocks, each of type $`\omega_\omega`$. The whole test still has just $`\aleph_\omega`$ points.

**The lower bound holds in ZFC.** Given any family of almost disjoint $`\mu`$-element sets on $`\mu^+`$ and any smaller order type, some set of that type leaves $`\mu`$ points of each member outside it. This holds even if the family members have arbitrary order types.

Section 2 adapts the interval argument in Komjáth’s Theorem 5(b), <https://old.renyi.hu/bolyai_archivum/37-2.PDF#page=96>. Fix a partition into intervals below each possible supremum of a test. A test consisting of $`\theta`$ successive blocks of type $`\mu`$ must have $`\mu`$ points in arbitrarily late intervals. On each such interval we bound both the number of points chosen and the number of previous sets avoided by the same infinite cardinal below $`\mu`$. These bounds grow to $`\mu`$. Each previous member with the same supremum is eventually avoided, and at every step there are enough points left to choose.

## How much cardinal arithmetic is needed?

For tests of size $`\mu^+`$, when $`\mathop{\mathrm{cf}}(\mu)=\omega\lt\mu`$, the equality $`\mu^{\aleph_0}=2^\mu`$ suffices. This includes every singular strong limit of countable cofinality. Section 4 adapts Komjáth’s branching argument to this equality and takes increasing numbers of points along each branch. Each test of size $`\mu^+`$ contains $`2^\mu`$ members. The smaller ordinal tests above use the hypothesis of Theorem 1.

At $`\aleph_\omega`$ the cardinal statement with the GCH assumption removed is independent of ZFC, even with CH added, assuming ZFC is consistent. The GCH answer gives the positive direction. For the negative direction, a chain condition recorded by Shelah and attributed there to J. E. Baumgartner, <https://shelah.logic.at/files/95364/861.pdf#page=3>, bounds almost disjoint families of $`\aleph_\omega`$-sets on $`\aleph_{\omega+1}`$ by $`\aleph_{\omega+1}`$ in the extension. For each proposed list of that size, an unused row of Cohen coordinates gives a test containing no listed member. Section 5 also proves the family size bound directly.

## Sources and proof status

Hajnal’s Theorem 10 gives the regular ordinal case under GCH, <https://real-j.mtak.hu/7407/1/MTA_ActaMathHung_11.pdf#page=330>. The cardinal answer to 37(A) also follows by a reduction in Section 6 from either of two solutions of the related free-set problem, W. Howe, G. Huffman, J. Kohlmeyer and L. Kruer, <https://hexagonmath.org/pdf/2611.00784v1#page=1>, and A. Gomez and D. Motwani, <https://raw.githubusercontent.com/divij-mot/erdos1173/e473185945ca3fc44a9d1c6a1ac49e0924cec2fd/paper.pdf#page=1>.

OpenAI Codex wrote the proof and the comparison with earlier work. Separate OpenAI Codex readings checked the underlying arguments and source statements. There is no external refereeing. The source comparison makes no priority claim.

- Proof · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/hajnal-singular-cardinal-threshold/PROOF.md>
- Source comparison and mathematical checks · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/hajnal-singular-cardinal-threshold/REVIEW.md>

**Lean status:** partial. [Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) [formalized Theorems 1 and 2](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/hajnal-singular-cardinal-threshold/FORMALIZATION.md) with Claude Sonnet 5.6. The independence argument has a written proof only. The [formalization goal](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/hajnal-singular-cardinal-threshold) is a statement with a proof placeholder.

<details>
<summary>Citation</summary>

If you use this result, please cite OpenAI Codex and Cinna Davis, *Almost disjoint families at singular cardinals and Hajnal’s Problem 37(A)* (2026), <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/hajnal-singular-cardinal-threshold/PROOF.md>, and <https://itsdavis.com/>. Please credit Hajnal for the question and regular ordinal theorem and Erdős and Hajnal for the 1971 formulation. Sections 2 and 4 draw on Komjáth’s constructions, with independent credit to Shelah for the countable-member theorem behind Section 4. Please credit Baumgartner and Shelah for the chain-condition results behind Section 5 and the authors of the free-set theorems when using Section 6. For author context see <https://github.com/1337isnot1337> and <https://x.com/1337isnot1337>.

</details>
