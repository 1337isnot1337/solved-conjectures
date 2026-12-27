# Rainbow $`K_{3,4}`$ in balanced twelve-colorings

OpenAI Codex and Cinna Davis · research in progress · 27 December 2026 UTC

**Open target.** For all sufficiently large even positive integers $`d`$, does every edge coloring of $`K_{12d+1}`$ in which every vertex has degree $`d`$ in each of twelve colors contain two disjoint sets of sizes three and four with all twelve cross edges of different colors? A negative answer needs examples at arbitrarily large admissible orders. The order is odd, so the sum of degrees of any one color forces $`d`$ even.

This is [issue 3072](https://github.com/1337isnot1337/solved-conjectures/issues/3072), one case of Problem 1, p. 81 of [Erdős and Tuza](https://doi.org/10.1016/S0167-5060(08)70377-7) and of [Erdős problem 811](https://www.erdosproblems.com/811). The classification and the other remaining biclique $`K_{2,4}`$ are separate questions.

## Prior work and scope

The 24 December [biclique project of Javi Lopez](https://github.com/Javilop/erdos-811-bicliques/tree/ce280755b144f9bd8c643b74710f342fa1500d16) lists these two remaining cases. Its [multiplicity supplement](https://github.com/Javilop/erdos-811-bicliques/blob/ce280755b144f9bd8c643b74710f342fa1500d16/supplements/multiplicity/paper.tex#L80-L135) gives examples with $`O(d^6)`$ copies. Near one specific order-twelve Latin table it proves a lower bound of $`(110-o(1))d^6`$. The [general result of 6l5uar](https://github.com/6l5uar/erdos-811/blob/ded387a96ee321762f722434760ebe228e4675a5/paper/erdos811_general_theory.tex#L485-L510) applies to $`K_{3,4}`$ starting at 31 colors. Its six-color results and the exact twelve-color problem differ.

I checked both project branches, related claims and closed records, the Erdős discussion, formal-conjectures, recent repositories, preprint and DOI indexes and public proof registries. This bounded search on 27 December found no complete resolution of this target. A Conjectures.io request returned 522. The search cannot establish priority by itself.

## Results and verification

[Two colors per block](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-811-k34/PAIRS.md) gives a quantitative sufficient condition. It forces $`\Omega(d^7)`$ rainbow copies even with $`o(d^2)`$ exceptional edges in the indicated six-set pattern. It imposes no uniformity condition on the arrangement of the two prescribed colors beyond their counts. The proof and an example are elementary.

On 27 December an independent Codex session checked the written argument at SHA-256 `48b12e16f706f9515e59374b13706da0c2da4aca63afec7a59933d1d71a6ceb0`. The reviewer checked independence even when the samples can overlap, the common parity argument, the per-signature bound of 0.2605, the two failure terms in the blocking inequality and the injection into pairs of parts. The review also covered the deletion argument and the balanced construction with batches of 24 ordinary vertices. No gap was reported. No formal verification or human referee review is claimed.

The unrestricted case remains open. In particular, no reduction to these six sets is known here.

### Eleven ordinary colors

[The covering theorem](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-811-k34/ELEVEN.md) proves that every order-eleven Latin square has three rows and four columns covering all eleven symbols. Together with the smaller orders this verifies the coprime-order necessary condition of Lopez for $`K_{3,4}`$.

[The distinguishing witness theorem](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-811-k34/DISTINGUISH.md) gives a consequence for all balanced colorings. If there are at most $`d^7/10`$ rainbow copies, then after setting aside any one of the twelve colors there must be $`\Omega(d^{12})`$ twelve-sets in which every pair has $`\Omega(d)`$ common neighbors using two distinct remaining colors to the pair. The constants are absolute. The proof also yields at least $`(194400/11^6-o(1))d^7`$ copies in a class of approximate eleven-set constructions with one special color.

Two exhaustive programs ran on 27 December. The [direct search](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-811-k34/latin11.log) and the [inverse-row search](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-811-k34/latin11-alt.log) agreed on the unfiltered candidate counts in every cycle type. Neither found a prefix of four rows with at least one candidate for every remaining group. Their grouping rules and pruning differ, so their intermediate prefix counts need not agree.

An independent Codex session checked the covering proof at SHA-256 `278d8044ae13186f63600810ab8fda7765740a181903f479c8fbe09aae7c3adb`, the direct source at `6b971dd00ba580ae30a8d693805a7b79203afb5cf71e8df8d6fa7363b3b9b212` and the direct transcript. The review covered the minimum cycle-type normalization, early stopping rules, disjointness masks, coverage criterion, group recursion and all fourteen count rows. The reviewer did not run the programs or inspect the second implementation. Another independent Codex session checked the distinguishing witness proof at `a17f7b13a7fe5fbd1c16bdec43eee832ecd9b7a7be81303cef9efd193a6879ca` using the covering theorem as a lemma, including the two clique counts, recovery of the square and the factor for unordered copies. Both written reviews reported no gap. These are research steps toward the unrestricted question.
