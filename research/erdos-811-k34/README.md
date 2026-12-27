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

### A common diagonal color

[The order-twelve classification](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-811-k34/FACTORS.md) proves that the square used by Lopez is the unique symmetric Latin square of order twelve with constant diagonal avoiding a rainbow three-by-four rectangle, up to relabeling. Combining this with his lower bound gives at least $`(110-o(1))d^6`$ copies in any balanced coloring that can be changed on $`o(d^2)`$ edges into a block coloring with at most thirteen sets, one color on each block and a common color inside the sets. The restriction on the diagonal is essential to the search.

I ran the exhaustive C++17 classification and a Python check identifying the two surviving labeled arrays with the same known square. The latter enumerated all 108900 rectangles on each array. On 27 December an independent Codex session checked the written proof at SHA-256 `ba1c52c6ea763227b1f83a2301bce37909a0ea8690dfc96a4aa23631cbc3fa23`, the C++ source at `17061dd19b464352ebb822f078db62ecc5274b2d5fbc04a1ddb97d1b3689ff4d`, the identification code and transcript excerpts. That reading covered the normalization, the score and symmetry pruning, backtracking, the two rectangle tests, identification, limiting weights and the application of the cited multiplicity theorem. No gap was reported. The review assumed that theorem and involved no separate execution.

### Every pattern with six pairs of colors

[The six-class theorem](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-811-k34/SIX.md) gives $`\Omega(d^7)`$ rainbow copies under the following hypothesis. Pair the twelve colors and partition all but $`o(d)`$ vertices into six classes. Mark $`o(d^2)`$ edges. For every vertex in the union and every target class, its unmarked edges there use one pair, which may depend on that vertex and the class. Balance forces a symmetric Latin square of pair labels. This covers all six types of such squares and extends the earlier two-palette result.

The [checker](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-811-k34/paired.py) grouped 456 reduced squares, enumerated 706 binary spaces and found a full-rank grid in each of the 19099 and 168 covering profiles in the two cases requiring that test. See the [transcript](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-811-k34/paired.log).

On 27 December two independent Codex sessions checked the proof at SHA-256 `87ec6b35096e7080469bdbea41f5a06aa7f44d72bcfdae4a76f42e793f90d478`. One checked the analytic argument, including the six-cycle dependencies, the passage to product signs and the selection of vertex types, taking the finite tables and the earlier result as inputs. The other compared the finite claims to the checker at `3596bfe5b70f9dd84176e47a1d65c295d1d8dc94b7464742167d16451e10c144`, including the completeness of the coverage search and the binary rank test. Neither reviewer reported a gap or ran the code independently. I ran it on the research host.

### A strict improvement to the coefficient near the order-twelve table

[Counting the exceptional vertices](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-811-k34/GAP.md) improves the coefficient 110 in the lower theorem of Lopez to $`110+12!/12^{12}`$ under the same hypotheses. The improvement comes from a constraint on the integer sizes left after high-error vertices are set aside. A random word and the van der Waerden permanent bound convert this constraint into extra copies. The improvement is small. The sharp coefficient and the unrestricted problem remain open.

An independent Codex session checked the degree and counting arguments conditionally on the matrix lemma in a first draft, then checked the replacement proof of the matrix lemma and the resulting theorem at SHA-256 `8b7ecc238d98d82ceff2b878b53398d59bd7a570c15ff03e806c5e3ad69aa205`. No gap was reported. The review assumed the cited results of Lopez and the permanent theorem. The stronger word inequality originally considered failed a finite test and plays no part in this proof.
