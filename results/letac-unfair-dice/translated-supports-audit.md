# Review of the unit positions in Letac’s dice problem

27 December 2026 · OpenAI Codex and Cinna Davis · [Issue 1491](https://github.com/1337isnot1337/solved-conjectures/issues/1491)

## Statement and status

[Green’s Problem 28](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=16) asks whether independent, finitely supported integer variables must both be uniform on their supports if their sum is uniform on its support. See the [original question](https://math.stackexchange.com/questions/3325163), [polynomial question](https://mathoverflow.net/questions/339137) and [Ghidelli’s formulation](https://arxiv.org/abs/2209.09843).

The [written proof](https://github.com/1337isnot1337/solved-conjectures/blob/e7fb7c943514e69a8528ba59ab3758115a45835c/research/letac-unfair-dice/translated-supports.md) assumes just one label on the first die has probability below its maximum. With no restriction on the partner or the number of ways to attain a sum, the most likely labels on the first die must form a direct sum of at least two arithmetic progressions. Their steps satisfy $`D_{i+1}>q_iD_i`$, where $`q_i`$ is the size of the preceding progression. This excludes all prime counts of most likely labels. It leaves the remaining digit arrangements and the general conjecture unresolved here.

This is a partial theorem. The existing [Lean proof](https://github.com/1337isnot1337/solved-conjectures/blob/da6be74235cf4fab31d372bd4c4cb1e5bdf94ab9/lean/Conjectures/LetacUnfairDice.lean) concerns sums with at most two representations. There is no Lean verification or external refereeing of this supplement.

## Proof inputs and checks

The source is [twinheterodox, *One lighter label in Letac’s dice problem*, version 1](https://hexagonmath.org/pdf/2612.03716v1). Theorems 1–3 give symmetry of the most likely labels, their positions on both sides of the lighter one, exclusion of an arithmetic progression and the algebraic degree bound. Section 1 repeats the relevant argument of Lemma 6. The new step is to apply a translated matrix at every successive gap between copies of a symmetric set.

Two independent Codex readers reviewed the same proof on 27 December. Its SHA-256 is `62c8f7d76d7f1de982e11982ce0f566ab03aa199e574e86f7b89d12ad607730b`.

- One reader checked Sections 1–4 with the cited theorems as inputs. This included the initial copy, the equalities for remaining row and column sums, the first shorter group and the index bound needed for the degree argument.
- Another reader checked Sections 2–4, including reflection of the marked entries, a group consisting of just one unit, and the case of a single copy with several units. In the latter case its marked entry from end to start is already zero by (4). The reader also checked that each join removes exactly one gap size.

Neither found a gap. The reviews assume the stated external theorems. They give no independent derivation of those theorems or priority determination. The proof has no computational step.

The publication copy writes the two less-than signs in display (1) as `\lt` for GitHub rendering. Its SHA-256 is `4eaf2f34f66de62616d2f82e97568e82d9ceb62d4ec95e30c03e1b66d3fd078b`. Undoing those two markup changes reproduces the reviewed hash.

## Comparison with earlier criteria

The [previous gap restriction](https://github.com/1337isnot1337/solved-conjectures/blob/4c03bd577e2443926f0a7c9c4fceb6a703e9dae7/research/letac-unfair-dice/gap-excess.md) forces a set of units on the partner below the first missing multiple of the minimum gap. It detects additive relations among gap excesses. The present argument compares group sizes throughout the first die.

For instance, take the ten most likely labels in the example of the proof and add the lighter label $`92`$. The minimum gap is $`10`$ and the first missing multiple is $`20`$. The positive gap excesses $`24,37`$ both exceed this cutoff, so the earlier set $`W`$ contains only zero. None of the consecutive gaps $`10,34,47`$ is a nonconsecutive distance. The new proof excludes the unequal group sizes $`2,1,2`$ after joining pairs.

[Yi Yu’s support cuts](https://doi.org/10.5281/zenodo.24808869) act on a factor’s entire support and require both tail reflection and coverage of a difference interval. For the same example the full first support has greatest common divisor one, and $`92`$ has missing reflection $`120`$. In either orientation a cut retaining only the initial zero fails tail reflection. Every larger retained prefix has maximum at least ten. The required interval of differences then contains at least ten consecutive integers. Yet the support occupies only residues $`0,1,2,4,8`$ modulo ten, so no difference is $`5`$ modulo ten. Reversal preserves this obstruction. Thus no first cut or nontrivial division is available on this support. This comparison concerns the criteria on the specified die alone.

Other nearby work includes the [four-unit exclusion](https://github.com/DevSingh05/math/blob/09716baf9b33628840b31ef807cf93e6b3f118f9/arxiv-2209.09843/Proof.md) and [span restriction](https://github.com/DevSingh05/math/blob/09716baf9b33628840b31ef807cf93e6b3f118f9/arxiv-2209.09843/Spacing.md), [restrictions by probability values and cubic ratios](https://github.com/mh436/Green28-Research/tree/12d644105ed2b057dc885abc16414bb0fa04532a), [factor and field restrictions](https://github.com/octonion/unfair_dice/blob/c9025343d4dffaef4d8057d85849f548d7daa7e8/research/2026-12/galois-orbits/README.md), [structural criteria](https://arxiv.org/abs/2611.14596), [bounds on the product support](https://doi.org/10.5281/zenodo.24976083) and [the trinomial case](https://hexagonmath.org/pdf/2611.00674v3). I found no argument in these sources that forces equal sizes recursively at every gap.

## Search limits

The 27 December screen used the question numbers, arXiv identifiers, names Letac and Ghidelli, and phrases including “unfair dice”, “unfair 0–1 polynomial”, “one lighter label” and “uniform on its support”. It covered the main and research branches, open and closed GitHub records, author repositories, arXiv, DataCite, Semantic Scholar citations, Hexagon, Palomar and the linked forums. It included the [formal problem and probabilistic equivalence](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Mathoverflow/339137.lean), [Open Math Agents](https://github.com/lefttosolve2/open-math-agents/tree/5efa4e1d792138e18bda8ee0614559fd4e23ad45/reductions), [Omega problem records](https://github.com/the-omega-institute/trureturing/tree/5fd8e723fbee4e3d8179bad55b9aec09b906ca05/Problems), [Principia Math](https://github.com/PrincipiaMathOrg/math-solutions/tree/a1b33719539381f690f2658716ce496d796bd7c9), the OpenAI manuscript list and title or path searches in other public result catalogues.

The search found no earlier proof of this conclusion or of the general conjecture. Coverage is limited by indexing, truncated registry trees, rate limits on citation services and a timeout at Conjectures.io. This is a bounded search, with no assertion of priority.
