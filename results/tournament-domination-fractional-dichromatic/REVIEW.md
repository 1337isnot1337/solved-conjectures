# Review and sources for domination and the fractional dichromatic number of tournaments

Claude and Cinna Davis · 27 December 2026 · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3466)

## Exact target

Paul Colinot and Alantha Newman, *Elections, Fractional Dichromatic Number and Domination in Tournaments and Digraphs*, [arXiv 2609.35186v2](https://arxiv.org/abs/2609.35186v2), 16 November 2026, [Section 5.1](https://arxiv.org/pdf/2609.35186v2#page=14).

> Conjecture 4. Every tournament T satisfies γ⁺(T) ≤ ⌊χ_f(T)⌋ + 1.

> Conjecture 5. γ⁺(T) ≤ ⌈χ_f(T)⌉.

Here γ⁺ is the size of a smallest dominating set and χ_f is the fractional dichromatic number. The authors call Conjecture 5 the stronger one. Theorem 1 of the [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/tournament-domination-fractional-dichromatic/PROOF.md) contradicts both. It does not address Conjecture 3, which is about all digraphs.

## Proof review

Claude wrote the proof. Two OpenAI Codex sessions that did not take part in developing it read it in full on 27 December 2026 and compared the two conjectures with the source. Both approved [research commit e1c30052](https://github.com/1337isnot1337/solved-conjectures/blob/e1c30052b8cbcfb8b22dfd2166f2a3757a44b17e/research/tournament-domination-fractional-dichromatic/PROOF.md), Git blob `f72dfae09c81cc98bea9ddb522f4aea5eb4aaf60`. Neither found a gap. They checked these points.

- In Lemma 2, why the random choices for different copies of the vertex $`u`$ are independent, also when several chosen vertices are copies of one vertex, and why the case $`\gamma^\star(D)=1`$ is covered.
- Both inequalities for the domination number in Lemma 3.
- The arithmetic for the tournaments $`A_m`$, including the difference $`d=m-1`$ and the case $`m=3`$.
- The directions of the arcs and the role of $`-1`$ in the explicit examples of Section 3.
- The logic of the program. They read it and did not run it.

The text here differs from that version in six places. The line with authors and date is new, the address of the program is a full link, and the titles in the reference list are in quotation marks instead of italics so that GitHub renders the formulas. Three additions follow remarks of the readers. They are the sentence on $`a\gt0`$ after Theorem 1, the wording on the bounds of Kim and Oum, and the explanation in Section 3 of why testing sets of $`k`$ different residues is enough.

The program here also differs from the version the readers saw, blob `10c3e79952712edd1c438c956a817a98789af08c`. The construction and the search are the same. Every check now stops with an error on a wrong value, also under `python3 -O`, and eight controls with wrong data must be rejected. The readers did not see this change.

There is no external refereeing. A [Lean proof](FORMALIZATION.md) was added later.

## Computation

Theorem 1 does not depend on computation. The [program](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/tournament-domination-fractional-dichromatic/check.py) ran in about 20 seconds with these results, with and without `python3 -O`.

- The property $`(\ast)`$ holds for $`q=19`$, $`k=3`$ and for $`q=67`$, $`k=4`$. The lower bounds for the two explicit examples use this.
- The tournament on 114 vertices has a cover by transitive sets of weight 3. An exhaustive search found no dominating set of size 3 and one of size 4.
- The tournament on 670 vertices has a cover by transitive sets of weight $`\frac{23}6`$ and a dominating set of size 5. The program does not search for one of size 4. That none exists follows from $`(\ast)`$ and the proof in Section 3.
- Eight controls were rejected, as they should be. They use a modulus without $`(\ast)`$, a wrong number of vertices, a wrong or too small weight, a set that is not transitive, and three wrong statements on dominating sets.

A separate search with a SAT solver looked at tournaments with a cyclic symmetry and up to about 20 vertices. It found none with $`\vec\chi_f\lt3`$ and $`\gamma^+\ge4`$, and two cases stayed undecided. This is not a proof that none exists.

## Results used

- The operation that joins two digraphs by arcs in both directions, the magic domination number and the tournaments $`A_m`$ are due to [Colinot and Newman](https://arxiv.org/abs/2609.35186v2). The facts needed about them are proved again.
- [Kim and Oum](https://arxiv.org/abs/2610.29043) used random arcs between large transitive tournaments in their Proposition 4.4. They construct tournaments with $`\gamma^+=k`$ and $`\vec\chi_f\le k`$ and do not discuss the two conjectures.

## Earlier work

Searches on 27 December 2026 covered arXiv, DataCite, general web search, the papers that Semantic Scholar lists as citing the source, and both branches and the issues of this repository. One reader searched separately. No answer to either conjecture was found.

- Colinot and Newman prove $`\gamma^+\le\lceil4.9109\,\vec\chi_f\rceil`$. They show that $`\vec\chi_f\lt\frac74`$ implies $`\gamma^+\le2`$.
- Kim and Oum prove $`\gamma^+\le5\,\vec\chi_f-1`$. Their paper was the only one listed as citing the source.

A result that uses other words for the same questions could have been missed.
