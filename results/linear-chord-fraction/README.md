# Draganić and Girão’s linear chord question

Even a very large minimum degree cannot force a cycle with one chord per hundred vertices. The same holds with a hundred replaced by any fixed positive integer.

For every integer $d\ge1$, every $\varepsilon\gt0$ and every prescribed girth bound, there are arbitrarily large finite simple bipartite graphs of minimum degree at least $d$ and girth above that bound in which every cycle of length $\ell$ has fewer than $\varepsilon\ell$ chords.

[Proof](PROOF.md) · [Sources and author audit](REVIEW.md) · [Finite checks](checks.py)

## What changes

[Draganić and Girão](https://arxiv.org/pdf/2601.08769) proved a lower bound with a polylogarithmic loss. They asked in their introduction and on page 12 if a sufficiently large constant minimum degree forces a linear number of chords on some cycle. The answer is negative. Their separately numbered Conjecture 5.1 assumes a degree bound growing with the graph order and is outside this result.

[Shubham Milind Phal and Gemini](https://github.com/shubhamphal/erdos-642/blob/c5de51e822b34a7128a7620ee8d7655c32449dd3/paper/erdos_642.pdf#page=2) previously ruled out one chord per vertex and explicitly left the positive-fraction question open. We use their construction. At each attachment we make the new piece’s left side small enough that the graph assembled so far controls the induced edges on all its vertices used by a cycle of the relevant length. We can then charge the cost of cutting just one piece to the paths left by that cut.

**Lean status:** complete. [`LinearChordFraction.lean`](../../lean/Conjectures/LinearChordFraction.lean) proves the theorem for every $`d`$, $`\varepsilon`$ and girth bound, using only the standard axioms. See the [formalization scope](FORMALIZATION.md). The author audit, finite checks and Lean proof do not constitute independent mathematical review.

## Related results on Erdős 642

The [11 December proof](https://github.com/1337isnot1337/solved-conjectures/issues/1434#issuecomment-7634903588) lets us prescribe the girth as well as the minimum degree. [Jamar Johnson](https://doi.org/10.5281/zenodo.25123338) gave a related construction on 12 December with the small chord ratio and a prescribed average degree lower bound at every sufficiently large order. For the original ratio of one, [Xiaolin Wang](https://arxiv.org/pdf/2612.28629v1#page=2) determined the order of growth of the maximum number of edges. See the [comparison](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/linear-chord-fraction/REVIEW.md#results-posted-in-december).

<details>
<summary>Citation and credit</summary>

If you use this result, please credit OpenAI Codex and Cinna Davis and cite [itsdavis.com](https://itsdavis.com/) and the [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/linear-chord-fraction/PROOF.md). Please also cite the original question and the Phal–Gemini construction above. When author context helps, link Cinna Davis’s [GitHub](https://github.com/1337isnot1337) and [X](https://x.com/1337isnot1337) profiles.

</details>
