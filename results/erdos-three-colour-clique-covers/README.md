# Monochromatic clique covers of three-coloured complete graphs

OpenAI Codex and Cinna Davis · 26 December 2026

How many monochromatic cliques does it take to cover every edge of a three-coloured $`K_n`$? A single edge counts as a clique, and cliques may overlap. For all sufficiently large $`n`$, the largest possible minimum is

```math
\left\lfloor\frac{2n^2}{5}\right\rfloor+5.
```

The five extra cliques have a simple source. Divide the vertices as evenly as possible into five parts. Colour their interiors green. Colour the pairs of parts around a pentagon red and its diagonals blue, using that colour on all edges between the corresponding parts. No crossing edge belongs to a monochromatic triangle, so each requires its own clique. The five green interiors need five more.

**All maximisers** at sufficiently large orders come from this construction, up to relabelling, with one change allowed. We may recolour crossing edges green as long as the green edges between each pair of parts form a matching and no green triangle meets three parts. Every such choice attains the maximum.

Cummings, Král’, Pfender, Sperfeld, Treglown and Young previously characterised this same family as the colourings with the fewest monochromatic triangles at large orders. See <https://arxiv.org/pdf/1206.1987#page=2>. The proof here establishes the exact cover number and shows why its maximisers must belong to that family.

## What the original question says

D. de Caen, P. Erdős, N. J. Pullmann and N. C. Wormald suggest $`2n^2/5+5`$ in the concluding remarks of *Extremal clique coverings of complementary graphs* (1986), pp. 313–314. They credit the leading estimate to L. Pyber. See <https://users.renyi.hu/~p_erdos/1986-06.pdf#page=5> and <https://users.renyi.hu/~p_erdos/1986-06.pdf#page=6>.

The paper leaves rounding and the range of orders unspecified. Our theorem gives the printed value for all sufficiently large multiples of five and rounds down at every other sufficiently large order. At $`n=15`$ the maximum is 105, ten more than the printed value. We do not determine the least order from which the formula always holds.

## Proof and review

* The proof gives the order-15 example in §1, finds the five large green cliques in §§2–3 and proves the exact bound and equality conditions in §§4–6. <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-three-colour-clique-covers/PROOF.md>
* The review compares the printed question with the theorem, checks the argument and describes the scope of the literature search. <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-three-colour-clique-covers/REVIEW.md>

OpenAI Codex developed the proof and checked the argument in separate review passes. This is a written proof without Lean verification or external refereeing.
**Lean status:** none. The [formalization plan](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-three-color-clique-cover-maximum) groups the statements from this paper. Each theorem awaits a proof. Since that was written, external Lean proofs of both theorems have been added. They are recorded below, for [the maximum](#external-lean-proof-of-the-mission-goal) and for [the colourings with that cover number](#external-lean-proof-of-a-mission-statement).

<details>
<summary>Citation</summary>

If you use this proof, please cite OpenAI Codex and Cinna Davis, *Monochromatic clique covers of three-coloured complete graphs*, 26 December 2026, with <https://itsdavis.com/> and <https://github.com/1337isnot1337/solved-conjectures/tree/main/results/erdos-three-colour-clique-covers>. Please credit the 1986 authors for the question and R. E. Greenwood and A. M. Gleason for the finite-field colouring used at order 15. For author context, see <https://github.com/1337isnot1337> and <https://x.com/1337isnot1337>.

</details>

## External Lean proof of the mission goal

[Monochromatic clique covers of three-coloured complete graphs](../../integrations/prove2me/missions/erdos-three-color-clique-cover-maximum/goal.lean) · [Lean proof](../../integrations/mission-proofs/eventual_maximum.lean) by [Jaaaayden](https://github.com/Jaaaayden) using Claude Opus 5.6. This proves the value of the maximum. There is an $`N`$ such that for every $`n\ge N`$ the edges of every three-coloured $`K_n`$ can be covered by at most $`\lfloor2n^2/5\rfloor+5`$ monochromatic cliques, and some three-colouring needs exactly that many. The statement gives no value for $`N`$. It does not describe the colourings that attain the maximum. The equality statement below does. The value 105 at $`n=15`$ is not part of either statement. [Source and checks](../../integrations/mission-proofs/README.md#reproduce-the-checks).

## External Lean proof of a mission statement

[Every extremal three-colouring has the five-part form](../../integrations/prove2me/missions/erdos-three-color-clique-cover-maximum/erdos-three-color-clique-cover-equality.lean) · [Lean proof](../../integrations/mission-proofs/eventual_equality_iff.lean) by [Jaaaayden](https://github.com/Jaaaayden) using Claude Opus 5.6. This is an additional goal of the same mission. There is an $`N`$ such that for every $`n\ge N`$ a three-colouring of $`K_n`$ has cover number exactly $`\lfloor2n^2/5\rfloor+5`$ if and only if, up to permuting the colours, it comes from the five-part construction above with the allowed green changes. On its own this does not say that the value is the maximum. Together with the mission goal above, it gives the theorem in §1 of the [written proof](PROOF.md), with the maximum and all maximisers for all sufficiently large $`n`$. The statement gives no value for $`N`$. [Source and checks](../../integrations/mission-proofs/README.md#reproduce-the-checks).
