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
**Lean status:** none. The [formalization plan](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-three-color-clique-cover-maximum) groups the statements from this paper. Each theorem awaits a proof.

<details>
<summary>Citation</summary>

If you use this proof, please cite OpenAI Codex and Cinna Davis, *Monochromatic clique covers of three-coloured complete graphs*, 26 December 2026, with <https://itsdavis.com/> and <https://github.com/1337isnot1337/solved-conjectures/tree/main/results/erdos-three-colour-clique-covers>. Please credit the 1986 authors for the question and R. E. Greenwood and A. M. Gleason for the finite-field colouring used at order 15. For author context, see <https://github.com/1337isnot1337> and <https://x.com/1337isnot1337>.

</details>
