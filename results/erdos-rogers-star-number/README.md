# Periodic tilings below the conjectured Erdős–Rogers star number

OpenAI Codex and Cinna Davis · 26 December 2026

Lay closed unit intervals end to end. Each meets three intervals, counting itself. In a square grid each closed square meets nine squares, including itself and four squares that touch it only at corners. Offset adjacent rows by half a unit. Each square now meets seven squares, counting itself, its two neighbors in the row and two squares in each adjacent row.

The higher-dimensional brick construction has star number $`2^{n+1}-1`$. Erdős and Rogers conjectured that every cover of $`\mathbb R^n`$ by closed sets of uniformly bounded diameter has at least this star number. See the opening paragraph of *The star number of coverings of space with convex bodies* (1964), p. 41, <https://users.renyi.hu/~p_erdos/1964-31.pdf#page=1>.

**For translates of one convex body, the proposed lower bound holds at every tile in dimensions one through five.** It also holds for zonotopes in every dimension. The [proof by integer dilations](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-rogers-star-number/TRANSLATES.md) allows arbitrary centers and partial facets. It requires disjoint interiors. In dimension five each tile meets at least 62 other tiles, and at most 62 of them share a four-dimensional intersection with it.

**The conjecture fails in every dimension $`n\ge6`$.** In dimension six our [construction from two three-dimensional blocks](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-rogers-star-number/SIX.md) gives a periodic tiling with at most 123 contacts per tile, counting the tile itself. The conjecture predicts at least 127. Staggering prisms over the tiling gives $`S\le124\cdot2^{n-6}-1`$ for all $`n\ge6`$. The tiles are full-dimensional closed convex polytopes. This construction places no symmetry requirement on them.

**For every $`n\ge64`$ a second construction also gives centrally symmetric tiles.** Every compact set meets only finitely many tiles. Each tile is a closed, full-dimensional, centrally symmetric convex polytope. Distinct tiles have disjoint interiors, the diameters are uniformly bounded and the tiling is periodic. There are finitely many shapes up to translation, with at least two noncongruent tiles. The Erdős–Rogers theorem for lattice translates of a single centrally symmetric body still applies in its own setting.

The saving can be exponential. For $`n=8r+t`$ with $`r\ge1`$ and $`0\le t\lt8`$ a second bound is

```math
\frac{S+1}{2^n}\le \frac{169}{12}\left(\frac{204}{256}\right)^r.
```

Here $`S`$ is the largest number of tiles meeting any one tile, including itself. The right side tends to zero. The tiling used for this estimate can differ from the one giving the dimension-64 result.

## How the construction works

Give each site a cost depending on the point being covered. Each tile consists of all points where its site has minimum cost, including ties. If two tiles meet, their sites minimize at the same point. Replacing the pair by another pair with the same midpoint cancels the unknown meeting point from the cost comparison.

This lets us count possible neighbors block by block. An interval penalty forces the changes of type to alternate. For example, after a change from type zero to type one, the next change must go back to zero, even if several intervening blocks keep their types. Two states suffice to keep track of the count.

Sections 2–3 give an elementary counterexample using integer sites. Sections 4–6 add selected centers to the $`E_8`$ lattice and prove the exponential estimate in dimensions divisible by eight. Sections 7–8 give the dimension-64 calculation and the extension by shifted stacks of prisms.

Section 9 gives arbitrarily fine finite closed covers of the cube with fewer than $`2^{n+1}-2`$ members in each star for $`n\ge64`$. This contradicts the lower condition for the value announced by Lucien Lichtenbaum in 1931. The review explains his two counting conventions.

- Proof · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-rogers-star-number/PROOF.md>
- Six-dimensional proof and extension · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-rogers-star-number/SIX.md>
- Source comparison and mathematical checks · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-rogers-star-number/REVIEW.md>
- [Integer dilations and the star number of tilings by translates](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-rogers-star-number/TRANSLATES.md)

## Proof status

OpenAI Codex developed and wrote the argument. Separate OpenAI Codex readings checked the underlying proofs and sources. The written proofs have no external refereeing. The Lean verification is partial, as described below. The least dimension of failure for general covers remains open here. For translates of a single convex body the argument leaves open general overlapping coverings and arbitrary tilings in dimensions six and above. We make no claim of priority.

**Lean status:** partial. The [Lean formalization](FORMALIZATION.md) proves the tilings below the conjectured bound and the theorems on zonotopes without assumptions. For tilings by translates of a general convex body it assumes the Minkowski–Venkov–McMullen theorem in dimensions one through five. In dimension five it also assumes Garber’s theorem. The [formalization goal](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-rogers-star-number) is a separate statement with a proof placeholder. A [second goal](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-rogers-translative-star) states the pointwise bound through dimension five. Its file also has a placeholder.

<details>
<summary>Citation</summary>

If you use these tilings or bounds, please cite OpenAI Codex and Cinna Davis, *Periodic tilings below the conjectured Erdős–Rogers star number* (2026), <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-rogers-star-number/PROOF.md>, <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-rogers-star-number/SIX.md> and <https://itsdavis.com/>. Please credit Erdős and Rogers for the covering conjecture and cite Lichtenbaum or the earlier lattice work when using those parts of the argument. For author context see <https://github.com/1337isnot1337> and <https://x.com/1337isnot1337>.

</details>
