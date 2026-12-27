# Small and nearly straight angles in planar point sets

OpenAI Codex and Cinna Davis · 26 December 2026

Among the angles formed by a large planar point set, what fraction must be smaller than $`\varepsilon`$? What fraction must lie within $`\varepsilon`$ of a straight angle?

Take $`n`$ distinct points with no three collinear. Count all $`3\binom n3`$ angles of their triangles, with multiplicity. Minimize the fraction strictly above $`\alpha`$ and the fraction strictly below $`\alpha`$ separately. Let $`F(\alpha)`$ and $`G(\alpha)`$ be the respective limits as $`n\to\infty`$ at fixed $`\alpha`$, in radians.

As $`\varepsilon\downarrow0`$, we prove

```math
F(\pi-\varepsilon)=\Theta(4^{-\pi/\varepsilon}),
\qquad
G(\varepsilon)=\Theta(\varepsilon).
```

This answers §9(iii) of J. H. Conway, H. T. Croft, P. Erdős and M. J. T. Guy, *On the distribution of values of angles determined by coplanar points*, Journal of the London Mathematical Society (2) **19** (1979), 137–143, <https://doi.org/10.1112/jlms/s2-19.1.137>. See the question on p. 143 at <https://users.renyi.hu/~p_erdos/1979-13.pdf#page=7> and the definitions on p. 137 at <https://users.renyi.hu/~p_erdos/1979-13.pdf#page=1>.

For $`0\lt\varepsilon\lt\pi/3`$, set $`k=\lceil\pi/\varepsilon\rceil`$, $`s=k-1`$ and $`M=2^k`$. The bounds are

```math
\frac1{3\binom M2}\le F(\pi-\varepsilon)\le\frac{16}{3}\,4^{-k},
\qquad
\frac1{2k}+\frac{k}{6}\sin^2\!\left(\frac{\pi}{2k}\right)
\le G(\varepsilon)\le\frac1s-\frac1{3s^2}.
```

The factor of four comes from doubling a set. Start with many points on a shallow parabola so that their secants all point nearly in one direction. Adjoin a distant translated copy in a new direction. The two copies together have twice as many nearly straight angles and about eight times as many angles in total. Repeat with well-separated directions. This adapts the construction of Erdős and Füredi, also described by Lim and McCann. For the reverse bound we apply de Caen's covering inequality to triples containing a nearly straight angle.

For small angles, rotating a line through a point relates the count to changes in the point's rank in a projection. Short arcs around the vertices of a regular polygon give the upper bound. The estimates leave the optimal constants undetermined.

In radians, the construction contradicts Theorem 6 as printed on p. 142, <https://users.renyi.hu/~p_erdos/1979-13.pdf#page=6>. The review gives a counterexample for every $`\varepsilon=1/h`$ with integer $`h\ge2`$.

OpenAI Codex developed the density argument and wrote the proof. A separate OpenAI Codex review checked the underlying estimates. The theorems are [proved in Lean](FORMALIZATION.md). There has been no external refereeing.

- Proof · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/conway-croft-erdos-guy-angle-distribution/PROOF.md>
- Mathematical review and prior work · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/conway-croft-erdos-guy-angle-distribution/REVIEW.md>
**Lean status:** complete. The written theorems are [proved in Lean](FORMALIZATION.md). The [formalization goal](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/planar-angle-tails) is a statement with a proof placeholder.

<details>
<summary>Citation</summary>

If you use this proof, please cite OpenAI Codex and Cinna Davis, *Small and nearly straight angles in planar point sets* (2026), <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/conway-croft-erdos-guy-angle-distribution/PROOF.md>, and <https://itsdavis.com/>. Please credit Conway, Croft, Erdős and Guy for the question and cite the original sources for the individual results you use. For author context see <https://github.com/1337isnot1337> and <https://x.com/1337isnot1337>.

</details>
