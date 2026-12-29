# Erdős–Simonovits rational exponents conjecture

**Erdős #713.** [Issue 1200](https://github.com/1337isnot1337/solved-conjectures/issues/1200) records the work begun on 1 December. Subsequent counterexamples address both questions.

**Part (i), existence of an asymptotic coefficient.** Epoch AI released a [GPT-6.2 Astra counterexample on 735 vertices](https://github.com/epoch-research/LeanOpenProblems-results/blob/bc034f995df7176a1a44199f665f936b18ea0d17/runs/bloom68-gpt62astra-attempts/b68p-ep-15-0vcsy2xiawohuzth/Erdos713.erdos_713.parts.i/Submission/Spec.lean#L28-L44) with a [passing comparator score](https://github.com/epoch-research/LeanOpenProblems-results/blob/bc034f995df7176a1a44199f665f936b18ea0d17/runs/bloom68-gpt62astra-attempts/b68p-ep-15-0vcsy2xiawohuzth/Erdos713.erdos_713.parts.i/scores.json). [Liying Kang, Yuanpei Wang and Xiamiao Zhao](https://arxiv.org/pdf/2612.24129v1#page=1) give examples where the extremal number has order $`n^{3/2}`$ but the ratio to $`n^{3/2}`$ fails to converge. Their [Lean theorem](https://github.com/Boyuan98/beyond-the-rational-scale/blob/ff0c51d4b264fd579bc5e673b9ac9830d9355aed/lean/coefficient-oscillation-single-graph/KWZ/Threshold.lean#L88-L93) states this oscillation directly. The authors [describe the work as concurrent](https://hexagonmath.org/pdf/2612.04865v1#page=53) with Epoch’s result.

**Part (ii), rationality when a coefficient exists.** [Kang, Wang and Zhao’s separate paper](https://hexagonmath.org/pdf/2612.04865v1#page=2) gives a positive limiting coefficient with irrational exponent strictly between $`4/3`$ and $`3/2`$. The [declaration `not_erdos_713_ii`](https://github.com/Boyuan98/beyond-the-rational-scale/blob/ff0c51d4b264fd579bc5e673b9ac9830d9355aed/lean/irrational-exponent-leading-coefficient/713-ii-Lean4-source/Exact/Erdos713.lean#L30-L41) negates the rationality implication. The authors [report kernel and Nanoda checks](https://github.com/Boyuan98/beyond-the-rational-scale/blob/ff0c51d4b264fd579bc5e673b9ac9830d9355aed/README.md#L6-L10) and [credit ChatGPT and Codex](https://hexagonmath.org/pdf/2612.04865v1#page=53). I checked the statements and release records without replaying Lean.

The project’s mixed-chain estimates concern a specific family. Neither general counterexample determines its leading coefficient.

The original conjecture asserted that every finite simple bipartite graph $H$ with at least two edges admits a rational $\alpha\in[1,2)$ and a real $c>0$ such that

```math
\lim_{n\to\infty}\frac{\mathrm{ex}(n;H)}{n^\alpha}=c.
```

Here $\mathrm{ex}(n;H)$ is the largest edge count of a simple $n$-vertex graph with no subgraph isomorphic to $H$. This uses the nondegenerate convention of the current statement files. In the forcing-number convention $\mathrm{ex}+1$, a one-edge graph has the trivial exponent zero. Erdős–Simonovits (1970), pp. 378–379, display (6), ask for the asymptotic limit and reject their former restricted list of exponents. Erdős's later account, §1, (1.1), asks for a rational exponent and a positive limit. [Live problem and discussion](https://www.erdosproblems.com/forum/thread/713) · [1970 proceedings](https://www.renyi.hu/~miki/1970-22ErdSimCube.pdf#page=2) · [Erdős's restatement](https://www.renyi.hu/~p_erdos/1978-43.pdf#page=2)

- [Prior-art and claim checks](prior-art.md)
- [One-sided gluing of complete bipartite blocks](one-sided-gluing.md) proves the Kővári–Sós–Turán leading upper coefficient for a fixed graph formed by gluing such blocks on the smaller sides. Füredi's lower bound gives exact leading asymptotics when the smaller side has size two. The argument leaves general bipartite cores and attachments through the opposite side open.
- [Mixed-side gluing counterexample](mixed-side-counterexample.md) constructs a three-block quadrilateral chain with a strictly larger leading lower coefficient than any of its blocks.
- [Mixed-side upper bound](mixed-side-upper-bound.md) bounds the coefficient for the three-block counterexample using a matching restriction on common-neighbor sets.
- [Paired-vertex structure](paired-vertices.md) shows that after a sparse edge deletion all surviving quadrilaterals use one fixed matched pair, and yields stronger lower and upper coefficients for the mixed-side chain.
- [Coupled degree bounds](coupled-degree-count.md) account for edges of both roles and improve the upper coefficient for the same chain, with linear error.
- [Mixed codegrees](mixed-codegrees.md) include the cross moment and narrow the coefficient interval for the same chain.
- [Size interpolation](size-interpolation.md) gives a criterion for a leading limit and records the obstruction to ordinary graph products.
- [Refinement obstruction](refinement-obstruction.md) rules out uniform edge-preserving refinements of growing mixed-chain-free graphs as a source of near-extremal constructions.
- [Extremal support refinements](extremal-support-refinements.md) show that any bounded-fiber refinement of an asymptotically extremal quadrilateral-free support is capped at the existing lower coefficient.
- [Signed quotients](signed-quotient.md) give the exact cycle restrictions on fully shared paired graphs and a penalty for split cross edges.
- [Dense affine-bilinear constructions](affine-bilinear-templates.md) attain exactly the existing lower coefficient, even with separate coefficients and coordinate domains for finitely many vertex types.
- [Coordinate-dependent edge choices](affine-coordinate-masks.md) show that arbitrary coordinate-pair deletions and additions of a second paired coefficient still cannot improve partial duplication in the affine model with a common singleton rule.
- [Arbitrary edge choices on two affine supports](affine-full-edge-support.md) extend the bound to any dense affine vertex sets, individual edge deletions and split cross edges, using mixing on triples of coordinates.
- [Complete affine singleton support](complete-singleton-support.md) gives the same bound when the paired edges are unrestricted and all available affine edges meeting singletons are kept.
- [Complete affine cross edges](complete-affine-cross-edges.md) allow arbitrary graphs inside both parts and still give the same sharp coefficient.
- [Masked affine cross moments](masked-affine-cross-moments.md) reduce arbitrary affine cross-edge deletions to an optimization using subset degree caps and a shared variance constraint.
- [Sharpness with arbitrary affine cross-edge deletions](affine-cross-sharpness.md) closes that optimization and proves the same leading coefficient with arbitrary graphs inside both parts.
- [Spectral stability of the paired moments](spectral-moment-bound.md) improves the unrestricted upper coefficient to $0.5243138$ by bounding degree covariance in terms of missing codegrees.
- [Linear codegree stability](linear-codegree-stability.md) reduces the upper calculation near its maximum to constant degree profiles and improves the unrestricted coefficient to $0.524311$.
- [Spectrum at the constant-degree bound](paired-spectrum-at-equality.md) shows that approaching the bound forces shared cross edges and full pair matchings up to lower-order deletions, with a prescribed two-point cross spectrum.
- [Incidence completion obstruction](plane-incidence-spectrum.md) rules out attaining that bound with cross subgraphs of affine and projective planes, partial spreads, or rectangular incidence graphs saturating the row-degree bound.
- [Direction-disjoint cross incidence](direction-disjoint-cross-graphs.md) reduces the quadratic-function construction at equality to the plane obstruction and gives a noncollinear reciprocal example with a rectangular completion.
- [Singleton pencil covers](singleton-pencil-bound.md) give the sharp coefficient $0.5180287852\ldots$ with arbitrary deletions on plane cross incidence and arbitrary paired edges when the singleton neighborhoods have a small total pencil cover.
- [Quadratic singleton collision bound](quadratic-singleton-collision-bound.md) charges pairwise intersections to missing cross edges and gives the same sharp coefficient for quadratic singleton rules at small deletion rates.
- [Quadratic common-neighbor supports](quadratic-common-neighbor-supports.md) rule out an improvement on $L$ at any deletion rate for symmetric singleton rules whose quadratic coefficient varies with the center slope.
- [Reverse collision and center-availability bounds](constant-quadratic-singleton-rule.md) handle constant nonzero quadratic coefficients for arbitrary point sets. This gives the sharp coefficient for all symmetric degree-two rules over odd finite fields at every deletion rate.
- [Cubic singleton collision bound](cubic-singleton-collision-bound.md) gives a necessary loss inequality for cubic intercept rules with a bilinear slope term and vertical-fiber point selection.
