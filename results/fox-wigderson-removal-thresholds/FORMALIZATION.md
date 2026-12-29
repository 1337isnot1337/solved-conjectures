# Lean formalization of the results on removal thresholds

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed [the Lean proofs](https://github.com/1337isnot1337/solved-conjectures/pull/3874) with Claude Opus 5.6.
Claude wrote the [two proofs](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/fox-wigderson-removal-thresholds/REVIEW.md) for Cinna Davis’s project.

The module [FoxWigdersonRemovalThresholds](../../lean/Conjectures/FoxWigdersonRemovalThresholds.lean) proves every numbered statement of [PROOF.md](PROOF.md) and [SPECTRUM.md](SPECTRUM.md). There are no assumed theorems: of the published results that the two texts cite, everything that the Lean proofs need is proved in the module; see the last section. All names below are in the namespace `FoxWigdersonRemovalThresholds`.

## Definitions

The definitions are in [Defs](../../lean/Conjectures/FoxWigdersonRemovalThresholds/Defs.lean).

- `linRemovalThreshold H` and `fwPolyRemovalThreshold H` follow Definition 1.4 of Fox and Wigderson. `fwDensity ε H γ` is the supremum of the numbers $`\delta\in[0,1]`$ such that every graph with $`n`$ vertices, minimum degree at least $`\gamma n`$ and at most $`\delta n^h`$ copies of $`H`$ can be made $`H`$-free by deleting at most $`\varepsilon n^2`$ edges. Copies are injective homomorphisms. The thresholds are the infima of the $`\gamma\in[0,1]`$ for which some $`\mu\gt0`$ has $`\delta(\varepsilon,H;\gamma)\ge\mu\varepsilon`$, respectively $`\delta(\varepsilon,H;\gamma)\ge\mu\varepsilon^{1/\mu}`$, for all $`\varepsilon\in(0,1)`$.
- `PolynomialRemovalThresholdsDense.polyRemovalThreshold` is the form of the polynomial threshold with edge-disjoint copies. `fwPolyRemovalThreshold_eq` proves that both forms agree for every graph with an edge.
- `chromaticThreshold H` is the infimum of the $`\gamma\ge0`$ for which the chromatic number is bounded on the $`H`$-free graphs with minimum degree at least $`\gamma n`$. `K123HomThreshold.homThreshold H` is the infimum of the $`\gamma\ge0`$ for which one finite $`H`$-free graph receives a homomorphism from all of them.
- `IsCriticalEdge`, `IsNearAcyclic` and `IsRNearAcyclic` are the notions of the first text.

## The first text

- **Theorem 1** is `chromaticThreshold_le_linRemovalThreshold`: $`\delta_\chi(H)\le\delta_{\text{lin-rem}}(H)`$ for every finite graph $`H`$. `sixth_order_impossible` is the consequence for the sixth order. `threshold_constraints` states it together with the two trivial inequalities $`\delta_\chi\le\delta_{\text{hom}}`$ and $`\delta_{\text{poly-rem}}\le\delta_{\text{lin-rem}}`$. By Theorem 2 these three inequalities are the only restrictions on the strict orders.
- **Theorem 2** is `theorem_2`: each of the other five strict orders occurs.
- **Proposition 3** is `le_linRemovalThreshold_of_not_near`, with $`r=p+3`$.
- **Lemma 4** is `lemma_4`, without the assumption on the chromatic number.
- **Lemma 5** is `lemma_5`.
- **Lemma 6** is `lemma_6`: two disjoint copies of the graph `pathStars` have chromatic number 3 and the thresholds $`\frac15,\frac13,\frac12`$.

Lemmas 5 and 6 use `polyRemovalThreshold`. `fwPolyRemovalThreshold_sum` and `fwPolyRemovalThreshold_pathStars` give the same for `fwPolyRemovalThreshold`.

There are two small differences in the examples. The graph `pathStars` has two new vertices for every triple of vertices of $`P_c`$, given as a map from three indices (entries may repeat, and each order counts separately), and not only for the mixed triples; the maps that are not such triples give isolated vertices. The first base graph for Theorem 2 consists of two disjoint five-cycles, whose thresholds $`0,\frac15,\frac12`$ are `thresholds_two_five_cycles`. The value $`\frac14`$ of the linear removal threshold of a single five-cycle is not formalized.

**Lean excerpt**

```lean
theorem chromaticThreshold_le_linRemovalThreshold (H : SimpleGraph W) :
    chromaticThreshold H ≤ linRemovalThreshold H
```

## The second text

The graph with vertex set `SpecVertex m i` called `specGraph m i` is $`H_i`$ for $`r=m+4`$. It is built from the Vega graph `vega i`, the blow-up `tripleBlowup`, the graph `gadget` and the join `joinClique`. The vertex `inl j` of `vega i` is the vertex $`j+1`$ of the text, and `vega_gg_iff_modEq` describes the edges between these vertices by differences modulo $`3i-1`$.

- **Theorem 1** is `spectrum_theorem_1`: for $`r\ge4`$ and all $`i\ge2`$ the graph $`H_i`$ has chromatic number $`r`$, a critical edge and a linear removal threshold greater than $`\lambda_r`$, and these thresholds tend to $`\lambda_r`$. `infinite_linSpectrum` states that infinitely many values occur, and `accPt_linSpectrum` that $`\lambda_r`$ is an accumulation point of the values.
- **Lemma 2** consists of `vega_cliqueFree`, `vega_common`, `vega_twinFree`, `vega_connected` and `vega_five`.
- **Lemma 3** consists of `sum_vegaWeight`, `le_sum_vegaWeight` and `third_lt_ratio`.
- **Lemma 4** is `card_le_of_catProd_hom`.
- **Lemma 5** consists of `chromaticNumber_critGraph` and `chromaticNumber_critGraph_delete` for (a), `critGraph_hom` for (b) and `critGraph_hom_inr` for (c). `isTriConnected_vegaTriple` proves that the graphs $`J_i`$ satisfy the assumptions.
- **Proposition 6** is `prop_6` together with `lt_specRatio`. `specRatio_four_two` is the value $`\frac{38}{63}`$ for $`r=4`$ and $`i=2`$.
- **Lemma 7** is `lemma_7` and **Proposition 8** is `prop_8`, both with $`r=p+3`$ for every $`p\ge0`$. In Proposition 8 the number $`M`$ depends only on $`p`$ and $`\alpha`$.
- **Theorem 9** is `spectrum_theorem_9`. The smaller graph is an induced subgraph of the larger one.

**Lean excerpt**

```lean
theorem infinite_linSpectrum {r : ℕ} (hr : 4 ≤ r) : (linSpectrum r).Infinite
```

## Cited theorems

These published results are proved in the module.

- Theorem A of the second text (Fox and Wigderson) is `exists_heavy_edge`, with cliques counted as ordered tuples.
- Theorem B of the second text (Goddard and Lyle) is `goddard_lyle`.
- Theorem C of the second text (Łuczak) is `Luczak.exists_target`.
- Lemma D is used in the form `copies_through`, which counts copies of a graph with some prescribed vertices.

For the first text only the parts that are needed are proved:

- the upper bounds of Allen, Böttcher, Griffiths, Kohayakawa and Morris for the chromatic threshold, and the lower bound $`\frac13`$ for a class of graphs that contains the graph of Lemma 6 (`third_le_chromaticThreshold`);
- the lower bounds for the linear removal threshold that Theorem 1 needs, namely $`\frac{r-3}{r-2}`$ in general (`le_linRemovalThreshold_general`, weaker than the bound $`\frac{3r-8}{3r-5}`$ of Gishboliner, Jin and Sudakov, which is not formalized) and $`\frac{r-2}{r-1}`$ without a critical edge (`le_linRemovalThreshold_of_no_critical`), and the value $`\frac12`$ for two disjoint copies of a graph with chromatic number 3 (`linRemovalThreshold_double`);
- the value $`\frac15`$ of the polynomial removal threshold for graphs that contain a five-cycle and map to it (`polyRemovalThreshold_eq_fifth`).

The full formula for the chromatic threshold, the theorem that the linear removal threshold has exactly three values for chromatic number 3, and the polynomial removal thresholds of longer odd cycles are not formalized. The scope remarks and the finite computer checks of the two texts are not part of the formalization either.
