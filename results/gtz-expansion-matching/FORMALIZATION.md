# Lean formalization

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3927) with Claude Opus 5.6.

The Lean module is [`GtzExpansionMatching.lean`](../../lean/Conjectures/GtzExpansionMatching.lean), with its submodules in [`GtzExpansionMatching/`](../../lean/Conjectures/GtzExpansionMatching). All names below are in the namespace `GtzExpansionMatching`.

Theorem 1, Corollary 2 (Gerbner, Tompkins and Zhou, Conjecture 4.4), Lemmas 2 to 7 and the examples of Section 8 are formalized. The extremal results that the written proof cites are proved in the module or taken from Mathlib, so no theorem has a published result as a hypothesis. The only axioms used are `propext`, `Classical.choice` and `Quot.sound`.

## Definitions

- A hypergraph is a `Finset (Finset β)`. `HasExpansion G r H` says that there is an injective map of all vertices of $`G^r`$ (core vertices, including isolated ones, and $`r-2`$ new vertices for each edge) into the vertex type under which every hyperedge of $`G^r`$ belongs to `H`.
- `HasMatching H m` says that `H` has `m` pairwise disjoint hyperedges.
- `exNumber G r s n` is the largest size of an `r`-uniform hypergraph on `Fin n` with no copy of $`G^r`$ and no `s + 1` disjoint hyperedges.
- `mPrime G k` is $`m^\prime(G)`$: the least number of edges whose deletion, after deleting an independent set, leaves chromatic number $`k-2`$.
- `mStar G k` is $`m^*(G)`$: the least number of edges between two colour classes of a proper $`(k-1)`$-colouring of $`G`$ minus an independent set.
- `fval k r m s n` is $`f_m(n,s)`$, and `bet r k` is $`\beta`$.

## Main statements

The hypotheses are $`r \ge 3`$, $`k \gt r`$ and $`\chi(G) = k`$. The term $`o(n^{r-1})`$ is stated as: for every $`\gamma \gt 0`$ the error is at most $`\gamma n^{r-1}`$ for all large $`n`$, or with Mathlib's little-o.

**Lean excerpt**

```lean
theorem theorem1 (hr : 3 ≤ r) (hk : r < k) (hχ : G.chromaticNumber = k) :
    ∃ s0 : ℕ, ∀ s ≥ s0, ∀ γ > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      fval k r (mPrime G k) s n - γ * (n : ℝ) ^ (r - 1) ≤ exNumber G r s n ∧
      (exNumber G r s n : ℝ) ≤ fval k r (mStar G k) s n + γ * (n : ℝ) ^ (r - 1)

theorem conjecture_4_4 (hr : 3 ≤ r) (hk : r < k) (hχ : G.chromaticNumber = k)
    (hyp : ∃ U : Finset V, G.IsIndepSet U ∧ (G.induce (↑U)ᶜ).chromaticNumber = (k - 1 : ℕ) ∧
      ∃ col : V → Fin (k - 1), ProperOff G U col ∧
        ∃ i j, i ≠ j ∧ between G U col i j = mPrime G k) :
    ∃ s0 : ℕ, ∀ s ≥ s0,
      (fun n : ℕ => (exNumber G r s n : ℝ) - fval k r (mPrime G k) s n)
        =o[atTop] fun n : ℕ => (n : ℝ) ^ (r - 1)
```

The two halves of Theorem 1 are also `lower_bound` (for every $`s \ge m^\prime(G)`$) and `upper_bound`.

## Numbered statements

| Written statement | Lean name | Notes |
| --- | --- | --- |
| Theorem 1 | `theorem1` | |
| Corollary 2 | `conjecture_4_4` | |
| Lower bound (Section 2) | `lower_bound` | |
| Lemma 2 | `lemma2` | Stated for any $`\lambda \ge 0`$; freeness from $`G^r`$ is not needed. |
| Lemma 3 | `lemma3_shadow`, `lemma3_support` | |
| Lemma 4 | `lemma4` | Contrapositive form: the parts of a complete multipartite subgraph in a common support give $`G^r`$. |
| Lemma 5 | `lemma5` | `pr` counts ordered pairs. |
| Lemma 6 | `lemma6` | Gives the written bound on the shadow-bad set, and that the union has at most $`\varepsilon N`$ vertices. The bound on the universal vertices uses $`M_6=\lceil 4v_G/c_3^q\rceil`$ (written: $`\lceil 2v_G/c_3^q\rceil`$), and $`c_{\mathrm{univ}}=c_3^q/(2\binom{M_6}{v_G})`$ replaces the written $`(c_3^q/2)^{v_G}`$. |
| Lemma 7 | `lemma7` | The conditions on the constants, and the bound from Lemma 6, are hypotheses. The conclusion is the structure `Blowup`. |
| Section 7 | `link_upper` | The upper bound, for the system of links. |
| Section 8 | `example_complete_multipartite` | |

The lemmas are stated for a system of `s` links on a vertex type `W`, which plays the role of $`C^*`$. The constants are not all the ones chosen in Section 3.

## Cited results

| Cited result | Lean name |
| --- | --- |
| Erdős 1964 | `erdos_box`, for tuples in $`t`$ coordinates |
| Kővári–Sós–Turán | `kovari_sos_turan` |
| Graph removal lemma | `clique_removal`, for cliques, from Mathlib's regularity lemma |
| Erdős–Simonovits stability | `stability`, proved from Füredi's inequality |
| Fisher–Ryan | `fisher_ryan` |
| Maclaurin | `maclaurin` |

## Not covered

The lemmas and cited results are stated for vertex types in `Type`; the main theorems allow any universe.

Not formalized: the comparison of the two bounds of Theorem 1 (they differ by at most $`(m^*(G)-m^\prime(G))\binom{n}{r-1}+o(n^{r-1})`$), the error term $`O(n^{r-2})`$ for the number of hyperedges of the construction (`lower_bound` gives $`o(n^{r-1})`$), and the remarks on exact results for cliques from other papers.
