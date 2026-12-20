# Lean formalization of the general-position Nordhaus–Gaddum bounds

The module `Conjectures.GeneralPositionNordhausGaddum` proves both general-position assertions of the [written proof](PROOF.md) for every finite simple graph, together with the mixed inequality (1). Gallai's lower bound for critical graphs, which the written proof cites from the literature, is also proved here. No result is taken as a hypothesis. All declarations live in the namespace `GeneralPositionNordhausGaddum`.

## Definitions

- `IsGPSet G S`: no walk `p` from `u` to `w` with `p.length = G.dist u w` has three distinct vertices of `S` in its support. Geodesics are therefore the shortest walks measured by Mathlib's `SimpleGraph.dist`. Vertices in different components are joined by no walk and impose no condition, so disconnected graphs are handled as in the written proof.
- `IsIGPColoring G f`: every colour class of `f` is independent in `G` (`G.IsIndepSet`) and in general position.
- `igpChromaticNumber G`: the least $k$ with an independent general-position colouring `V → Fin k`. This is $`\chi_{gp,i}(G)`$.
- `chiOn J S`: the chromatic number of the induced subgraph $J[S]$. The lemma `chromaticNumber_le_chiOn` shows that Mathlib's `chromaticNumber` is at most `chiOn J univ`.

## Main theorems

With $n$ the number of vertices (`Fintype.card V`) and $\overline{G}$ the complement `Gᶜ`:

- `igp_add_igp_compl_le`: $`\chi_{gp,i}(G)+\chi_{gp,i}(\overline{G})\le n+1`$.
- `igp_mul_igp_compl_le`: $`\chi_{gp,i}(G)\,\chi_{gp,i}(\overline{G})\le ((n+1)/2)^2`$ in the reals.
- `igp_add_chiOn_compl_le` and `igp_add_chromaticNumber_compl_le`: inequality (1), $`\chi_{gp,i}(G)+\chi(\overline{G})\le n+1`$, first with `chiOn Gᶜ univ` and then with Mathlib's `Gᶜ.chromaticNumber` in `ℕ∞`.
- `gallai`: if $J[C]$ is vertex-critical and its complement is connected, then $2\chi(J[C])\le |C|+1$.
- `matchingLemma`: the matching lemma of the written proof, for every vertex-critical induced subgraph with connected complement.

**Lean excerpt**

```lean
theorem igp_add_igp_compl_le [Fintype V] (G : SimpleGraph V) :
    igpChromaticNumber G + igpChromaticNumber Gᶜ ≤ Fintype.card V + 1

theorem igp_mul_igp_compl_le [Fintype V] (G : SimpleGraph V) :
    (igpChromaticNumber G * igpChromaticNumber Gᶜ : ℝ) ≤ ((Fintype.card V + 1) / 2) ^ 2

theorem igp_add_chromaticNumber_compl_le [Fintype V] (G : SimpleGraph V) :
    (igpChromaticNumber G : ℕ∞) + Gᶜ.chromaticNumber ≤ Fintype.card V + 1
```

## Proof structure

| File | Content |
| --- | --- |
| `Basic.lean` | Definitions; colourings, components and matchings inside a vertex set |
| `TutteBerge.lean` | Tutte–Berge barrier, `exists_barrier`, derived from Mathlib's Tutte theorem |
| `Matching.lean` | The matching lemma given Gallai's order bound, `matchingProperty_of_order` |
| `GallaiPrelim.lean`, `Gallai.lean` | Gallai's theorem |
| `Coloring.lean` | The component colouring and inequality (1) from the matching lemma |
| `Orientation.lean` | One graph of each complementary pair has all components of diameter at most three, so its independent general-position chromatic number is at most its chromatic number; the sum and product bounds follow |

The proof of `gallai` takes an optimal colouring of $J[C]$ with the fewest singleton classes. Its classes of size at most two form a maximum matching of the complement on the small-class vertices, and its deficiency $d$ satisfies $d\ge 2$ when $2\chi\ge |C|+2$. A Tutte–Berge barrier of maximum size leaves only odd, factor-critical components, each with exactly one exceptional vertex. Components reachable from the unmatched ones by alternating reassignment of barrier vertices can each be freed by another maximum matching. The fewest-singletons choice then shows that these components have no complement edges to the large classes and need at least $(|K|+1)/2$ colours each. Counting gives

```math
\chi\bigl(J[C\setminus A^{*}]\bigr)\ \ge\ \chi(J[C]),
```

where $`A^{*}`$ is the set of barrier vertices assigned to freed components. Criticality forces $`A^{*}`$ to be empty. The freed components, of which there are at least two, are then separated in the complement, which contradicts its connectivity.

## Coverage and checks

The formalization is complete for the stated theorems: the sum bound, the product bound and inequality (1) for every finite simple graph, connected or not. Gallai's theorem and the Tutte–Berge barrier are proved inside the development rather than assumed. The module does not formalize the finite checker `verify.py` or the monophonic product assertion, which is a separate result.

`lake build Conjectures.GeneralPositionNordhausGaddum` succeeds. Each file also compiles with `lake env lean -DwarningAsError=true`. `#print axioms` for `gallai`, `igp_add_chiOn_compl_le`, `igp_add_chromaticNumber_compl_le`, `igp_add_igp_compl_le` and `igp_mul_igp_compl_le` reports only `propext`, `Classical.choice` and `Quot.sound`. The module is imported by `lean/Conjectures.lean`, and these theorems are registered in the axiom audit of `scripts/verify_lean.sh`.

[Lean source](../../lean/Conjectures/GeneralPositionNordhausGaddum.lean). Supporting files: [`Basic.lean`](../../lean/Conjectures/GeneralPositionNordhausGaddum/Basic.lean), [`TutteBerge.lean`](../../lean/Conjectures/GeneralPositionNordhausGaddum/TutteBerge.lean), [`GallaiPrelim.lean`](../../lean/Conjectures/GeneralPositionNordhausGaddum/GallaiPrelim.lean), [`Matching.lean`](../../lean/Conjectures/GeneralPositionNordhausGaddum/Matching.lean), [`Gallai.lean`](../../lean/Conjectures/GeneralPositionNordhausGaddum/Gallai.lean), [`Coloring.lean`](../../lean/Conjectures/GeneralPositionNordhausGaddum/Coloring.lean), [`Orientation.lean`](../../lean/Conjectures/GeneralPositionNordhausGaddum/Orientation.lean).
