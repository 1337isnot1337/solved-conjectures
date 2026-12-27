# Lean formalization of Baek's laced cups

The written result of [PROOF.md](PROOF.md) is formalized in
[`BaekLacedCups.lean`](../../lean/Conjectures/BaekLacedCups.lean), namespace `BaekLacedCups`. It
uses no `sorry`, custom axiom or `native_decide`; the axioms of the theorems below are
`propext`, `Classical.choice` and `Quot.sound`.

## Main theorem

**Lean excerpt**

```lean
theorem interweaving (n k N : ℕ) (hn : 3 ≤ n) (hk : 1 ≤ k)
    (hN : Nat.choose (n - 1) 2 + k ≤ N) (C : Coloring N)
    (hcap : ∀ p q : Fin N, ¬ Chain C false 3 p q)
    (hcup : ∀ p q : Fin N, ¬ Chain C true (n - 1) p q) :
    ∃ p q : Fin k → Fin N, StrictMono p ∧ StrictMono q ∧
      (∀ i j : Fin k, p i ≤ q j) ∧
      ∀ i : Fin k, Laced C n (p i) (q i)
```

This is Baek's Conjecture 5 for every $`n\ge3`$, every $`k\ge1`$ and every number $`N`$ of
ordered vertices at least $`\binom{n-1}{2}+k`$. It concerns arbitrary two-colourings of the
triples, with no geometric condition.

## Definitions

* `Coloring N` is a function `Fin N → Fin N → Fin N → Bool`. Only increasing triples are
  inspected. `true` is the cup colour and `false` is the cap colour.
* `Chain C b m p q` says that there is an increasing sequence of $`m+1`$ vertices from
  $`p`$ to $`q`$ whose consecutive triples all have colour $`b`$. So `Chain C false 3` is a
  cap on four vertices and `Chain C true (n - 1)` is a cup on $`n`$ vertices.
* `Laced C n p q` says that there is a cup on $`n-1`$ vertices from $`p`$ to $`q`$, a cup
  ending at $`p`$ and a cup starting at $`q`$, the last two with vertex counts adding to
  $`n-1`$.

These agree with the definitions of the
[formalization goal](../../integrations/prove2me/Definitions/Def_Prove2MeBaekLacing.lean), and the
goal statement follows from `interweaving` by direct application.

## Statements of the written proof

| Written claim | Lean name |
| --- | --- |
| Labels on a cap triple are 2 then 1 | `cap_labels` |
| Every admissible path is a cup | `chain_of_path` |
| $`a\le b`$, $`c\le d`$, $`a+d\le u`$, $`b+c\le u`$ | `rankA_le_rankB`, `rankC_le_rankD`, `rankA_add_rankD`, `rankB_add_rankC` |
| Strict increase of the ranks along edges | `rankA_lt`, `rankD_lt`, `rankB_lt`, `rankC_lt` |
| Lacing witnesses exist exactly when $`b(p)+d(q)\ge u-1`$ | `witnesses_iff` |
| One-cup lemma for every ordered graph with two edge labels | `one_path` |
| No end precedes a start | `start_le_end` |
| Cell bounds, strict increases, distinct cells, product order | `cell_bounds`, `cell_step`, `cell_inj`, `lt_of_cell_le` |
| The rules agree at a vertex that is a start and an end | `rules_agree` |
| At most $`\binom{u+2}{2}`$ vertices | `card_le`, `card_le_choose` |
| Cells of starts and ends | `cell_start`, `cell_end` |
| Turn of a path in the reordered graph, and the length bounds in every restriction | `new_path`, `bounded_new`, `turned_of_path`, `length_le_of_end`, `length_le_of_start` |
| Transfer of paths of length $`u`$ to the old graph | `transfer`, `old_path` |
| Matching of $`k`$ starts and ends | `matching` |
| Exchanging pieces of paths to sort the starts, then the ends | `sort_paths`, `sorted_paths` |
| Sorted indices satisfy $`j_r\le i_r+1`$ | `sorted_le` |

Here $`u=n-2`$. The one-cup case is also stated for colourings as `one_laced_cup`.
`lt_of_hypotheses` shows that the hypotheses force $`k\lt n`$. `mutually_interweaved_iff` shows
that for $`k\ge2`$ the indexed order of endpoints is equivalent to pairwise interweaving in the
sense of Definition 4.4, stated here as `Interweaved`. `three_vertex_example` is the case
$`n=3`$, $`k=2`$ where the last start equals the first end.

## Route

The proof follows the written one. Kőnig's theorem is taken from
`RainbowSevenCycle.konig_bipartite_matching` in the shared package. The two sortings are one
exchange lemma, `sort_paths`, applied to the rightward parts read by columns and to the upward
parts read from the top row downwards. Instead of exchanging adjacent inversions one at a time
until none remain, it takes an arrangement that maximizes a weighted sum of the start heights.

## Further claims of the written pages

| Lean theorem | Statement |
|---|---|
| `witnesses_iff_cells`, `restricted_witnesses_le`, `equal_increments` | the witness criterion in cell coordinates and the increment rule |
| `R1_new`, `R2_new`, `turned_isPath` | the sorted paths are admissible in the new graph |
| `Chain.shorten`, `laced_of_le` | witnesses may be shortened |
| `extremal_example`, `interweaving_sharp` | the hypotheses hold on $`\binom{n}{2}`$ vertices, so the theorem applies with $`k=n-1`$ for every $`n\ge3`$ |

## Not covered

The literature comparison in [REVIEW.md](REVIEW.md) is not formalized; this includes its account
of earlier boundary cases and the relation to the planar convex polygon problem. The remark that shorter
paths of the reordered graph need not transfer is not used and is not formalized.
