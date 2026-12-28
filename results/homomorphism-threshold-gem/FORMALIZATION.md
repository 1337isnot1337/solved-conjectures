# Lean formalization of the homomorphism threshold of the gem

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3694) with Claude Opus 5.6.

The Lean development proves every result of the [written proof](PROOF.md): Lemma 1, the upper bound, Proposition 2 and the Theorem. No published theorem is assumed. The triangle removal lemma and the Andrásfai–Erdős–Sós theorem come from Mathlib.

The main module is [GemHomThreshold.lean](../../lean/Conjectures/GemHomThreshold.lean). All names below are in the namespace `GemHomThreshold`.

## Definitions

- `gem` is the path $`P_4`$ and one more vertex joined to all four, a graph on `Unit ⊕ Fin 4`. "Gem-free" is Mathlib's `SimpleGraph.Free`: there is no copy as a subgraph, induced or not.
- `homSet H` is the set of real numbers $`\alpha\ge0`$ for which there is one finite $`H`$-free graph $`F`$ such that every finite $`H`$-free graph $`G`$ with $`\delta(G)\ge\alpha|G|`$ has a homomorphism to $`F`$. `homThreshold H` is its infimum.
- `graphVCDim G` is Mathlib's VC-dimension of the family of all neighbourhoods $`N(v)`$. `graphVCDim_le_iff` states that it is at most $`d`$ exactly if every shattered set has at most $`d`$ elements.
- `vcHomSet H` is the same as `homSet H`, except that for each number $`d`$ there is a graph $`F`$ and only graphs $`G`$ of VC-dimension at most $`d`$ count. The number $`\alpha`$ has to work for every $`d`$. `vcHomThreshold H` is the infimum.

## Main theorems

The Theorem says that both thresholds of the gem are $`\frac25`$:

**Lean excerpt**

```lean
theorem homThreshold_gem : homThreshold gem = 2 / 5 ∧ vcHomThreshold gem = 2 / 5
```

`homThreshold_gem_ne` states that $`\delta_{\hom}(P_4^+)\ne\frac13`$. `mem_homSet` shows that every $`\alpha\gt\frac25`$ lies in `homSet gem`, and `le_of_mem_vcHomSet` shows that no $`\alpha\lt\frac25`$ lies in `vcHomSet gem`.

The upper bound, which is also Remark 2 of the written proof:

**Lean excerpt**

```lean
theorem large_gem_free_colorable {ε : ℝ} (hε : 0 < ε) : ∃ n₀ : ℕ, ∀ (V : Type) [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj], gem.Free G → n₀ ≤ Fintype.card V →
      (2 / 5 + ε) * Fintype.card V ≤ G.minDegree → G.Colorable 4
```

Proposition 2, for all positive integers $`k`$ and $`N`$:

**Lean excerpt**

```lean
theorem proposition_two {k N : ℕ} (hk : 0 < k) (hN : 0 < N) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj), gem.Free G ∧
      Fintype.card V = 5 * k * N + 180 * k ∧ 2 * k * N ≤ G.minDegree ∧ graphVCDim G ≤ 10 ∧
      ∀ (X : Type) [Fintype X] (F : SimpleGraph X), gem.Free F → Fintype.card X < 3 * k →
        IsEmpty (G →g F)
```

## Where each step is

| Written proof | Lean | File |
| --- | --- | --- |
| Gem-free graphs have no $`P_4`$ in a neighbourhood | `gem_free_iff_neighborSet` | [Basic.lean](../../lean/Conjectures/GemHomThreshold/Basic.lean) |
| Lemma 1 | `lemma_one_components`, `lemma_one_edges`, `lemma_one_odd_walk` | [Basic.lean](../../lean/Conjectures/GemHomThreshold/Basic.lean) |
| The graph of Proposition 2, its order and minimum degree | `host`, `arc_eq_iff`, `HV.card_eq`, `host_minDegree` | [Host.lean](../../lean/Conjectures/GemHomThreshold/Host.lean) |
| It is gem-free | `host_free` | [Host.lean](../../lean/Conjectures/GemHomThreshold/Host.lean) |
| The Claim, and no small gem-free image | `claim`, `host_no_small_image` | [Host.lean](../../lean/Conjectures/GemHomThreshold/Host.lean) |
| VC-dimension at most 10 | `shat_a`, `shat_b`, `shat_yz`, `shat_v`, `host_vcDim` | [VC.lean](../../lean/Conjectures/GemHomThreshold/VC.lean) |
| Step 1 | `card_triangles`, `partition_of_triangleFree` | [Upper.lean](../../lean/Conjectures/GemHomThreshold/Upper.lean), [Colour.lean](../../lean/Conjectures/GemHomThreshold/Colour.lean) |
| Steps 2 to 4 | `same_le_other`, `step_three_count`, `same_card_le_one` | [Upper.lean](../../lean/Conjectures/GemHomThreshold/Upper.lean), [Colour.lean](../../lean/Conjectures/GemHomThreshold/Colour.lean) |
| 4-colourability | `colorable_four`, `colorable_of_small` | [Upper.lean](../../lean/Conjectures/GemHomThreshold/Upper.lean), [Colour.lean](../../lean/Conjectures/GemHomThreshold/Colour.lean) |
| Remark 1, for all $`k\ge2`$ and $`N\ge1`$: not 4-colourable | `host_not_colorable` | [GemHomThreshold.lean](../../lean/Conjectures/GemHomThreshold.lean) |

## Small differences from the written proof

- Step 1 uses the weaker bound of $`n^2`$ instead of $`n^2/3`$ triangles, and slightly different constants.
- The two parts of a cut are given by a function to `Bool`, so the cases $`v\in A`$ and $`v\in B`$ are one case.
- A set of $`s`$ vertices of $`V`$ gets at most $`2s+1`$ traces from $`B`$ instead of $`2s`$. For five vertices this is at most 11, but there are 15 subsets with three or four elements, and only vertices of $`B`$ can have such a trace.
- The graph $`F`$ for the upper bound is the disjoint union of all gem-free graphs on the vertex sets `Fin m` with $`m\lt\max(n_0,5)`$. This includes $`K_4`$.

## Not covered

Two statements around the proof rest on other papers and are not formalized: the chromatic threshold of the gem is $`\frac13`$, and the wheel $`K_{1,2,2}`$ has homomorphism threshold $`\frac25`$ (Remark 3). The Theorem does not use them. The program `check_host.py` is not part of the formalization either.

All proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound`.
