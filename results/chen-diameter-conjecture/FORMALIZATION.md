# Lean formalization of the diameter bound for neighbor counts

[Farzan Ahmed Hossain](https://github.com/1337isnot1337/solved-conjectures/pull/3817) contributed the Lean formalization with Claude Opus 5.6.

Lean proves the theorem of the [written proof](PROOF.md) in full, with the stated constants. No published theorem is assumed. The regularity reduction and the bound at $`s=2`$ for $`a\le c`$, which the written proof cites, are proved in the development. For graphs with two degrees, a variance estimate proved here replaces the cited logarithmic theorem and gives the same final bounds.

The main file is [ChenDiameterConjecture.lean](../../lean/Conjectures/ChenDiameterConjecture.lean). All names below are in the namespace `ChenDiameterConjecture`.

## The class of graphs

`IsLocalGraph G s c a k` says that `G` is a connected simple graph with a vertex of degree $`k`$ and no vertex of larger degree, that its girth is $`2s-1`$ or $`2s`$, and that for all vertices $`x,y`$

* if $`d(x,y)=s`$, then exactly $`c`$ neighbors of $`x`$ are at distance $`s-1`$ from $`y`$;
* if $`d(x,y)=s-1`$, then exactly $`a`$ neighbors of $`x`$ are at distance $`s-1`$ from $`y`$.

Distance, girth and diameter are those of Mathlib. The graph may be infinite, with finite neighborhoods. Mathlib’s `diam` is zero when distances are unbounded, so each theorem also states `G.ediam ≠ ⊤`, which says that the diameter is finite.

**Lean excerpt**

```lean
structure IsLocalGraph (G : SimpleGraph V) [G.LocallyFinite] (s c a k : ℕ) : Prop where
  connected : G.Connected
  degree_le : ∀ v, G.degree v ≤ k
  exists_degree : ∃ v, G.degree v = k
  girth_eq : G.girth = 2 * s - 1 ∨ G.girth = 2 * s
  count_c : ∀ x y, G.dist x y = s → #{z ∈ G.neighborFinset x | G.dist z y = s - 1} = c
  count_a : ∀ x y, G.dist x y = s - 1 → #{z ∈ G.neighborFinset x | G.dist z y = s - 1} = a
```

## Diameter bounds

Each bound assumes $`a\le c`$.

| Theorem | Range | Bound |
|---|---|---|
| `IsLocalGraph.diam_le_linear` | $`s\ge2`$, $`2\le c\le k`$ | $`2^{25}(s-1)^3k/c`$ |
| `IsLocalGraph.diam_le_linear_of_exists` | $`s\ge2`$, $`c\ge2`$, some pair at distance $`s`$ | $`2^{25}(s-1)^3k/c`$ |
| `IsLocalGraph.diam_le_log` | $`s\ge3`$, $`3\le c\le k`$ | $`2^{25}(s-1)^3\log k/\log c`$ |
| `IsLocalGraph.diam_le_log_large` | the same, with $`k\ge2^{24}(s-1)^2`$ | $`134(s-1)\log k/\log c`$ |
| `IsLocalGraph.diam_le_elementary` | $`s\ge2`$, $`c\ge2`$ | $`2(s-1)k`$ |
| `IsLocalGraph.diam_le_two` | $`s=2`$, $`c\ge2`$ | $`2k/c+1`$ |

**Lean excerpt**

```lean
theorem IsLocalGraph.diam_le_linear (H : IsLocalGraph G s c a k)
    (hs : 2 ≤ s) (hc : 2 ≤ c) (hck : c ≤ k) (hac : a ≤ c) :
    G.ediam ≠ ⊤ ∧ (G.diam : ℝ) ≤ 2 ^ 25 * ((s : ℝ) - 1) ^ 3 * (k / c)

theorem IsLocalGraph.diam_le_log (H : IsLocalGraph G s c a k)
    (hs : 3 ≤ s) (hc : 3 ≤ c) (hck : c ≤ k) (hac : a ≤ c) :
    G.ediam ≠ ⊤ ∧
      (G.diam : ℝ) ≤ 2 ^ 25 * ((s : ℝ) - 1) ^ 3 * (Real.log k / Real.log c)
```

`exists_linear_constant` states the linear bound with the constant chosen before the graph, as in the conjecture, for $`c\le k`$. `IsLocalGraph.diam_le_of_rpow_le` is the bound $`2^{25}(s-1)^3/\varepsilon`$ when $`s,c\ge3`$, $`a\le c\le k`$ and $`c\ge k^\varepsilon`$. The cycles of length $`2s`$ are an example with a pair at distance $`s`$ (`even_cycle_isLocalGraph`, `even_cycle_diam`).

## The empty layer

`cycle_isLocalGraph` shows that the cycle of length $`2s-1`$ satisfies the conditions with $`a=1`$, $`k=2`$ and every $`c`$, and `cycle_diam` that its diameter is $`s-1`$. `no_linear_bound_without_le` concludes that for each $`s\ge2`$ no constant $`C`$ gives the bound $`Ck/c`$ when $`c\le k`$ is dropped. `IsLocalGraph.le_of_dist_eq` proves $`c\le k`$ whenever the distance $`s`$ occurs.

## The numbered equations

The Lean statements keep $`h`$ unnormalized and multiply out denominators. Write $`t=s-1`$. The structure `Core G t c a` records the local facts that follow from the girth and the two counts.

| Written proof | Lean |
|---|---|
| (1) | `Core.transport` and `Core.ball_sub`, with the contraction in `Core.ballAvg_contract` |
| (2) | `Core.inner_regular` and `Core.sum_shell` |
| (3) | `Core.norm_shell_regular` and `Core.norm_shell_le` |
| (4) | `Core.transport_sum` |
| (5) | `Core.sum_sq_coeff` and `Core.sum_sq_coeff_le` |
| (6) | `Core.row_sum`, `Core.total_row_sum` and `Core.norm_row_sum_le` |
| (7) | `IsLocalGraph.variance_estimate`, and `Core.localSD_ballAvg` without suprema |

Equation (7) is proved for bounded $`f`$ on regular graphs with $`s\ge3`$, $`2\le c\le k`$, $`a\le c`$ and $`k\ge s`$. The version without suprema does not need $`f`$ to be bounded.

## Where the Lean proof differs

* **Regularity.** `IsLocalGraph.regular_or_two_degrees` applies when the distance $`s`$ occurs and $`c\ge2`$. The graph is $`k`$-regular, or $`a=0`$, $`s`$ is odd and there are two degrees, both at least $`c`$, that differ across every edge. The proof first shows by weighted counting that vertices at distance $`s-1`$ have equal degrees.
* **Scale two.** `Core.dist_le_scale_two` compares the neighbor sums of a Lipschitz function at two vertices at distance two by transport through one common neighbor. The terms at the other $`c-1`$ common neighbors nearly cancel.
* **Two degrees.** The written proof cites a logarithmic theorem for $`a=0`$. `Core.localSD_sphAvg` proves the analogue of (7) for averages over spheres of the even radius $`s-1`$. It leads to the constants in the table above. The intermediate bound $`23(s-1)\log k/\log c`$, which the written proof derives from the citation for this case, is not formalized.
* **Iteration.** `dist_le_log_of_contraction` treats both cases. It compares values at distance two directly in place of the final lazy walk step.
* **Small cases.** The elementary bound is proved without regularity.

## Files

* [Basic.lean](../../lean/Conjectures/ChenDiameterConjecture/Basic.lean): definitions, consequences of the girth, equal degrees at distance $`s-1`$.
* [Transport.lean](../../lean/Conjectures/ChenDiameterConjecture/Transport.lean): equation (1) and the elementary bound.
* [Degrees.lean](../../lean/Conjectures/ChenDiameterConjecture/Degrees.lean): the regularity reduction and sphere sizes.
* [Branches.lean](../../lean/Conjectures/ChenDiameterConjecture/Branches.lean): the identities in (2) to (6).
* [Variance.lean](../../lean/Conjectures/ChenDiameterConjecture/Variance.lean): the inequalities in (3), (5) and (6), and equation (7).
* [TwoDegrees.lean](../../lean/Conjectures/ChenDiameterConjecture/TwoDegrees.lean): sphere averages for $`a=0`$.
* [Iteration.lean](../../lean/Conjectures/ChenDiameterConjecture/Iteration.lean) and [Commute.lean](../../lean/Conjectures/ChenDiameterConjecture/Commute.lean): the iteration and the commutation of the averages.
* [ScaleTwo.lean](../../lean/Conjectures/ChenDiameterConjecture/ScaleTwo.lean): the bound at $`s=2`$.
* [Diameter.lean](../../lean/Conjectures/ChenDiameterConjecture/Diameter.lean): all distance bounds.
* [EmptyLayer.lean](../../lean/Conjectures/ChenDiameterConjecture/EmptyLayer.lean): the odd cycles.

The proofs contain no `sorry`. They use only the axioms `propext`, `Classical.choice` and `Quot.sound`.
