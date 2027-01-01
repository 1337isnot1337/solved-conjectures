# Lean formalization

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the Lean proof in [#4019](https://github.com/1337isnot1337/solved-conjectures/pull/4019) with Claude Opus 5.6. Claude and Cinna Davis wrote the [original proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/uniqueness-threshold-invariant-spanning-trees/PROOF.md).

The theorem of the [written proof](PROOF.md) is proved in Lean, together with all lemmas that its proof uses. No theorem from the literature is assumed. The main file is [UniquenessThresholdSpanningTrees.lean](../../lean/Conjectures/UniquenessThresholdSpanningTrees.lean). It imports the files in the folder [UniquenessThresholdSpanningTrees](../../lean/Conjectures/UniquenessThresholdSpanningTrees). It also uses definitions, tools and one theorem from the [formalization of the companion example](../benjamini-schramm-minimal-spanning-forests/FORMALIZATION.md).

## Main theorems

All names are in the namespace `UniquenessThresholdSpanningTrees`.

- `exists_cayley_graph`: there is an infinite group $`\Gamma`$ with a finite generating set $`S`$ such that the Cayley graph is connected, $`p_u\lt1`$, and there is more than one infinite cluster at $`p_u`$ almost surely. The graph has a random spanning tree with a law invariant under $`\Gamma`$. It also has one with a law invariant under all automorphisms of the graph.
- `gr_spec`: the graph of the written proof has these properties for every large radius $`R`$. Also $`p_u\gt1/2`$, and the free minimal spanning forest is almost surely not connected.
- `not_several_imp_no_tree`: property (i) of the question does not imply property (ii).
- `question_11_31`: for Cayley graphs with $`p_u\lt1`$ there is no implication between the two properties in either direction. The second direction is the theorem `exists_no_tree_and_unique` of the companion example.
- `question_11_31_aut`: the same answer if the law of the spanning tree has to be invariant under all automorphisms of the graph.
- `uniqueAt_iff`: for the graph of the written proof and $`p\ge0`$, there is exactly one infinite cluster at $`p`$ almost surely if and only if $`p\gt p_u`$.
- `isLeast_pu`: for this graph $`p_u`$ is the least number such that there is exactly one infinite cluster for every larger $`p`$. So the definitions in the README and in the proof agree.
- `pu_eq`: $`p_u=p_*`$.

**Lean excerpt**

```lean
theorem exists_cayley_graph : ∃ (Γ : Type) (_ : Group Γ) (S : Set Γ), Infinite Γ ∧ S.Finite ∧
    1 ∉ S ∧ Subgroup.closure S = ⊤ ∧ (SimpleGraph.mulCayley S).Connected ∧
    pu (SimpleGraph.mulCayley S) < 1 ∧ SeveralAtThreshold (SimpleGraph.mulCayley S) ∧
    HasInvariantSpanningTree S ∧ HasAutInvariantSpanningTree (SimpleGraph.mulCayley S)
```

## Definitions

- `law G` is the law of independent uniform labels on the edges of $`G`$, and `openGraph U p` is $`G[p]`$.
- `UniqueAt G p` says that almost surely exactly one connected component of $`G[p]`$ is infinite. `pu G` is the infimum of the $`p\in[0,1]`$ with this property.
- `SeveralAtThreshold G` is property (i): almost surely the number of infinite components of $`G[p_u]`$ is larger than one.
- `HasInvariantSpanningTree S` says that there is a probability measure on the sets of edges of the Cayley graph that is invariant under all left translations and gives a spanning tree almost surely. Property (ii) is its negation. `HasAutInvariantSpanningTree G` is the same for all automorphisms of the graph $`G`$.
- `L` is the group $`\Lambda`$ with $`n=100`$. It is defined as a semidirect product, and `lamEquiv` is the isomorphism with the free product $`\mathbb Z_{100}*\mathbb Z_3`$. `A` is the amalgam of two copies of $`\mathbb Z_3*\mathbb Z_3`$ over $`\langle c\rangle`$, and `G` is the amalgam $`\Gamma=A*_C\Lambda`$. `g2Equiv` is the isomorphism of $`\Gamma`$ with the amalgam of $`C'`$ and $`\Lambda`$ over $`\langle c\rangle`$.
- `gens R` consists of $`\omega`$ and the nontrivial elements of the ball of radius $`R`$ in $`A`$. `Gr R` is the Cayley graph. Its edges join $`x`$ with $`xs`$ for every generator $`s`$, so $`\omega^{-1}`$ need not be listed.
- `Big R` is an explicit inequality that says that the radius is large. By `eventually_big` it holds for all but finitely many $`R`$.
- `aa R p` is the probability $`a(p)`$, `pS R` is $`p_*`$, and `eps R` is a number $`\varepsilon`$ as in the written proof, with other numerical constants.
- `good ω p x` says that $`x`$ is in an infinite open $`A`$-cluster. `Ex ω p` and `Un ω p` say that each face has at least one and at most one such cluster.

## Where the steps of the written proof are

| Step | Lean theorem | File |
| --- | --- | --- |
| Section 2, the union is a spanning tree | `isTree_TG` | [Tree](../../lean/Conjectures/UniquenessThresholdSpanningTrees/Tree.lean) |
| Section 2, the random forest in the cosets of the second free product | `ae_Ex'` | [Extinct](../../lean/Conjectures/UniquenessThresholdSpanningTrees/Extinct.lean) |
| Section 2, invariance under the group | `hasInvariantSpanningTree` | [SpanTree](../../lean/Conjectures/UniquenessThresholdSpanningTrees/SpanTree.lean) |
| Section 2, all automorphisms | `hasAutInvariantSpanningTree_iff` | [AutTree](../../lean/Conjectures/UniquenessThresholdSpanningTrees/AutTree.lean) |
| Section 4, isoperimetry | `card_abd` | [Graph](../../lean/Conjectures/UniquenessThresholdSpanningTrees/Graph.lean) |
| Lemma 1 | `lemma_one` | [Lemmas](../../lean/Conjectures/UniquenessThresholdSpanningTrees/Lemmas.lean) |
| Lemma 2, parts (a) and (b) | `law_bad_le`, `ae_Bl` | [Stable](../../lean/Conjectures/UniquenessThresholdSpanningTrees/Stable.lean) |
| Lemma 3 | `lemma_three` | [Lemmas](../../lean/Conjectures/UniquenessThresholdSpanningTrees/Lemmas.lean) |
| Lemma 4 | `stable_sep` | [Stable](../../lean/Conjectures/UniquenessThresholdSpanningTrees/Stable.lean) |
| Lemma 5 | `lemma_five` | [Lemmas](../../lean/Conjectures/UniquenessThresholdSpanningTrees/Lemmas.lean) |
| Lemma 6, parts (a) and (c) | `lemma_six_a`, `lemma_six_c` | [Lemmas](../../lean/Conjectures/UniquenessThresholdSpanningTrees/Lemmas.lean) |
| Lemma 6, part (b) | `aa_ge` | [CutLaw](../../lean/Conjectures/UniquenessThresholdSpanningTrees/CutLaw.lean) |
| Formula (5.2), Lemma 7 | `aa_pS`, `UIC_of_gt` | [Critical](../../lean/Conjectures/UniquenessThresholdSpanningTrees/Critical.lean) |
| Lemma 8 | `lemma_eight` | [Lemmas](../../lean/Conjectures/UniquenessThresholdSpanningTrees/Lemmas.lean) |
| Lemma 9 | `ae_Sig_pS`, `several_at_pu` | [Critical](../../lean/Conjectures/UniquenessThresholdSpanningTrees/Critical.lean), main file |
| Section 8, Remark 1 | `ae_not_connected_fmsf`, `fmsf_not_connected` | [FreeForest](../../lean/Conjectures/UniquenessThresholdSpanningTrees/FreeForest.lean), main file |

The README also says that property (ii) implies that the free minimal spanning forest is not a tree. This is `not_ae_isTree_fmsf`. For property (i) the theorem `ae_not_connected_fmsf` assumes that there is exactly one infinite cluster for every $`p\gt p_u`$. The README defines $`p_u`$ in this way. With the definition as an infimum this also needs the theorem of Häggström, Peres and Schonmann that uniqueness is monotone in $`p`$. In Lean this is proved only for the graph of this example and for the companion graph.

## Differences from the written proof

- **The forest in Section 2.** The written proof cites the wired uniform spanning forest of the 3-regular tree. The Lean proof uses an explicit critical branching process. A random element of $`\mathbb Z_3`$ gives each vertex a type, and a fair coin at each vertex of type 0 decides which edges are kept. The process ends almost surely. The regions are then connected by induction along the process.
- **No cycles in Section 2.** The Lean proof does not use planar duality. It shows that every function on the edges of the tree is the coboundary of a function on $`\Gamma`$. This follows from the universal properties of the free products and amalgams.
- **Uniqueness in Lemma 1.** The written proof cites theorems of Lyons and Schramm, of Liggett, Schonmann and Stacey, and of Babson and Benjamini. The Lean proof shows directly that $`A`$ has one end and combines this with a counting argument for the boundary between two infinite clusters.
- **Uniqueness for larger $`p`$.** The written proof cites Häggström, Peres and Schonmann. For this graph the statement follows from the monotonicity of the events that separate two faces.
- **Lemma 5.** Two of the three bridges of an edge are used in one estimate, instead of all three. The bound $`4n^2`$ is the same.
- **All automorphisms.** The Lean proof constructs the average from the Haar measure of the automorphism group. It proves that this measure is also invariant under right translations by $`\Gamma`$.

## What is not covered

- Remark 2 in Section 8, on the first $`\ell^2`$-Betti number of $`\Gamma`$ and the conjecture of Hutchcroft and Pan. The theorem does not use it.
- The remark that $`A`$ is a cocompact Fuchsian group. It is not used either.
- The statement in Section 2 on the planar dual of a forest with one end. The Lean proof uses the universal properties instead.
- The program `check.py`. The proof does not depend on it.
