# Lean formalization of the sharp threshold subgraph bound

Source: [ErdosThresholdSubgraphs.lean](../../lean/Conjectures/ErdosThresholdSubgraphs.lean),
namespace `ErdosThresholdSubgraphs`. It formalizes the theorems of the
[written proof](PROOF.md), sections 1 to 5. No `sorry`, `native_decide` or added axioms are
used; the headline theorems depend only on `propext`, `Classical.choice` and `Quot.sound`.

## Definitions

Graphs are Mathlib's `SimpleGraph`.

**Lean excerpt**

```lean
def IsThresholdSubgraphOf {V : Type*} (H G : SimpleGraph V) : Prop :=
  H ≤ G ∧
  ∃ (w : V → ℕ) (t : ℕ), ∀ S : Finset V,
    (∃ u ∈ S, ∃ v ∈ S, H.Adj u v) ↔ t < ∑ x ∈ S, w x
```

`edges`, `deg` and `codeg` count edges, neighbours and common neighbours.
`degreeSquareSum G` is $`Q`$. `book G` is $`M=\max (d_u+b_{uv})`$ over ordered adjacent
pairs, and zero without edges. `tau G` is the largest number of edges of a threshold
subgraph; `exists_tau` shows that it is attained. `Fstrict n` is the minimum of `tau` over
graphs on `Fin n` with $`4m\gt n^2`$, and `Fplus n` over those with $`4m\ge n^2+4`$.
`eps n` is $`\varepsilon`$. Since natural division rounds down,
$`\lceil(2n+2)/3\rceil`$ appears as `(2 * n + 4) / 3` and $`\lceil 2n/3\rceil+2`$ as
`(2 * n + 2) / 3 + 2`. When no graph is admissible (`Fstrict n` for $`n\le2`$, `Fplus n`
for $`n\le3`$) the Lean value is 0; no theorem uses these cases.

## Main theorem and constant (section 1)

**Lean excerpt**

```lean
theorem sharp_bounds (n : ℕ) (hn : 4 ≤ n) :
    (2 * n + 4) / 3 ≤ Fstrict n ∧ Fstrict n ≤ Fplus n ∧ Fplus n ≤ (2 * n + 2) / 3 + 2

theorem Fstrict_three : Fstrict 3 = 3

theorem sharp_constant :
    IsGreatest {c : ℚ | ∀ (n : ℕ) (G : SimpleGraph (Fin n)), n ^ 2 < 4 * edges G →
      (1 + c) * n / 2 < tau G} (1 / 3) ∧
    IsGreatest {c : ℚ | ∀ (n : ℕ) (G : SimpleGraph (Fin n)), n ^ 2 + 4 ≤ 4 * edges G →
      (1 + c) * n / 2 < tau G} (1 / 3)
```

* `constant_optimal`: for every rational $`c\gt 1/3`$ and all large $`n`$ some graph with
  $`m\ge n^2/4+1`$ has $`\tau\lt (1+c)n/2`$.
* `weak_cutoff_constant`: with $`m\ge n^2/4`$ and the weak conclusion
  $`\tau\ge(1+c)n/2`$, as printed in Theorem 4.3 of the 1989 paper, the largest valid
  rational $`c`$ is zero. `bipartite_example` gives, for every $`q`$, a graph on $`2q`$
  vertices with $`4m=(2q)^2`$ and $`\tau=q`$.
* `tau_mono` and `delete_to_count`: deleting edges cannot increase $`\tau`$, and every
  smaller edge count is reached by a subgraph.

## Finite inequality (sections 2 and 3)

These hold on any finite vertex type.

* `star_triangle`: for every edge $`uv`$ there is a threshold subgraph with
  $`d_u+b_{uv}`$ edges. Hence `book_le_tau`, $`M\le\tau`$, and `two_edges_le`,
  $`2m\le n\tau`$.
* `edges_le_book` and `tau_eq_book`: if $`G`$ is $`K_4`$-free then $`\tau=M`$.
* `degree_book`: if $`4m\gt n^2`$ then $`3Q+\varepsilon m\le m(3M+n)`$.
* `sq_edges_le`: $`4m^2\le nQ`$. `book_lower`: $`2n+\varepsilon\lt 3M`$, and
  `book_lower_three`: $`2n+3\le 3M`$ when $`3\mid n`$.
* `finite_inequality`: the chain
  $`\tau\ge M\ge Q/m-(n-\varepsilon)/3`$ and
  $`Q/m-(n-\varepsilon)/3\ge 4m/n-(n-\varepsilon)/3`$.

## Examples and equality cases (sections 4 and 5)

* `prism_example`: for general part sizes there is a $`K_4`$-free graph (the proof uses the
  prism blow-up) with the stated edge count and $`M\le A+t`$, together with matching lower
  bounds on $`M`$ when the top parts are nonempty. `prism_exact` states
  $`\tau=M=A+\max(a_k-r_k)`$ in that case.
* `even_example`, `odd_strict_example`, `odd_plus_example`: $`4m-n^2`$ equal to 4, 3, 7 and
  $`\tau`$ at most $`\lceil(2n+5)/3\rceil`$, $`\lceil(2n+3)/3\rceil`$,
  $`\lceil(2n+6)/3\rceil`$. `upper_example` combines them for all $`n\ge4`$.
* `array_equality` (with `arrayGraph_colorable`, tripartiteness): for $`k\ge5`$ and $`t\ge1`$ the $`3\times k`$ array graph has the stated
  degrees and codegrees, is $`K_4`$-free, has $`4m\gt n^2`$, and
  $`\tau=M=(3k-4)t=Q/m-n/3=4m/n-n/3`$.
* `cycle_complement_equality`: the complement of the 7-cycle has
  $`\tau=M=6=4m/7-(7-1)/3=Q/m-(7-1)/3`$.

## Mission statements

`sharp_threshold_bound` and `degree_book_bound` have the same statements as the goals in
[the mission folder](../../integrations/prove2me/missions/erdos-threshold-subgraphs-above-mantel),
with the definitions restated in this namespace. A scratch file that copies the mission
definitions proves both goals from these two theorems.

## Not covered

The attributions, the literature comparison and the illustrative numerical remarks of
[REVIEW.md](REVIEW.md) (the values for $`K_5`$, the 24-vertex example, the $`6k`$-vertex
prism parameters and the array surplus) and the formulas for the least admissible edge
counts are not
formalized. The exact values of the two minima for general $`n`$ are not determined, here
or in the written proof.
