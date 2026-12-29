# Lean formalization of unique unions in circuit systems

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3718) with Claude Opus 5.6.

The Lean development verifies the project’s December argument. The [November manuscript](https://github.com/kolinhuang0427/open-math-results/blob/5697c5af6a422ea6ded896ee2808414308178443/targets/dochtermann-2609.13361-conj7.5/PROOF.md#L7-L19) is a separate written proof claim.

The module [CircuitSystemsUniqueUnion](../../lean/Conjectures/CircuitSystemsUniqueUnion.lean) proves Theorems 1, 2 and 3 of the [written proof](PROOF.md) and the example in its remark. It assumes no published result on cycle systems. All names below are in the namespace `CircuitSystemsUniqueUnion`.

## Definitions

* The matroid is a Mathlib `Matroid α` with finite ground set, `[M.Finite]`, and the sets are `C : Fin g → Set α`. The type `α` may be infinite.
* `indices C e` is the set $`I(e)`$ of all `i` with `e ∈ C i`, and `uniqueUnion C S` is the set $`C_S`$ of all `e` for which $`I(e)\cap S`$ has exactly one element.
* `IsCycleSystem M C` says that $`|E|=r(M)+g`$, that every `C i` is a union of circuits, and that `uniqueUnion C S` is dependent for every nonempty `S`. `IsCircuitSystem M C` says in addition that every `C i` is a circuit.
* `systemGraph M C` is the graph $`G`$ of Theorem 3 as a Mathlib `Graph (Fin (g + 1)) α`. Parallel edges are allowed. The index `i : Fin g` corresponds to the vertex `i.succ`, and `0` is the extra vertex.
* `IsCycleEdgeSet G F` says that `F` is the edge set of a cycle, given by distinct vertices and distinct edges in cyclic order. `IsCycleMatroid N G` says that `N` has ground set `E(G)` and that its independent sets are the edge sets without a cycle. So `N` is $`M(G)`$, and `IsCycleMatroid.unique` shows that `G` determines it.
* `IsConnected M` says that any two distinct elements lie in a common circuit.

## Theorems

**Theorem 1** is `card_indices_le_two`. If the unique union of the whole circuit system is a circuit, then every element lies in at most two members. The statement of Conjecture 7.5, that the elements in at least three members form an independent set, is `conjecture_7_5`.

**Lean excerpt**

```lean
theorem card_indices_le_two [M.Finite] (h : IsCircuitSystem M C)
    (hD : M.IsCircuit (uniqueUnion C Finset.univ)) (e : α) : (indices C e).card ≤ 2

theorem conjecture_7_5 [M.Finite] (h : IsCircuitSystem M C)
    (hD : M.IsCircuit (uniqueUnion C Finset.univ)) :
    M.Indep {e | 3 ≤ (indices C e).card}
```

**Theorem 2**, which is Conjecture 7.4, is `existsUnique_uniqueUnion_eq`. Every circuit is the unique union of exactly one subfamily.

**Lean excerpt**

```lean
theorem existsUnique_uniqueUnion_eq [M.Finite] (h : IsCircuitSystem M C) {D : Set α}
    (hD : M.IsCircuit D) : ∃! S : Finset (Fin g), uniqueUnion C S = D
```

**Theorem 3** is `isCographic`. In the situation of Theorem 1, let the matroid have no coloops. Then the edge set of the graph is the ground set, `C i` is the set of edges at the vertex `i.succ`, the unique union of the whole system is the set of edges at `0`, the circuits are the bonds of the graph (Mathlib's `Graph.IsBond`), and the matroid is the dual of the cycle matroid of the graph.

**Lean excerpt**

```lean
theorem isCographic [M.Finite] (h : IsCircuitSystem M C)
    (hD : M.IsCircuit (uniqueUnion C Finset.univ)) (hco : ∀ e, ¬ M.IsColoop e) :
    E(systemGraph M C) = M.E ∧
    (∀ i : Fin g, {e | (systemGraph M C).Inc e i.succ} = C i) ∧
    {e | (systemGraph M C).Inc e 0} = uniqueUnion C Finset.univ ∧
    (∀ K, M.IsCircuit K ↔ (systemGraph M C).IsBond K) ∧
    ∃ N, IsCycleMatroid N (systemGraph M C) ∧ M = N✶
```

For a matroid that may have coloops, `isCographic_delete_coloops` shows that the matroid without its coloops is the dual of the cycle matroid of its system graph, and that `C i` is the set of edges at `i.succ`.

**The remark on Question 7.6** is `question_7_6`. The matroid $`U_{1,6}`$ is connected, the five circuits of Example 6.8 form a circuit system, and two different subfamilies have the same unique union. `not_injective_uniqueUnion_example` states that the map is therefore not injective. Lean numbers the elements and the circuits from 0.

`ncard_isCircuit_add_one_le` is a consequence of Theorem 2: a matroid with a circuit system of $`g`$ circuits has at most $`2^g-1`$ circuits.

## Difference from the written proof

The written proof takes facts (F1) to (F6) from the paper of Corry, Dochtermann, McClain, Perkinson and Yi. The Lean proof uses none of them as a hypothesis. It proves what it needs of (F1), (F2) and (F4) for circuit systems, and avoids (F3), (F5) and (F6).

The change is in Steps 1 to 6 of Theorem 1, where $`g\ge2`$. Let $`D=C_{[g]}`$, and fix an index $`i_0`$ whose circuit meets $`D`$. For every other index $`v`$ whose circuit meets $`D`$, there is a largest family $`T_v`$ that avoids $`v`$ and $`i_0`$ and satisfies $`C_{T_v}\subseteq D\cup C_v`$. If $`T_v`$ is nonempty, then it contains an index $`w`$ whose circuit meets $`D`$, and $`T_w`$ is a proper subset of $`T_v`$. So $`T_v=\varnothing`$ for some $`v`$. Deleting suitable elements outside $`D\cup C_v`$ one by one then shows that $`D\cup C_v`$ has nullity at most two. It follows that $`C_{[g]\setminus v}`$ is a circuit and that the elements of $`C_v`$ lie in at most two members.

## Scope

The formalization covers all theorems of the written proof and its remark. It does not formalize the cited facts in their full generality for cycle systems. The proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound`.
