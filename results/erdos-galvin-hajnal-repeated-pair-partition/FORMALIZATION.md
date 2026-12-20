# Lean formalization of the repeated-pair partition result

The module `EGHRepeatedPairPartition` formalizes, in Lean 4 with Mathlib, the repository's new combinatorial arguments for [Problem 8/D](PROOF.md). It covers the full positive-direction argument under the rainbow hypothesis and the combinatorial core of the [negative forcing](NEGATIVE-MODEL.md), stated as plain theorems about the poset. Forcing metatheory is not formalized. The module has no `sorry`, no custom axioms and no `native_decide`. Every main theorem depends only on `propext`, `Classical.choice` and `Quot.sound`.

[Lean source](../../lean/Conjectures/EGHRepeatedPairPartition.lean)

## Definitions

- `Omega1` is $`\omega_1`$, modelled as the set `Set.Iio ω₁` of countable ordinals.
- A triple system `H : Set (Finset V)` has only three-element sets as members (`IsTripleSystem`). `IsIndependent H X` says that no triple of `H` lies inside `X`.
- `ContainsT6 H` says that six distinct vertices carry the triples $`abc, abd, cde, aef`$. `ContainsT5 H` does the same for the Pasch triples $`ABC, CDE, AEF, BDF`$. Copies need not be induced, as in the source.
- `PairRainbow V` is the rainbow relation. Let `c : Finset V → κ` be a coloring of pairs (values on non-pairs are ignored) with any color type `κ`. If `c` is two-bounded, meaning no color is used on three distinct pairs, then some uncountable `X` is rainbow: distinct pairs inside `X` get distinct colors.
- `ArrowT6` is the arrow $`\aleph_1\to(\aleph_1,\mathcal T_6)^3`$ on `Omega1`.
- `Canonical H` holds when any two distinct triples that share two points `a`, `b` have every other vertex of either triple above both `a` and `b`. For three-element triples this says exactly that a shared pair consists of the two least vertices of each triple.
- `Cond V` is the forcing poset. A condition is a finite set `D` with a canonical triple system on `D` that omits $`\mathcal T_5`$ and $`\mathcal T_6`$. `Extends q p` is induced extension: `p.D ⊆ q.D`, and a triple inside `p.D` belongs to `q` exactly when it belongs to `p`. `Compatible p q` means that some condition extends both.

## Part 1: positive direction (complete)

**Lean excerpt**
```lean
theorem positive_direction (hR : PairRainbow Omega1) (H : Set (Finset Omega1))
    (hH : IsTripleSystem H) (hind : ∀ X : Set Omega1, IsIndependent H X → X.Countable) :
    ContainsT6 H

theorem pairRainbow_implies_arrowT6 (hR : PairRainbow Omega1) : ArrowT6
```

The rainbow relation enters only as the explicit hypothesis `PairRainbow Omega1`. Its consistency (Todorčević; Abraham–Cummings–Smyth) is a metamathematical fact and is not formalized. The proof follows the written argument.

1. If some set $`Z(a;b,f)`$ were uncountable, a triple $`cde`$ inside it would give $`\mathcal T_6`$ (`Z_countable`).
2. Some uncountable set $`S`$ has a matching as the lower link of each of its vertices (`exists_good_uncountable`). The written proof builds $`S`$ from a continuous closure chain $`(\gamma_\xi)`$. The formalization uses an alternative argument that reaches the same conclusion, rather than an equivalent construction of the chain: Zorn's lemma gives a maximal set closed in this sense, and if it were countable, one point above it and outside the countably many sets $`Z`$ could be added. This needs only that $`\omega_1`$ is uncountable and that each initial segment is countable.
3. Each triple of $`S`$ gives its two apex pairs (the pairs containing its largest vertex) the triple's own color. Every other pair gets its own color. This coloring is two-bounded (`col_twoBounded`), and the matching property makes any rainbow set independent (`indep_of_rainbow`). The rainbow relation is transferred to $`S`$ along a bijection between $`\omega_1`$ and $`S`$.

`positive_abstract` states the same result for any linear order that is uncountable, has countable initial segments, and is equinumerous with each of its uncountable subsets.

## Part 2: the combinatorial core of the negative forcing

All of these are theorems about the poset `Cond`. None of them refers to forcing.

**Free amalgamation.** `Amalgam P R ψ` describes a thinned finite family `P : ι → Cond V` with root `R`. Distinct supports meet exactly in `R`, petals lie above `R`, and the maps `ψ i j` are injective, fix `R` and carry triples to triples. Order isomorphisms over the root, as in the written proof, are maps of this kind. The maps need not preserve order. Injections in both directions give equal cardinalities for the finite supports and their sets of triples, so each restriction is a hypergraph isomorphism. The hypothesis is not vacuous, since `thinned_amalgam` produces instances of it from every thinned family.

**Lean excerpt**
```lean
def union [Fintype ι] (A : Amalgam P R ψ) : Cond V
theorem union_extends [Fintype ι] (A : Amalgam P R ψ) (i : ι) : Extends A.union (P i)
```

The free union is canonical (`Amalgam.canonical`) and omits $`\mathcal T_6`$ (`Amalgam.noT6`) and $`\mathcal T_5`$ (`Amalgam.noT5`, through the projection lemma `Amalgam.pasch_core`). These proofs are the written case analysis, done uniformly for any finite number of petals. The finite enumeration in `verify_amalgamation.py` is not used.

**Marked-triple density step.**

**Lean excerpt**
```lean
theorem marked_triple [Fintype ι] (A : Amalgam P R ψ) {m : ι → V}
    (hmD : ∀ i, m i ∈ (P i).D) (hmR : ∀ i, m i ∉ R) (hψm : ∀ i j, ψ i j (m i) = m j)
    {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∃ r : Cond V, ({m i, m j, m k} : Finset V) ∈ r.H ∧ ∀ l, Extends r (P l)
```

The proof covers both cases of the written argument: a Pasch configuration through the new triple, and $`\mathcal T_6`$ with the new triple in each of its four positions.

**Δ-system lemma, thinning, Knaster and ccc.** `delta_system` proves the Δ-system lemma for every uncountable indexed family of finite sets, by induction on the common size and Zorn's lemma. `root_below` deletes the countably many petals that are not above the root. `exists_thinned` then makes every remaining member the same isomorphism type over the root. For this it uses a countable coding of conditions over the root, with any marked vertices in the same role, together with a pigeonhole step. `thinned_amalgam` shows that every finite selection from a thinned family satisfies `Amalgam`.

**Lean excerpt**
```lean
theorem omega1_knaster {κ : Type*} (p : κ → Cond Omega1) {A : Set κ} (hA : ¬ A.Countable) :
    ∃ B ⊆ A, ¬ B.Countable ∧ ∀ i ∈ B, ∀ j ∈ B, Compatible (p i) (p j)

theorem omega1_ccc {κ : Type*} (p : κ → Cond Omega1) {A : Set κ} (hA : ¬ A.Countable) :
    ∃ i ∈ A, ∃ j ∈ A, i ≠ j ∧ Compatible (p i) (p j)

theorem omega1_density {κ : Type*} (p : κ → Cond Omega1) (x : κ → Omega1) {A : Set κ}
    (hA : ¬ A.Countable) (hxD : ∀ i ∈ A, x i ∈ (p i).D) (hinj : Set.InjOn x A) :
    ∃ i ∈ A, ∃ j ∈ A, ∃ k ∈ A, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ ∃ r : Cond Omega1,
      ({x i, x j, x k} : Finset Omega1) ∈ r.H ∧
        Extends r (p i) ∧ Extends r (p j) ∧ Extends r (p k)
```

`knaster` gives a stronger form of the first theorem: every finite subfamily of the uncountable set has a common extension. `omega1_density` is the combinatorial core of the claim that the generic system has no uncountable independent set. Take uncountably many conditions, each marking its own vertex in its support, with all the marked vertices distinct. Then three of these conditions have a common extension that contains the triple of their marked vertices. `exists_extends_mem` shows that any vertex can be added as an isolated vertex.

## Not formalized

- The forcing metatheory: generic filters and extensions, the step from "ccc" to "$`\omega_1`$ is preserved", the passage from conditions to names and the forcing relation, preservation of CH, and the resulting independence of Problem 8/D. Each density statement above is the combinatorial content of a forcing argument, not that argument itself.
- The consistency of the rainbow relation. It enters Part 1 only as a hypothesis.
- The remaining parts of the [negative-model note](NEGATIVE-MODEL.md): the bound $`\lfloor(n-1)^2/4\rfloor`$ on triples in $`n`$-vertex subsystems, the bound $`\aleph_1`$ on the size of the poset, and the labelled $`\omega_1`$-layer variant.
