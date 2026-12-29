# Lean formalization of the digon threshold and triangle rescue

The module `BermondThomassenDigons` formalizes both numbered statements of [the written proof](PROOF.md), along with the sharpness construction for the first. The proofs use the stated assumptions on the digraphs and parameters. Mathlib's Tutte theorem enters only through `SimpleGraph.exists_isTutteViolator`. No Tutte–Berge hypothesis is assumed.

## Model

A finite loopless digraph with opposite arcs allowed is an irreflexive decidable relation `adj : V → V → Prop` on a `Fintype V`. Every ordered pair carries at most one arc, so the digraph is simple. `outDeg adj v` counts the vertices $w$ with `adj v w`. The parameters are natural numbers with $d+1=2k$, so $d=2k-1$, and $|V|=d+r$. The predicate `HasDisjointDigons adj k` asks for maps $a,b$ from `Fin k` to $V$ such that `Sum.elim a b` is injective, so all $2k$ vertices are distinct, and $a_i\to b_i\to a_i$ for each $i$. The predicate `HasTriangleAndDigons adj k` asks for $x,y,z$ and maps $a,b$ from `Fin (k - 1)` to $V$ such that all $2(k-1)+3$ vertices are distinct, $x\to y\to z\to x$, and $a_i\to b_i\to a_i$ for each $i$.

## Theorems

- `BermondThomassenDigons.digon_packing` (Part 1): suppose `adj` is irreflexive, $d+1=2k$, every out-degree is at least $d$, $|V|=d+r$ and $r(r-1)\lt 2d$. Then `HasDisjointDigons adj k` holds.
- `BermondThomassenDigons.digon_range_sharp` (sharpness of Part 1): suppose $d+1=2k$ and $2d\le r(r-1)$. Then some irreflexive digraph on a type of size $d+r$ has every out-degree at least $d$ but does not satisfy `HasDisjointDigons adj k`. The witness on `Fin d ⊕ Fin r` combines a bidirected clique, the transitive tournament and one arc out of each clique vertex, as in the written construction. The capacity assignment injects `Fin d` into the pairs $i\lt j$ of `Fin r`.
- `BermondThomassenDigons.triangle_rescue` (Part 2): take the hypotheses of Part 1 but replace the order condition by $d\ge9$ and $r(r-1)\lt 4d-6$. Then `HasDisjointDigons adj k ∨ HasTriangleAndDigons adj k` holds. These are $k$ pairwise vertex-disjoint directed cycles: either $k$ digons, or one triangle and $k-1$ digons.

**Lean excerpt**
```lean
theorem digon_packing {V : Type u} [Fintype V] (adj : V → V → Prop) [DecidableRel adj]
    (hirr : ∀ v, ¬ adj v v) (k d r : ℕ) (hd : d + 1 = 2 * k)
    (hdeg : ∀ v, d ≤ outDeg adj v) (hcard : Fintype.card V = d + r)
    (hr : r * (r - 1) < 2 * d) :
    HasDisjointDigons adj k
```

## Proof route

`exists_barrier` derives the Tutte–Berge barrier from Mathlib. It adds $t$ universal vertices to the digon graph and applies `SimpleGraph.exists_isTutteViolator`. The parity lemma `SimpleGraph.odd_ncard_oddComponents` sharpens the count to $|S|+t+2$ components. Part 1 then follows the written counting inequality. Part 2 follows the written structure: the barrier is empty, one class has exactly $d$ vertices and the rest are singletons, and at most $\binom r2-d$ arcs are missing inside the big class. Two steps use shorter arguments than the written proof:

- **Triangle.** For a clique vertex $a$, let $C_a$ be the set of outside vertices that do not send an arc to $a$. If no triangle passes through $a$, then $C_a$ has at least two elements. Then $2d\le\sum_a|C_a|\le\binom r2$, which contradicts $r(r-1)\lt 4d-6$. No Cauchy–Schwarz step is needed.
- **Final matching.** The written proof averages over random perfect matchings. `dense_digons` instead applies the same barrier lemma with $t=0$ to the remaining $2(k-1)$ clique vertices. Any barrier would force at least $2(k-1)-2$ missing ordered arcs.

## Scope

The theorems cover exactly the two numbered statements and the sharpness claim in [the written proof](PROOF.md). This module does not cover the unrestricted conjecture or the supplementary notes in this directory. Because the two shortcuts above replace the written Cauchy–Schwarz and random-matching steps, those written steps are not themselves checked in Lean; the theorems do not need them. The Lean statement of Part 2 is the disjunction the proof produces, which implies the written claim of $k$ vertex-disjoint directed cycles. The kernel check reports only the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Degree–order extension on the research branch

A separate [research module](https://github.com/1337isnot1337/solved-conjectures/blob/208d0bf9d53a0646fe021e3204fcd2ee4e784e59/research/bermond-thomassen-digons/ExtremalDigons.lean) gives both directions of the degree–order threshold for digons. The theorem `degree_order_iff` characterizes the minimum out-degree that forces $`k`$ disjoint two-cycles among loopless digraphs of a given order. The [statement and checks](https://github.com/1337isnot1337/solved-conjectures/blob/208d0bf9d53a0646fe021e3204fcd2ee4e784e59/research/bermond-thomassen-digons/ENDPOINTS.md) cover the necessity constructions as well as the packing implication. These files are outside the shared package on `main`. They leave the general question about cycles of arbitrary lengths open.

## Build

The module imports only `Mathlib.Combinatorics.SimpleGraph.Tutte` and `Mathlib.Tactic`, not all of Mathlib, so `lake build Conjectures.BermondThomassenDigons` succeeds under the lakefile's default `-M4500` memory limit in about 45 seconds.
