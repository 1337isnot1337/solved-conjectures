# Lean formalization: replication in rank three (partial)

**Status:** partial. This checks the partial theorem and the general reduction of the
[written proof](PROOF.md), conditional on one published theorem. It does not prove the
replication conjecture, or its rank-three case.

Source: [ConfortiCornuejolsRankThree.lean](../../lean/Conjectures/ConfortiCornuejolsRankThree.lean),
namespace `ConfortiCornuejolsRankThree`. The only axioms used by the main theorems are
`propext`, `Classical.choice` and `Quot.sound`.

## Cited hypothesis

That the packing property implies idealness is a published consequence of Lehman's theorem
on minimally non-ideal clutters, as used by Cornuéjols, Guenin and Margot
([The Packing Property](https://doi.org/10.1007/PL00011389)). It is **not** formalized. The three
criteria and `exists_witness_of_not_mfmc` take it as the explicit hypothesis
`PackingImpliesIdeal V`; `IsWitness.bounds` does not need it.

**Lean excerpt**

```lean
def IsIdeal (H : Finset (Finset V)) : Prop :=
  ∀ w t, IsCoverNumber H w t → ∃ y, IsFracPacking H w y ∧ ∑ E ∈ H, y E = t

def PackingImpliesIdeal (V : Type*) [Fintype V] [DecidableEq V] : Prop :=
  ∀ H : Finset (Finset V), IsClutter H → HasPackingProperty H → IsIdeal H
```

Idealness is used here in its linear programming dual form: at every nonnegative integer
capacity vector a fractional packing attains the minimum cover weight. This follows from
integrality of the set covering polyhedron by linear programming duality. That translation
is part of the citation and is not checked in Lean.

## Definitions

A clutter $`H`$ is a `Finset (Finset V)` on a finite type $`V`$, with no edge contained in
another. Rank at most three means every edge has at most three vertices. Vertices on no
edge are allowed.

- `IsCover H B`: the set $`B`$ meets every edge.
- `IsPacking H w P`: $`P`$ is a multiset of edges whose load at each vertex is at most $`w`$.
- `IsCoverNumber H w t`: $`t`$ is the minimum weight of a cover. No such $`t`$ exists when
  the empty set is an edge.
- `IsMFMC H`: for all capacities $`w`$ with a minimum cover weight $`t`$, there is a packing
  with $`t`$ members.
- `minor H D C`: drop the edges meeting $`D`$, remove $`C`$ from the others, keep the
  inclusion-minimal sets.
- `HasPackingProperty H`: in every minor, a packing at unit capacities attains the minimum
  cover size (when there is a cover).
- `HasLinkMatching H x k`: there are $`k`$ pairwise disjoint pairs, each forming an edge
  together with $`x`$.

## The three criteria

Let $`H`$ be a clutter of rank at most three with the packing property. Each of the
following implies MFMC: at most three vertices meet every triple; no vertex has a link
matching of size four or more; $`V`$ has at most fifteen elements.

**Lean excerpt**

```lean
theorem mfmc_of_triple_cover (hCGM : PackingImpliesIdeal V) (H : Finset (Finset V))
    (hc : IsClutter H) (hr : RankLeThree H) (hp : HasPackingProperty H) (C : Finset V)
    (hC : C.card ≤ 3) (hmeet : ∀ E ∈ H, E.card = 3 → (E ∩ C).Nonempty) : IsMFMC H

theorem mfmc_of_link_matching_le_three (hCGM : PackingImpliesIdeal V) (H : Finset (Finset V))
    (hc : IsClutter H) (hr : RankLeThree H) (hp : HasPackingProperty H)
    (hlink : ∀ x k, HasLinkMatching H x k → k ≤ 3) : IsMFMC H

theorem mfmc_of_card_le_fifteen (hCGM : PackingImpliesIdeal V) (H : Finset (Finset V))
    (hc : IsClutter H) (hr : RankLeThree H) (hp : HasPackingProperty H)
    (hV : Fintype.card V ≤ 15) : IsMFMC H
```

## The general reduction

**Lean excerpt**

```lean
theorem exists_witness_of_not_mfmc (hCGM : PackingImpliesIdeal V) (H : Finset (Finset V))
    (hc : IsClutter H) (hr : RankLeThree H) (hp : HasPackingProperty H) (hn : ¬ IsMFMC H) :
    ∃ w t F, IsWitness H w t F

theorem IsWitness.bounds {H F : Finset (Finset V)} {w : V → ℕ} {t : ℕ} (h : IsWitness H w t F) :
    16 ≤ Fintype.card V ∧ ∀ x, w x ≤ (Fintype.card V - 4) / 6
```

The structure `IsWitness H w t F` records the following.

| Field | Content |
| --- | --- |
| `sub`, `three` | $`F`$ is a family of triples of $`H`$ |
| `linear` | two distinct members share at most one vertex |
| `degree`, `card` | each vertex $`x`$ has degree $`2w_x`$ in $`F`$, and $`F`$ has $`2t`$ members |
| `no_even` | a nonempty subfamily with all degrees even is $`F`$ itself |
| `four_le_cover` | a set meeting every member has at least four vertices |
| `no_triangle` | no three distinct members meet in pairs at three different vertices |
| `cover_number`, `no_packing` | the minimum cover weight of $`H`$ at $`w`$ is $`t`$, and no packing of $`H`$ has $`t`$ members |
| `half_packing` | weight one half on each member of $`F`$ is a fractional packing of value $`t`$ |
| `link` | each $`x`$ has a link matching of size $`2w_x`$ |
| `three_mul_le`, `heavy`, `size` | $`3w_x\le t`$, some $`w_x\ge 2`$, and $`2t+4`$ is at most the size of $`V`$ |

The link field gives $`w_x\le\lfloor m_x/2\rfloor`$, where $`m_x`$ is the link matching
number. Together with `IsWitness.bounds` this is the weight bound of the written reduction.

## Not covered

- The theorem that the packing property implies idealness.
- The rank-three case without one of the three conditions, and clutters of larger rank.
- The remarks of the written page on earlier literature and priority.

## Comparison with the written proof

No error or gap in the argument was found while formalizing it. Two points differ.

- The statement that every one-vertex contraction of the minimal failure is MFMC is used,
  and proved in Lean, for vertices lying on some edge.
- The written steps excluding a one-vertex cover and deducing $`t\ge 3`$ are not needed:
  the bound $`t\ge 6`$ follows later from the existence of a heavy vertex.
