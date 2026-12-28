# Lean formalization of the counterexample to the upper bound conjecture for Eulerian lattices

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3690) with Claude Opus 5.6.

The Lean files prove Theorem 1, Theorem 2, Proposition 3 and Lemmas 4 to 8 of the written proof. No published theorem is assumed. Two intermediate steps use a different construction or constant, as described below.

Sources: [main file](../../lean/Conjectures/EulerianLatticeUpperBound.lean) and its [submodules](../../lean/Conjectures/EulerianLatticeUpperBound). All names below are in the namespace `EulerianLatticeUpperBound`.

## Definitions

- `EulerianLattice` is a finite lattice with bottom and top and a rank function. The bottom has rank 0, the rank goes up by one along every covering, and every interval with more than one element has as many elements of even rank as of odd rank. `L.topRank` is the rank of the lattice, and `L.f k` is the number of elements of rank $`k+1`$.
- `cyclicPolytope d n` is the convex hull in $`\mathbb R^d`$ of the points $`(t,t^2,\dots,t^d)`$ of the moment curve for $`t=0,1,\dots,n-1`$. The parameters are fixed in this way. That other parameters give the same face numbers is well known and is not proved.
- `cyclicF d n k` is the number of $`k`$-dimensional faces of this polytope. A face is a nonempty exposed subset (Mathlib's `IsExposed`), and its dimension is that of its affine span.
- `GUB d` is the property (GUB): for every Eulerian lattice $`L`$ of rank $`d+1`$ and every $`n\ge d+1`$, if $`L`$ has at least as many facets as $`C(d,n)`$, then $`f_k(L)\ge f_k(C(d,n))`$ for $`0\le k\le d-1`$.

## Main theorems

- `theorem_1`: there is an Eulerian lattice of rank 6 with the face numbers displayed below, and $`C(5,117)`$ has $`f_4=12882`$ and $`f_1=6786`$. The consequence `not_GUB_five` says that (GUB) fails for $`d=5`$.

```math
(f_0,f_1,f_2,f_3,f_4)=(784,\ 5880,\ 27440,\ 35280,\ 12938)
```

- `theorem_2`: let $`d=5`$, $`d=7`$ or $`d\ge9`$, and $`s=\lfloor d/2\rfloor`$. For every real $`\varepsilon\gt0`$ there are an Eulerian lattice $`L`$ of rank $`d+1`$ and an $`n\ge d+1`$ that satisfy the two inequalities below. The consequence `not_GUB` says that (GUB) fails for these $`d`$. These lattices are in universe 0; `not_GUB_universe` gives the failure in every universe.

```math
f_{d-1}(L)\ge f_{d-1}(C(d,n))\qquad\text{and}\qquad f_{s-1}(L)\le\varepsilon\, f_{s-1}(C(d,n))
```

- `proposition_3`: (GUB) holds for $`d\le4`$, for lattices in every universe.
- `no_linear_bound`: for every $`c\gt0`$ some Eulerian lattice of rank 6 has $`f_1\lt c\,f_4`$. This is a remark in Section 7 of the written proof, and so is `hinman_inequality_fails`: some Eulerian lattice of rank 6 has $`2f_1\lt f_4`$.
- `isLeast_not_GUB`: the smallest $`d`$ for which (GUB) fails is 5.

**Lean excerpt**

```lean
def GUB (d : ℕ) : Prop :=
  ∀ L : EulerianLattice.{u}, L.topRank = d + 1 → ∀ n : ℕ, d + 1 ≤ n →
    cyclicF d n (d - 1) ≤ L.f (d - 1) → ∀ k < d, cyclicF d n k ≤ L.f k

theorem theorem_2 (d : ℕ) (hd : d = 5 ∨ d = 7 ∨ 9 ≤ d) (ε : ℝ) (hε : 0 < ε) :
    ∃ (L : EulerianLattice.{0}) (n : ℕ), L.topRank = d + 1 ∧ d + 1 ≤ n ∧
      cyclicF d n (d - 1) ≤ L.f (d - 1) ∧
      (L.f (d / 2 - 1) : ℝ) ≤ ε * cyclicF d n (d / 2 - 1)

theorem proposition_3 (d : ℕ) (hd : d ≤ 4) : GUB.{u} d
```

## Lemmas

- `lemma_4` (merging facets) has the face numbers of the written lemma. It is stated for the face poset of a closed Eulerian 4-complex, `EulerianComplex 4`. The conditions are that the poset is finite and graded by dimension plus one, that two cells have a meet, that the intervals below a cell are Eulerian, that every cell lies in a cell of dimension 4, and condition (1) of the written proof. For a complex of convex polytopes the condition on the intervals is a known property of face lattices of polytopes. That fact is not proved here, and the proofs do not need it.
- `K3.K` is the 16-vertex complex. `K3.facets_eq_orbits` shows that its 288 facets are the two orbits under the affine maps of the field with 16 elements. `K3.K_f` and `K3.K_chi` give its face numbers and Euler characteristic 24. The kernel evaluates condition (1) and the counts, without `native_decide`.
- `lemma_5` has the bounds of the written lemma but uses a different surface. Its vertices are three copies of the integers modulo $`n`$, and its triangles are the triples $`i,j,l`$, one from each copy, with $`i+j+l`$ equal to 0 or 1. It has $`3n`$ vertices, $`3n^2`$ edges and $`2n^2`$ triangles. The written proof uses a surface in the $`m`$-cube.
- `EulerianLattice.lemma_6` (free sums) gives the rank of the free sum and the product formula for the polynomials $`F_L`$.
- `lemma_7` has the constant $`4\delta`$ in place of $`2\delta/\kappa_d`$.
- `EulerianLattice.lemma_8`: an Eulerian lattice of rank $`r\ge1`$ has at least $`r`$ elements of rank $`r-1`$.

## Cyclic polytopes

- `cyclicF_eq` describes the faces of dimension $`k\lt d`$ by sets of $`k+1`$ parameters. Such a set is a face if some polynomial of degree at most $`d`$ is nonnegative at all parameters and vanishes exactly on the set.
- `cyclicF_small`: $`f_k(C(d,n))=\binom n{k+1}`$ for $`2(k+1)\le d`$.
- `cyclicF_facets_le`: $`f_{d-1}(C(d,n))\le2\binom n{\lfloor d/2\rfloor}`$ for $`d\ge1`$. It is derived from Gale's evenness condition.
- `facets5`: $`f_4(C(5,n))=(n-3)(n-4)`$ for $`n\ge6`$.
- For $`d\le4`$ the files prove the one-sided estimates that Proposition 3 needs.

## Not covered

- The exact formula for the number of facets of $`C(d,n)`$ for general $`d`$, and the constant $`\kappa_d`$. The bound above replaces them.
- The surface in the $`m`$-cube from the written proof of Lemma 5.
- The remarks in Section 7 on spheres and on the shape of the examples.
- The cases $`d=6`$ and $`d=8`$, which the written proof leaves open.
