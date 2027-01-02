# Lean formalization

The Lean modules prove the [power lower bound](rate.md), the theorem and proposition on [middle distances](middle-distances.md), the [separation window](middle-separation.md) and the [shorter-pair proposition](shorter-pair.md) with its consequences. The main module is [Erdos132RareDistances.lean](../../lean/Conjectures/Erdos132RareDistances.lean). Names below are in the namespace `Erdos132RareDistances`.

**One published theorem is assumed.** The two bounds that allow arbitrary inactive points, `inactive_bound` and `inactive_classes`, take Brass's minimum-distance bound as the explicit hypothesis `BrassHullBound`. No other result has a hypothesis of this kind. In particular the theorem of Hopf and Pannwitz (`largest_distance_rare`), the bound $`b+2`$ for the smallest distance in strictly convex position and the perimeter bound are proved.

## Definitions

- `Plane` is `EuclideanSpace ℝ (Fin 2)`. A configuration is a finite set `P` of points with $`n`$ elements.
- `distances P` is the set of positive distances, `pairCount P d` counts unordered pairs at distance $`d`$, and `rare P` is the set of occurring distances on at most $`n`$ unordered pairs.
- `TwoTop P Δ` says that the largest distance is $`\Delta\gt1`$ and the second-largest is one.
- `active P Δ` is the set $`H`$ of points meeting one of these two distances, and `ends P Δ` is the set $`A`$ of diameter endpoints.
- `leaves P Δ` is the set $`L`$ of points of $`H\setminus A`$ with exactly one neighbor at distance one, that neighbor lying in $`A`$. `leafWeight P Δ` is the sum $`Q`$ of the diameter degrees of these neighbors.
- `classCount P Δ` is the number of classes of diameter endpoints with equal sets of diameter neighbors.

## The power lower bound

There are an absolute $`c\gt0`$ and a threshold $`N`$ such that every set of $`n\ge N`$ points has at least $`c\,n^{1/32768}`$ rare distances.

**Lean excerpt**

```lean
theorem exists_rare_lower_bound : ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ P : Finset Plane, N ≤ P.card →
    c * (P.card : ℝ) ^ (1 / 32768 : ℝ) ≤ (rare P).card
```

The proof follows the sections of the written argument. Its first step is different: the [overlap estimate](../../lean/Conjectures/Erdos132RareDistances/Squeeze.lean) for two distance sets on a circle compares consecutive common distances and does not use the crossing lemma. Estimate (1) of the written proof is therefore not stated in its original form. The other intermediate estimates are in the submodules with absolute constants, in the form needed for the final bound.

## Two rare distances under incidence conditions

`Incidence P s D x` says that $`x`$ is an endpoint of a pair at distance $`D`$, or has two neighbors at distance $`s`$, or has a neighbor at distance $`s`$ which is not an endpoint of a pair at distance $`D`$.

**Lean excerpt**

```lean
theorem two_rare_of_second_largest {P : Finset Plane} {s D : ℝ} (hlt : s < D) (hs : s ∈ distances P)
    (hD : D ∈ distances P) (hle : ∀ d ∈ distances P, d = D ∨ d ≤ s) (hratio : 5 / √29 * D ≤ s)
    (hinc : ∀ x ∈ P, Incidence P s D x) : 2 ≤ (rare P).card
```

The hypothesis $`n\ge5`$ of the written theorem is not needed. `rare_of_mem_middle` is the additional statement: with $`D=s\sqrt{1+h^2}`$ and $`0\lt h\le1/2`$, every occurring distance between $`sh`$ and $`s(1+\sqrt{1-4h^2})/2`$ is rare.

## Counting with exceptions

In this section the second-largest distance is one. In the first four statements $`\Delta=\sqrt{1+h^2}`$ with $`0\lt h\le1/2`$, and lengths lie in $`[h,U]`$ with $`U=(1+\sqrt{1-4h^2})/2`$.

- `card_nonleaf_le_two`: at most two points of $`H\setminus L`$ are at distance $`d`$ from a point of $`H`$.
- `excess_le_leafWeight`: for every finite set of such lengths, the sum of $`\max\{0,m_H(d)-N\}`$ is at most $`Q`$, where $`N`$ is the number of points of $`H`$.
- `two_rare_of_many_lengths`: two distances are rare if $`H`$ is the whole set and more than $`Q`$ such lengths occur.
- `pairs_meeting_complement`: if $`k`$ such lengths have multiplicity at least $`n+1`$, at least $`k(n-N+1)-Q`$ pairs at these lengths are not contained in $`H`$.
- `excess_le_two_mul_leafWeight`: for all lengths $`d\gt0`$ with $`d(1-d)\ge\Delta^2-1`$ the sum of the excesses is at most $`2Q`$.
- `shortest_active_le`: the shortest distance within $`H`$, if it satisfies this inequality, occurs there on at most $`N`$ pairs.

Subtraction in the excess sums is truncated at zero. The sums range over arbitrary finite sets of lengths in the interval, so they include the set of all occurring ones.

The local statements are in submodules, for points of `ℂ` with its usual distance.

- `two_on_side` and `card_each_side`: there are at most two neighbors on each side of any farthest direction. If there are two, they are $`y\in L`$ and $`z\in A`$ with $`|y-z|\lt d`$, and $`z`$ is at distance $`\Delta`$ from the unit neighbor of $`y`$.
- `card_centres_le_four` and `card_centres_le_two`: one ordered pair has at most four centers in the larger interval, and at most two when also $`d^2\ge\Delta^2-1`$.
- `exists_two_centres`: the explicit six-point configuration of the [audit](middle-audit.md) has two centers.
- `Collides.close`: the pair is closer than $`4(\Delta^2-1)`$ when $`\Delta^2-1\le3/16`$, $`7/20\le d\le7/10`$ and $`d^2\ge\Delta^2-1`$.

## When every point meets one of the two longest distances

These statements assume that `active P Δ = P`. A counterexample is a configuration with fewer than two rare distances, and $`a`$ is its shortest distance. The later result of Shi cited in the [overview](README.md) gives two rare distances for every $`n\ge5`$. The statements here are proved independently of it.

- `two_rare_of_leaves_empty`: if $`\Delta\le\sqrt{11}/3`$ and $`L`$ is empty there are two rare distances, and every occurring $`d`$ with $`d(1-d)\ge\Delta^2-1`$ is rare.
- `counterexample_window`: for $`n\ge5`$ a counterexample has $`\Delta-1\le a\lt4(\Delta^2-1)`$. There is no assumption on $`\Delta`$.
- `counterexample_window_close`: for $`\Delta\le\sqrt{11}/3`$ the upper end improves to the value below. The theorem also contains its second form as a multiple of $`\Delta-1`$.
- `counterexample_window_large`: for $`n\ge63`$ the improved upper end holds without an assumption on $`\Delta`$.
- `counterexample_comparable`: for $`n\ge5`$ a counterexample has $`\Delta\le2`$ and $`\Delta-1\le a\lt12(\Delta-1)`$.
- `counterexample_order`: a counterexample has $`n\le\pi(\Delta+1)/(\Delta-1)`$. For $`n\ge85`$ its second-largest distance is at least $`5/\sqrt{29}`$ times the diameter, and for $`n\ge63`$ it has $`\Delta\le\sqrt{11}/3`$.
- `two_rare_of_large`: for $`n\ge63`$ two distances are rare if $`L`$ is empty.
- `counterexample_ratio`: for every $`\varepsilon\gt0`$, all sufficiently large counterexamples have $`a\lt(2+\varepsilon)(\Delta-1)`$.

```math
a\lt\frac{1-\sqrt{1-4(\Delta^2-1)}}{2}
```

**Lean excerpt**

```lean
theorem counterexample_window {P : Finset Plane} {Δ a : ℝ} (hT : TwoTop P Δ) (hP : 5 ≤ P.card)
    (hact : active P Δ = P) (ha : a ∈ distances P) (hmin : ∀ d ∈ distances P, a ≤ d) (hc : (rare P).card < 2) :
    Δ - 1 ≤ a ∧ a < 4 * (Δ ^ 2 - 1)
```

## Arbitrary inactive points, conditional

`BrassHullBound` says that in every finite planar set of $`m`$ points with $`k`$ convex hull vertices the smallest distance occurs on at most $`3m-2k+4`$ pairs. `inactive_bound` deduces, for $`a\lt\Delta-1`$, that the shortest distance occurs at most $`n+2i+4-s`$ times, where $`i`$ is the number of points outside $`H`$ and $`s`$ is `classCount P Δ`. `inactive_classes` deduces $`s\le2i+3`$ for a configuration with fewer than two rare distances.

**Lean excerpt**

```lean
def BrassHullBound : Prop := ∀ (X : Finset ℂ) (a : ℝ), 0 < a → (∀ x ∈ X, ∀ y ∈ X, x ≠ y → a ≤ dist x y) →
  (pairCount X a : ℤ) ≤ 3 * X.card - 2 * hullCount X + 4
```

## Examples from the source notes

- `card_rare_rhombus`: two unit equilateral triangles with a common edge have four vertices and only one rare distance.
- `cross_layer_energy`: for concentric aligned regular $`m`$-gons of radii $`1`$ and $`1/2`$, the sum of the squared multiplicities of the distances between them is at least $`4m^2\lfloor(m-1)/2\rfloor`$.

## What is not covered

- The published bound `BrassHullBound` is not proved.
- The finite tests of the two Python scripts are not repeated in Lean.
- The existence of two rare distances for every $`n\ge5`$ and the nearly linear growth suggested for the problem are not claimed.
