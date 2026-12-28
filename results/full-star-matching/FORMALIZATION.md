# Lean formalization

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3691) with Claude Opus 5.6.

The module [FullStarMatching.lean](../../lean/Conjectures/FullStarMatching.lean) proves Theorems 1 to 4 of the [written proof](PROOF.md) and all of Theorem 5 except the bound for the number of bit operations. No published theorem is assumed as a hypothesis. The supporting files are in [the FullStarMatching folder](../../lean/Conjectures/FullStarMatching).

## Definitions

[Defs.lean](../../lean/Conjectures/FullStarMatching/Defs.lean) states the extremal problem for finite sets of three-element sets.

* `fullStar v L` consists of the triples $`\{v,x,y\}`$ with $`x\ne y`$ in $`L`$.
* `Admissible s q H` says that all members of `H` have three elements, that `H` contains no full star with $`q+1`$ leaves, and that any pairwise disjoint members of `H` number at most $`s`$.
* `E s q m` is the largest size of an admissible system on $`m+s`$ points. It is defined by enumeration.
* `Covered s q l T` describes the templates: triple systems on $`s`$ centers and $`l`$ other points in which every triple contains a center and no full star with $`q+1`$ leaves occurs.

[Templates.lean](../../lean/Conjectures/FullStarMatching/Templates.lean) defines `blowUp T x`, which replaces each noncenter by twins, and proves formula (2) as `card_blowUp_eq`. An `Entry` is a rational quadratic polynomial with a progression of arguments; step zero means a single argument. The finite set `entries s q` contains the values found by direct enumeration for $`m\le`$ `threshold s q`, and all affine families of blow-ups of templates with at most $`36s^5q^4`$ noncenters which start at a size of at most `threshold s q` and whose step is $`qg`$ with $`1\le g\le s^{1+s(q-1)}`$.

The functions `entries`, `threshold`, `period`, `slope` and `gam` are computable Lean definitions. They are finite procedures, not practical programs.

## Theorems

Throughout $`s\ge1`$ and $`q\ge2`$. Write $`t(m,q)`$ for Mathlib's `SimpleGraph.turanNumber m q`.

**Theorem 1.** `theorem_one_list` says that for every $`m\ge0`$ the number `E s q m` is the largest value of the entries that apply at $`m`$. By `entries_attained` every entry is the size of an admissible system at every argument where it applies. `theorem_one_formula` is formula (1), above the explicit threshold.

**Lean excerpt**

```lean
theorem theorem_one_formula (hs : 1 ≤ s) (hq : 2 ≤ q) (hm : threshold s q < m) :
    (E s q m : ℚ) = s * (q - 1) / (2 * q) * m ^ 2 + slope s q * m + gam s q (m % period s q)
```

**Theorem 2.** `theorem_two_slope` says that `slope s q` is the maximum in (4) over all letters and all distributions. `theorem_two_bounds` gives both upper bounds in (5). The definition of `period s q` is the number in (6).

**Theorem 3.** Let $`r\ge2`$, $`q=r+1`$, and $`s=r^2`$ or $`s=r^2-1`$. `theorem_three_bounds` shows that the bounds in (5) coincide, and `theorem_three_iff` is the equivalence (9). `IsAffinePlane r L` says that there are $`r^2`$ points, that the members of `L` have $`r`$ points, that two points lie on a unique member, and that there is a unique parallel through each point off a line. Given such a plane, `theorem_three_plane` and `theorem_three_punctured` prove (10) for every $`m`$ above the explicit threshold; the second allows any point to be removed. The constant is the number of noncollinear triples, evaluated in `theorem_three_constant` and `theorem_three_constant_punctured`. An affine plane of every prime power order exists by `exists_plane_of_isPrimePow`, so `slope_of_isPrimePow` gives equality in (5) for prime powers $`r`$ with no hypothesis on planes. The remarks on other sizes are `other_sizes_subset` and `other_sizes_multiple`. For $`s=t=4`$ the theorem `four_four` gives

```math
E_{4,3}(m)=4\,t(m,3)+4m+4
```

above the threshold.

**Theorem 4.** `theorem_four` is (15) for $`m\ge100s^3`$. The constant `excess s i` is defined by the finite extremal problem on $`s`$ centers and $`100s^3+i`$ other points. `theorem_four_bounds` gives $`\lfloor s/3\rfloor^3\le C_{s,i}\le3s^3`$.

**Theorem 5.** Assume $`m\ge400s^3q^4`$ in the first three items.

* `theorem_five_estimate` is (17).
* `theorem_five_links` treats every extremal system and every cover of it by $`s`$ points. The links of the centers off the cover are $`q`$-partite, and for every choice of the parts at most $`16s^5q^4`$ cross pairs are missing in all links together. Lean counts ordered pairs, which gives the factor two in the statement.
* `theorem_five_template` gives an extremal system that is a blow-up of a template with at most $`36s^5q^4`$ noncenters.
* `theorem_five_sizes_partial` bounds the threshold by $`2^{13(sq)^2}`$ and the number of entries by $`2^{51641(sq)^{15}}`$.

## Differences from the written proof

The list for Theorem 1 comes from the bounded templates of Section 5, not from the Ramsey bound and the recursion of Section 1. It covers every $`m\ge0`$ and uses separate congruences for its entries. The denominators in (6) are bounded with a Gram determinant and the inequality between arithmetic and geometric means, since Mathlib does not contain the needed form of Hadamard's inequality.

## Not covered

* The bound $`2^{\mathrm{poly}(sq)}`$ for the number of bit operations in Theorem 5. Lean bounds the threshold and the number of entries, but there is no model of computation, no running-time bound, and no bound for the bit lengths of the coefficients. The written bound does not apply to `entries` as defined. This list enumerates all triple systems for every $`m\le`$ `threshold s q`, while the written procedure does so only for $`m\lt400s^3q^4`$.
* The values $`C_{3,0}=2`$ and $`C_{3,1}=3`$ quoted from Qi and Ding.
