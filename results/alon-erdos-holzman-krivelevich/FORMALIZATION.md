# Lean formalization: clique saturation under a maximum degree bound

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3463) with Claude Sonnet 5.6.

The [Lean source](../../lean/Conjectures/AlonErdosHolzmanKrivelevich.lean) covers the theorem of `saturation.md` (Conjecture 1 of Alon, Erdős, Holzman and Krivelevich, and the edge asymptotic) and the theorem of `uniform.md` (estimates when the clique size varies). All names below are in the namespace `AlonErdosHolzmanKrivelevich`.

## Definitions

* `IsKSaturated k G` says that $`G`$ is maximal among the $`K_k`$-free graphs on its vertex set. `isKSaturated_iff` gives the usual form: $`G`$ is $`K_k`$-free and adding any missing edge creates a $`k`$-clique.
* `IsPreCore k G ℋ` is conditions (1)–(4) of the authors' definition. `IsCore k G ℋ` adds their condition (5).
* `IsWeighting c ℋ y` says that the weights are nonnegative on the family, sum to one and have load at most $`c`$ at every vertex. `cost ℋ y` is $`\sum_H \lvert H\rvert y_H`$.
* `coreValues k c` is the set of costs over all weighted $`k`$-pre-cores on finite vertex types, and `coreParam k c` is its infimum, the parameter $`K_k(c)`$.
* `satNumber k n D` is $`F_k(n,D)`$, with values in the extended naturals: it is infinite when no saturated graph on $`n`$ vertices has all degrees at most $`D`$.
* `minMaxDegree k n` is $`M_k(n)`$.

## The conjecture

* `isLeast_coreValues`: for $`k\ge4`$ and $`2/3\le c\lt 1`$, the number $`2(k-2)`$ is the least element of `coreValues k c`. In particular the infimum is attained.
* `coreParam_eq`: under the same hypotheses $`K_k(c)=2(k-2)`$.
* `conjecture_one`: for every $`k\ge4`$ there is a constant in $`(0,1)`$ from which on, below $`1`$, the parameter equals $`2(k-2)`$. The constant used is $`2/3`$ for every $`k`$.
* `satNumber_asymptotic`: for $`k\ge4`$ and $`2/3\lt c\lt 1`$ there are $`C`$ and $`N`$, depending on $`k`$ and $`c`$, such that for all $`n\ge N`$ the number $`F_k(n,\lfloor cn\rfloor)`$ is finite and differs from $`2(k-2)n`$ by at most $`C`$.

**Lean excerpt**

```lean
theorem satNumber_asymptotic {k : ℕ} (hk : 4 ≤ k) {c : ℝ} (hc : 2 / 3 < c) (hc1 : c < 1) :
    ∃ (C : ℝ) (N : ℕ), ∀ n ≥ N, ∃ e : ℕ, satNumber k n ⌊c * n⌋₊ = e ∧
      |(e : ℝ) - 2 * ((k : ℝ) - 2) * n| ≤ C
```

## Steps of the written proof stated separately

* `coreValuesCore_eq` and `IsPreCore.exists_core`: for $`k\ge3`$ every pre-core becomes a core by adding edges, so cores and pre-cores give the same values.
* `exists_weighting_iff_fractional_matching`: for $`c\gt 0`$, feasible weights exist exactly when there is a fractional matching of total at least $`1/c`$.
* `orderedCycles_isPreCore` and `orderedCycles_weighting`: the three sets built from ordered cycles of lengths six and nine form a pre-core, and weights $`1/3`$ have cost $`2(k-2)`$ when $`c\ge2/3`$.
* `hajnal_inequality`: Hajnal's clique inequality, for a nonempty family of $`s`$-cliques whose union contains no clique of size $`s+1`$.
* `two_mul_le_card`: in a pre-core with a weighting for some $`c\lt 1`$, every member has at least $`2(k-2)`$ vertices.
* `exists_sparse_saturated`: with $`L=k-2\ge2`$ and $`n\ge 3L`$, there is a saturated graph on $`n`$ vertices with all degrees at most $`\max\{2L,\lfloor(2n+3L)/3\rfloor\}`$ and at most $`2L(n-3L)+\binom{3L}{2}`$ edges.
* `edges_lower_bound`: the lower bound $`2(k-2)n-C`$ for all large $`n`$, valid for every $`c\lt 1`$ and $`k\ge3`$.

## When the clique size varies

* `minMaxDegree_bounds`: for all $`3\le k\le n`$,

```math
\sqrt{(k-2)n/3}\le M_k(n)\le 201\sqrt{(k-2)n}.
```

* `satNumber_bounds`: for $`3\le k\le n`$ and integers $`D`$ with $`200\sqrt{(k-2)n}\le D\le n-1`$, the number $`F_k(n,D)`$ is finite and

```math
\frac{(k-2)n^2}{6D}\le F_k(n,D)\le 30000\,\frac{(k-2)n^2}{D}.
```

The constants are absolute. The lower bounds are `sq_lower` and `edges_lower_uniform`, which hold, for $`3\le k\le n`$, for any saturated graph with all degrees at most $`D`$. The array of cliques is `arrayGraph`, its clique bound is `array_clique_card`, the filling of the order and the degree and edge counts are `exists_array_saturated`, and the complete multipartite case is `turan_saturated`.

## Literal forms

- `sInf_coreValuesCore_eq`: the conjecture with the parameter taken over cores, as in the authors' definition.
- `tendsto_satNumber_div`: the number divided by $`n`$ tends to $`2(k-2)`$.

## Differences from the written proofs

* In the array, the bound of $`L+1`$ on a clique meeting two indices is proved by showing that at most one row occurs at both indices. This uses the same rule (1) and the same contradiction modulo three.
* The array orientation is fixed by an arbitrary enumeration of the index pairs.

## Not covered

The finite checker `check_saturation.py` is not transcribed; neither proof depends on it. Comparisons with earlier estimates in the literature are not formalized. No claim is made that the threshold $`2/3`$ or any constant is optimal.
