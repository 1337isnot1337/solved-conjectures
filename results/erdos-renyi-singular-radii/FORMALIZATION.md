# Lean formalization of singular radii with exponential gaps

The module formalizes Theorems 1 and 2 of the written proof, which answer the question of Erdős and Rényi on singular radii in the negative. All declarations are in the namespace `ErdosRenyiSingularRadii`.

[Lean source](../../lean/Conjectures/ErdosRenyiSingularRadii.lean)

## Definitions

- A sequence `n : ℕ → ℕ` gives the exponents $`n_1,n_2,\ldots`$ as `n 1, n 2, ...`. The series index is zero based: `term n c k z` is `c k * z ^ n (k + 1)`, and `series n c z` is its `tsum`.
- `IsSingularRadius G ξ` says that $`\lvert\xi\rvert=1`$ and that for every $`\varepsilon\gt0`$ and $`B`$ there are a unit number $`u`$ within $`\varepsilon`$ of $`\xi`$ and $`0\lt r\lt1`$ with $`B\lt\lvert G(ru)\rvert`$.
- `GapSequence η n` records `n 0 = 0`, strict monotonicity, $`n_{k+1}-n_k\gt\eta^{k+1}`$ for every $`k\ge0`$, the bound $`n_k-n_j\gt\eta^{k-j}`$ for every $`0\le j\lt k`$, the limit $`n_k^{1/k}\to\eta`$, and condition (1): the infimum `gapRootInf n m` over $`1\le j`$, $`j+m\lt k`$ tends to $`\eta`$.
- `HasSingularSet n c E` says that the series converges in the open disc, is analytic and unbounded there, and has singular set exactly $`E`$.
- `OneSingular n a G` says that the series with real coefficients `a` has sum $`G`$ in the disc, converges to $`G`$ uniformly on every compact subset of the closed disc omitting 1, that $`G`$ is analytic and unbounded, and that its only singular direction is 1.

## Theorem 1

`theorem_one` takes any real $`\eta\gt1`$ and gives one exponent sequence satisfying `GapSequence` such that:

1. the series with coefficients $`1/k`$ is `OneSingular`;
2. every nonempty closed subset $`E`$ of the unit circle is the singular set of a series with all $`c_k\ne0`$ and $`k\lvert c_k\rvert\to1`$;
3. every closed subset $`E`$ of the circle that contains 1 and is invariant under conjugation is the singular set of a series with all $`c_k\gt0`$ and $`kc_k\to1`$.

The necessary conditions are separate theorems:

- `singularSet_of_nonneg`: for any exponents and nonnegative coefficients, if the series converges in the disc and is unbounded, then the singular set is closed, lies on the circle, contains 1 and is invariant under conjugation.
- `isClosed_singular`: the singular set of any function is closed.
- `exists_singular`: a function unbounded in the disc has a singular radius.

## Theorem 2

`bounded_factor_all_singular` is the first part: if $`\eta\gt1`$, every gap satisfies $`n_{k+1}-n_k\gt\eta^{k+1}`$, and $`n_k\le C\eta^k`$ eventually for some $`C\gt0`$, then every series on these exponents that converges in the disc and is unbounded there is singular in every direction.

The written proof cites the Gaier and Meyer-König theorem for this step. The module proves the needed statement instead, as `hadamard_gap_all_singular`: the exponents are strictly increasing and eventually $`n_{k+1}\ge qn_k`$ with $`q\gt1`$. The proof uses `lacunary_interval`, which bounds the $`\ell^1`$ norm of the coefficients of a lacunary exponential sum with a large first frequency by a constant times its supremum on an interval around 0. It splits the frequencies into residue classes of the index and pairs the sum with a Riesz product and a power of $`(1+\cos t)/2`$.

`theorem_two_envelope` is the second part. It takes $`\eta\gt1`$ and a positive function $`\omega`$ tending to infinity, and gives exponents satisfying `GapSequence` with $`n_k\le\omega(k)\eta^k`$ eventually, and positive nonincreasing weights $`a_k\le2/k`$ such that:

- the series with coefficients $`a_k`$ is `OneSingular`;
- every nonempty closed subset of the circle is a singular set with $`a_k/2\le\lvert c_k\rvert\le3a_k/2`$;
- every closed conjugation invariant subset containing 1 is a singular set with positive coefficients in the same range.

## Coverage

The statements of Theorems 1 and 2 are covered. The exponents and weights in the module are those of the written constructions, with one fixed choice of the stage lengths in Theorem 2. The theorems state existence, so these formulas appear in the definitions `n1`, `n2`, `a2` and `Dlen` used by the proofs. The comparisons with earlier literature in the review page are not formalized.

The goal `Prove2MeErdosRenyiSingularRadii.one_singular_radius` in `integrations/prove2me` follows from `theorem_one`: its definitions of the singular radius and the gap infimum agree with the ones in the module.

## Further claims of the written pages

| Lean theorem | Statement |
|---|---|
| `erdos_renyi_negative` | the negative answer to the question |
| `singular_sets_exact` | with positive coefficients, the possible singular sets are exactly the nonempty closed sets that contain 1 and are invariant under conjugation |
| `radial_harmonic` | the harmonic series tends to infinity along the positive radius |
| `abs_diverges` | the series of absolute values diverges on the circle |
| `block_bound`, `rho_max` | the bound on the block polynomial away from 1, with its maximum |
| `two_implies_one` | the gap condition implies the liminf condition |
| `block_sizes`, `Y_linear` | the size estimates for the blocks |
| `no_hadamard` | the support of a series with one singular radius has no Hadamard gaps |
| `all_residues` | the exponents of one block form cover every residue class |

