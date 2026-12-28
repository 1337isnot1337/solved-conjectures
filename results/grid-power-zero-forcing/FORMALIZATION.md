# Lean formalization of zero forcing in powers of grids

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3355) with Claude Sonnet 5.6.

The [Lean source](../../lean/Conjectures/GridPowerZeroForcing.lean) formalizes the theorem, Lemmas 1 to 5, both upper bounds and the three remarks of the [written proof](PROOF.md). All names below are in the namespace `GridPowerZeroForcing`.

## Definitions

- `grid b ℓ` is Mathlib's box product of the path graphs on `Fin b` and `Fin ℓ`.
- `graphPower G k` joins distinct vertices whose extended graph distance in $`G`$ is at most $`k`$. The lemma `grid_power_adj` shows that in the grid this means $`\lvert i-i'\rvert+\lvert j-j'\rvert\le k`$.
- `Forced G S` is the set of vertices that eventually turn black from $`S`$: the vertices of $`S`$, and each vertex $`v`$ adjacent to a black vertex all of whose other neighbours are black. `zeroForcingNumber G` is the least size of a finite set that forces every vertex.
- `patternMatrices G` is $`\mathcal S(G)`$: real symmetric matrices whose off-diagonal entries are nonzero exactly on edges. `nullity` is the dimension of the kernel, `maxNullity` is $`M(G)`$ and `minRank` is $`\mathrm{mr}(G)`$.

## Main theorems

For natural numbers $`b,\ell,k\ge1`$ with $`k+1\le\max(b,\ell)`$, the theorems `zeroForcingNumber_grid_power` and `maxNullity_grid_power` give

```math
Z\big((P_b\mathbin{\square}P_\ell)^k\big)=M\big((P_b\mathbin{\square}P_\ell)^k\big)=k\min(b,\ell).
```

**Lean excerpt**

```lean
theorem zeroForcingNumber_grid_power (b ℓ k : ℕ) (_hb : 1 ≤ b) (_hℓ : 1 ≤ ℓ) (hk : 1 ≤ k)
    (h : k + 1 ≤ max b ℓ) :
    zeroForcingNumber (graphPower (grid b ℓ) k) = k * min b ℓ
```

- `printed_conjecture_iff`: for $`b,k\ge1`$ and $`\ell\ge k+1`$, the printed formula $`Z=bk`$ of Conjecture 12 holds exactly when $`b\le\ell`$.
- `minRank_grid_power`: for $`b\le\ell`$ and $`1\le k\lt\ell`$, the minimum rank is $`b(\ell-k)`$.
- `range_best_possible`: for $`k\ge1`$, $`\max(b,\ell)\le k`$ and $`b\ell\ge2`$, one has $`Z\lt k\min(b,\ell)`$.
- `one_variable_obstruction`: let $`b,k\ge1`$, let $`A,B`$ be real symmetric matrices of sizes $`b,\ell`$, each with distinct eigenvalues, and let $`h\ne0`$ have degree at most $`k`$. If $`h(A\otimes I+I\otimes B)`$ has nullity at least $`bk`$, then $`k+b\le\ell+1`$.

## Further statements

- `fpoly_totalDegree`: the total degree of the polynomial is exactly $`k`$ when $`k\lt\ell`$.
- `dd_eq_coeff_interpolate`: `dd` agrees with the definition of the divided difference for every function.
- `minRank_add_maxNullity`: $`\mathrm{mr}(G)+M(G)=\lvert V\rvert`$.
- `zeroForcingNumber_grid_three_two_one`, `printed_conjecture_false`: the value $`2`$ at $`(b,\ell,k)=(3,2,1)`$, so the conjecture as printed is false.

## Steps of the proof

- Upper bounds: `firstColumns_isZeroForcing`, `zeroForcingNumber_grid_le`, and, for every finite graph, `maxNullity_le_zeroForcingNumber`.
- The polynomial `fpoly k ℓ` and the identity for $`f(x,\cos\beta)`$: `fval_cos`, `fval_swap`, `fpoly_degree`.
- Lemma 1: `lemma1` and `lemma1_count`. Lemma 2: `lemma2`. Lemma 3: `lemma3`, with divided differences `dd` defined by the explicit sum over the nodes.
- Lemma 4: `lemma4`. The map `Tmat μ` is real-analytic on the positive orthant and its image there is exactly the set of Jacobi matrices with characteristic polynomial $`\prod_r(x-\mu_r)`$, for distinct $`\mu_r`$.
- Lemma 5: `lemma5` and, for the vanishing of low powers, `pow_tridiagonal`.
- The lower bound, a matrix in $`\mathcal S`$ of nullity $`bk`$ for $`b\le\ell`$ and $`k\lt\ell`$: `exists_matrix`.

Two steps differ in detail from the written proof. Lemma 2 uses a functional equation for $`\prod_{m\lt k}(x-\omega^m)`$ in place of the $`q`$-binomial theorem. Lemma 5 applies the implicit function theorem to the values of the characteristic polynomial at the $`\mu_r`$, and obtains the leading terms from a recursion for matrix powers and divided differences.

The finite-field and exhaustive checks of `check_exact.py` are not formalized. The proofs do not depend on them.
