# Lean formalization of the signed Cesàro construction

The written result is [PROOF.md](PROOF.md). The root module is [ErdosHananiSignedCesaro.lean](../../lean/Conjectures/ErdosHananiSignedCesaro.lean). All names below are in the namespace `ErdosHananiSignedCesaro`.

## What the definitions model

[Framework.lean](../../lean/Conjectures/ErdosHananiSignedCesaro/Framework.lean) defines the objects of §1.

* `cesaroMean a ε N` is the average of the first $`N`$ partial sums of $`\sum_{j\ge1}\varepsilon_ja_j`$. The value at index zero is not used.
* `cesaroAttainable a` is $`SC(a)`$: all finite limits of those averages over sign sequences with values in $`\{-1,1\}`$.
* `evenIntegers` is $`2\mathbb Z`$ inside the reals.
* `IsLSeries δ a n` says that $`\delta\gt0`$, that `n` is a strictly increasing sequence of positive indices, that $`a_j\ge0`$, that $`a_{n_i}\ge\delta`$ and that $`a_j=0`$ away from the range of `n`.

## Main statements

The theorem of §1 is `main_theorem`.

**Lean excerpt**

```lean
theorem main_theorem (γ : ℝ) (h0 : 0 ≤ γ) (h1 : γ < 1) :
    ∃ a : ℕ → ℕ, ∃ n : ℕ → ℕ,
      IsLSeries 1 (fun j => (a j : ℝ)) n ∧ Tendsto n atTop atTop ∧
      cesaroAttainable (fun j => (a j : ℝ)) = evenIntegers ∧
      (fun i => (a (n i) : ℝ)) =o[atTop] (fun i => (n i : ℝ) ^ (1 - γ)) ∧
      (γ = 0 → n = Nat.succ) ∧
      (0 < γ → (fun i => (n (i + 1) : ℝ) - n i) =o[atTop] (fun i => (n i : ℝ) ^ γ))
```

| Lean name | Statement |
| --- | --- |
| `full_support` | There are positive integers $`a_j=o(j)`$, $`j\ge1`$, with $`SC(a)=2\mathbb Z`$. |
| `rescale` | If $`a`$ has lower bound one and $`SC(a)=2\mathbb Z`$, then for $`0\lt\delta\le c`$ the sequence $`ca`$ has lower bound $`\delta`$ and $`SC(ca)=2c\mathbb Z`$, which is neither empty nor the whole line. |
| `problem_four_a_false` | Part (a) of Problem 4 of Erdős and Hanani has a negative answer for every $`0\lt\gamma\lt1`$. |
| `problem_four_b_false` | Part (b) has a negative answer for every $`0\le\gamma\lt1`$. |
| `signingConjecture_false` | The signing conjecture recorded by Erdős in 1961, stated as `SigningConjecture`, is false. |
| `signingConjecture_iff` | That conjecture is equivalent to `FullSupportPartB`, part (b) at $`\gamma=0`$ for full support. |
| `identity_one` | Identity (1). |

## The separate constructions

* §2. `short_example` gives gaps at most $`2n_i^{1/2}`$ and terms at most $`n_i^{3/8}`$ with $`SC(a)=2\mathbb Z`$. `short_example_isLittleO` states the consequence with little-o of $`n_i^{9/16}`$ and $`n_i^{7/16}`$.
* §§3 and 4. `block_lemma` gives, for each $`D\ge10`$, arbitrarily large even $`M`$ and nonzero integers $`c_0,\ldots,c_{M+1}`$ with total zero, $`\lvert c_j\rvert\le32M/D`$, error sum at most $`1/D`$ and $`\lvert x_k\rvert\le56/D`$ for $`k\le M`$. The limit (5), in the form of `numbers_small`, is proved in [BlockNumbers.lean](../../lean/Conjectures/ErdosHananiSignedCesaro/BlockNumbers.lean); the induction of §4 is in [Block.lean](../../lean/Conjectures/ErdosHananiSignedCesaro/Block.lean).
* §5. `full_range` is the infinite sequence, in [FullRange.lean](../../lean/Conjectures/ErdosHananiSignedCesaro/FullRange.lean).
* §6. `power_saving` takes $`0\lt\alpha`$ and $`\max\{1-2\alpha,2(1-\alpha)/3\}\lt\beta\lt1-\alpha`$ and gives gaps $`O(n_i^\alpha\log n_i)`$, terms $`O(n_i^\beta)`$ and $`SC(a)=2\mathbb Z`$. `power_saving_interior` gives, for every $`0\lt\gamma\lt1`$, both bounds with powers strictly below $`\gamma`$ and $`1-\gamma`$. It uses [Cells.lean](../../lean/Conjectures/ErdosHananiSignedCesaro/Cells.lean) and [PowerSaving.lean](../../lean/Conjectures/ErdosHananiSignedCesaro/PowerSaving.lean) and does not use the block lemma.

## Differences from the written argument

The statements above are those of the written result. Some internal estimates are proved differently.

* In §4 the bound on the set-aside sites uses a larger constant than (10); $`M`$ is chosen accordingly.
* In §6 the indicator of $`\lVert qx\rVert\le s`$ is replaced by the triangle function of half-width $`s`$, the divisor sums are bounded using $`\tau(n)^K=O_K(n)`$ for a large fixed $`K`$, and the moving-interval argument is an instance of the general theorem `Blocks.limit_even`.

## Further claims of the written pages

| Lean theorem | Statement |
|---|---|
| `identity_one_middle`, `identity_one_tendsto` | the middle equality of identity (1) and the limit of its left side |
| `explicit_1961` | the explicit counterexample to the 1961 conjecture |
| `main_theorem_delta` | the theorem with any positive lower bound, keeping both growth bounds |
| `product_littleO` | the review's remark on the product bound |

## Not covered

The positive answer to part (a) at $`\gamma=1`$ is Corollary 1(a) of Erdős and Hanani and is not formalized here. The unrestricted examples from earlier work mentioned in the landing page are not formalized either. The other calculations on the review page and the internal estimates of the proof are not all stated as separate theorems. No published theorem is taken as a hypothesis.

## Checks

The modules compile with `lake env lean -j1 -DwarningAsError=true -M4500`. The main statements depend only on `propext`, `Classical.choice` and `Quot.sound`.
