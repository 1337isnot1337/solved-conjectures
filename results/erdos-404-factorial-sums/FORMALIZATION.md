# Lean formalization of the fixed-start theorem

The module `Erdos404FactorialSums` formalizes the first theorem of this result, [the fixed-start theorem](fixed-start.md), together with the two statements of [the short-products note](hankel.md) on which it rests. The proof assumes no external theorem. The Fourier inversion behind the covering theorem is proved with finite additive-character sums on `ZMod q`. The development has no `sorry` and no custom axiom. Each main theorem depends only on `propext`, `Classical.choice` and `Quot.sound`.

[Lean source (root module)](../../lean/Conjectures/Erdos404FactorialSums.lean) · [component files](../../lean/Conjectures/Erdos404FactorialSums/)

## What the definitions model

For natural numbers $`a`$ and $`p`$, `Erdos404FactorialSums.f a p : ℕ∞` is the supremum in `ℕ∞` of `padicValNat p (∑ k ∈ A, k !)` over finite sets `A : Finset ℕ` with `a ∈ A` and `a ≤ k` for every `k ∈ A`. When $`a\ge1`$, these are exactly the nonempty finite sets of distinct positive integers with least element $`a`$. Every such sum is positive, so `padicValNat` is the genuine $`p`$-adic valuation. Because the supremum is taken in `ℕ∞`, an infinite value would be recorded as `⊤` rather than collapsed to a junk value.

The constants of the run lemma are `Bc d` $`=(3d)^{3d}`$, `rho q d` $`=q^{-1/(d+1)}/(2(d+1)B)`$ and `Lc q d` $`=3d+d(4d+1)(1+\log_2 q)`$, as in [§1 of the short-products note](hankel.md).

## Main theorems

**Lean excerpt**

```lean
theorem fixed_start : ∃ c : ℝ, 0 < c ∧ ∃ P₀ : ℕ, ∀ p : ℕ, p.Prime → P₀ ≤ p →
    ∀ a : ℕ, 1 ≤ a → 2 * a ≤ p →
      ((⌈Real.exp (c * Real.log p ^ 2 / Real.log (Real.log p))⌉₊ : ℕ) : ℕ∞) ≤ f a p

theorem fixed_start_witness : ∃ c : ℝ, 0 < c ∧ ∃ P₀ : ℕ, ∀ p : ℕ, p.Prime → P₀ ≤ p →
    ∀ a : ℕ, 1 ≤ a → 2 * a ≤ p →
      ∃ A : Finset ℕ, a ∈ A ∧ (∀ k ∈ A, a ≤ k) ∧
        Real.exp (c * Real.log p ^ 2 / Real.log (Real.log p)) ≤
          padicValNat p (∑ k ∈ A, k.factorial)

theorem f_one_gt_pow (k : ℕ) : ∃ P₀ : ℕ, ∀ p : ℕ, p.Prime → P₀ ≤ p →
    ((p ^ k : ℕ) : ℕ∞) < f 1 p
```

- `Erdos404FactorialSums.fixed_start` is the theorem of [fixed-start.md](fixed-start.md). There is an absolute $`c>0`$ such that for all sufficiently large primes $`p`$ and all $`1\le a\le p/2`$ we have $`f(a,p)\ge\exp\bigl(c(\log p)^2/\log\log p\bigr)`$. The real bound is rounded up to a natural number. This is equivalent, since a natural number is at least $`x`$ exactly when it is at least $`\lceil x\rceil`$.
- `Erdos404FactorialSums.fixed_start_witness` is the same bound with an existentially quantified finite witness set `A`. It asserts that a suitable `A` exists and does not construct one explicitly.
- `Erdos404FactorialSums.f_one_gt_pow` is the stated consequence. For each fixed $`k`$, $`f(1,p)\gt p^k`$ for all sufficiently large primes $`p`$.

The two statements of the short-products note are also named theorems.

**Lean excerpt**

```lean
theorem small_run_length (q d : ℕ) (hq : 1 ≤ q) (hd : 1 ≤ d) (a : ℤ) (H : ℕ) (y : ℕ → ℤ)
    (hy0 : ∀ j < H, y j ≠ 0)
    (hrec : ∀ j, j + 1 < H → y (j + 1) ≡ (a + j) * y j [ZMOD q])
    (hsmall : ∀ j < H, |(y j : ℝ)| ≤ rho q d * q) :
    (H : ℝ) ≤ Lc q d

theorem subset_sums_cover : ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, 3 ≤ q → ∀ (a : ℤ) (N : ℕ)
    (u : ℕ → ZMod q), (∀ j < N, IsUnit (u j)) →
    (∀ j, j + 1 < N → u (j + 1) = (a + j) * u j) →
    Real.exp (C * Real.sqrt (Real.log q * Real.log (Real.log q))) ≤ N →
    ∀ b : ZMod q, ∃ S ⊆ Finset.range N, ∑ j ∈ S, u j = b
```

- `Erdos404FactorialSums.small_run_length` is the Lemma of [§1 of the short-products note](hankel.md), the short-product (integer Hankel determinant) bound. If nonzero integers $`y_0,\ldots,y_{H-1}`$ satisfy $`y_{j+1}\equiv(a+j)y_j\pmod q`$ and $`\lvert y_j\rvert\le\rho q`$, then $`H\le L`$. As in the note, no coprimality is assumed.
- `Erdos404FactorialSums.subset_sums_cover` is the Theorem of [the short-products note](hankel.md). There is an absolute $`C`$ such that for $`q\ge3`$, units $`u_0,\ldots,u_{N-1}`$ modulo $`q`$ with $`u_{j+1}=(a+j)u_j`$ and $`N\ge\exp\bigl(C\sqrt{\log q\,\log\log q}\bigr)`$, the subset sums cover $`\mathbb Z/q\mathbb Z`$.
- `Erdos404FactorialSums.cover_explicit` is the explicit form for fixed $`d\ge1`$. The subset sums cover once $`N\ge(L+1)(\log q/\rho^2+1)`$. The asymptotic theorem follows by choosing $`d=\lceil\sqrt{\log q/\log\log q}\,\rceil`$ for large $`q`$ and $`d=1`$ for $`3\le q\le15`$.

## Proof structure

The component files under `lean/Conjectures/Erdos404FactorialSums/` follow the written argument.

- `Moments`, `Functionals`, `Matrices`, `Roots`, `Stretch` and `RunLemma` prove the run lemma. They cover the rising-factorial functionals, the vanishing of small maximal minors (via a Gram-determinant bound and divisibility by $`q`$), the Hankel determinant recursion, the exceptional set of at most $`4r`$ complex roots and the counting of runs.
- `Covering` proves the explicit covering theorem. Its ingredients are finite Fourier inversion with `ZMod.stdAddChar`, the bound $`\lvert1+e(y/q)\rvert^2\le4-16(y/q)^2`$ for $`2\lvert y\rvert\le q`$, from Jordan's inequality, and the run lemma applied to each nonzero frequency.
- `Asymptotic` derives `subset_sums_cover` with explicit numerics.
- `Transfer` and `FixedStart` carry out the block transfer to factorials. Choose $`H=\lfloor c_0\log p/\log\log p\rfloor`$ with $`c_0=1/(4C^2)`$ for a covering constant $`C\ge1`$. For $`1\le m\le p^{2H}-2`$, the full row $`(pm+i)!/(pm)!`$ for $`0\le i\lt p`$ covers every residue modulo $`p^{2H}`$. Each row therefore raises the divisibility from $`p^{v_p((pm)!)}`$ to $`p^{v_p((pm+p)!)}`$, since the jump $`1+v_p(m+1)`$ is at most $`2H`$. A first step modulo $`p`$ uses the terms $`k!`$ for $`a\lt k\lt p`$, of which there are at least $`p/2-1`$. The final valuation is at least $`v_p\bigl(((p^{2H}-1)p)!\bigr)\ge p^{2H}-1\ge p^H`$, and $`p^H\ge\exp\bigl(\tfrac{c_0}{2}(\log p)^2/\log\log p\bigr)`$. The constant obtained is $`c=1/(8C^2)`$.

This is a slightly coarser route than the written proof. It uses whole rows instead of segments of $`\lfloor p/3\rfloor`$ terms and the bound $`p^{2H}-1`$ in place of $`\sum_j p^j`$. It proves the same theorem with the same shape of bound.

## Coverage

The module completely covers the fixed-start theorem of [fixed-start.md](fixed-start.md) (for every $`1\le a\le p/2`$, hence for $`f(1,p)`$), its consequence that $`f(1,p)`$ eventually exceeds every fixed power of $`p`$, and both statements of [hankel.md](hankel.md).

The module does not cover the second theorem of this result, the density $`b_p`$ statement of [integer-levels.md](integer-levels.md) and [tail-estimate.md](tail-estimate.md). It also proves nothing about whether $`f(a,p)`$ is infinite for any fixed pair $`(a,p)`$. That question remains open. The [landing page's](README.md#what-stays-open) remark that this is equivalent to the existence of an infinite sequence with factorial partial sums tending to zero at $`p`$ is not formalized either.

## Checks

`lake build Conjectures.Erdos404FactorialSums` succeeds under the package's pinned Lean 4.35.0 and Mathlib v4.35.0 toolchain. Every component file also compiles with `-DwarningAsError=true`. The root module prints the axiom report:

```text
'Erdos404FactorialSums.small_run_length' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos404FactorialSums.cover_explicit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos404FactorialSums.subset_sums_cover' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos404FactorialSums.fixed_start_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos404FactorialSums.fixed_start' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos404FactorialSums.f_one_gt_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
```
