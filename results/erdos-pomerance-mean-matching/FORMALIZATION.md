# Lean formalization of the mean upper bound

The [Lean source](../../lean/Conjectures/ErdosPomeranceMeanMatching.lean) formalizes the upper bound in the [integer proof](PROOF.md). Its main theorem is `ErdosPomeranceMeanMatching.mean_upper_bound_of_BFT_Mertens`. Two analytic inputs enter as explicit, named hypotheses and are **not** proved in Lean: a sieve consequence attributed to Banks, Ford and Tao, and a Mertens-type product bound. The first is not a verbatim citation. It already packages three steps of §2 of the proof (see below). Everything after the stated sieve consequence and the product bound is proved in Lean, without `sorry` or custom axioms.

## Definitions

* `Matchable n m h` says there is a function $`x`$ on the integers $`1\le d\le n`$ that is injective there, with $`m \lt x_d \le m+h`$ and $`d\mid x_d`$. Starting points and representatives are natural numbers.
* `f n m` is the infimum of the lengths $`h`$ with `Matchable n m h`. The lemma `f_le_iff` proves that $`f(n,m)\le h`$ holds exactly when `Matchable n m h` does, so `f` is the least admissible length, as in the source. The lemma `f_le_sq` gives $`f(n,m)\le n^2`$.
* The period is Mathlib's `Nat.lcmUpto n`, the least common multiple of $`1,\ldots,n`$, and `primorial n` is the product of the primes at most $`n`$.
* `Yf n` is $`(\log n)^2\log\log n/\log\log\log n`$ with natural logarithms.

## Main statements

**Lean excerpt**

```lean
theorem mean_upper_bound_of_BFT_Mertens (hB : BFTSieveHypothesis)
    (hM : MertensProductHypothesis) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in Filter.atTop,
      (1 / (Nat.lcmUpto n : ℝ)) * ∑ m ∈ Icc 1 (Nat.lcmUpto n), (f n m : ℝ)
        ≤ C * n * (log (n : ℝ)) ^ 2 * log (log (n : ℝ)) / log (log (log (n : ℝ)))
```

In words, under the two hypotheses there is a constant $`C`$ such that for all sufficiently large $`n`$

```math
\frac1L\sum_{m=1}^{L} f(n,m)\le C\,n(\log n)^2\frac{\log\log n}{\log\log\log n},\qquad L=\mathrm{lcm}(1,\ldots,n).
```

**Lean excerpt**

```lean
theorem upper_tail_of_BFT_Mertens (hB : BFTSieveHypothesis) (hM : MertensProductHypothesis)
    {A : ℝ} (hA : 0 ≤ A) :
    ∃ C K : ℝ, ∀ᶠ n : ℕ in Filter.atTop,
      (((range (Nat.lcmUpto n)).filter (fun m =>
          C * n * (log (n : ℝ)) ^ 2 * log (log (n : ℝ)) / log (log (log (n : ℝ))) < f n m)).card
          : ℝ) / Nat.lcmUpto n ≤ K * (n : ℝ) ^ (-A)
```

This is the upper-tail assertion of the theorem: for each real $`A\ge0`$ the bound fails on a proportion $`O_A(n^{-A})`$ of starting points modulo $`L`$.

## Hypotheses that are not formalized

* `BFTSieveHypothesis` is the consequence of Banks, Ford and Tao, arXiv:1908.08613v3, equations (1.11)–(1.12) and Corollary 6.2, used in §2 of the proof. Sieve the $`y+1`$ sites $`u+1,\ldots,u+y+1`$ by the primes at most $`y^8`$, with $`u`$ uniform modulo the primorial of $`y^8`$. This is the same as choosing one independent uniform residue class per prime. For large $`y`$, fewer than $`cQ(y)/\log y`$ sites survive with proportion at most $`K\exp(-c\sqrt{Q(y)})`$, where $`Q(y)=y\log\log y/\log y`$. The written proof derives this from $`W_y\gg y\log_2 y/(\log y)^2`$ and Corollary 6.2 with $`X=\exp\sqrt{W_y\log y}`$. That derivation and the cited theorems are not formalized. In particular the hypothesis contains three repository-side steps of §2 that are unproved inputs here:
  1. the choice $`X=\exp\sqrt{W_y\log y}`$;
  2. the deduction of $`S_{w_5}\ge W_y/32`$ from Corollary 6.2 and (1.11)–(1.12);
  3. the passage from the independent-random-residue model to $`u`$ uniform modulo the primorial of $`y^8`$ with sites $`u+1,\ldots,u+y+1`$.

  The hypothesis also fixes the second sieve scale at exactly $`y^8`$. It uses one constant $`c`$ for both the threshold and the decay rate, which loses nothing because one can take the minimum of two constants. It is therefore a consequence tailored to the written proof, not a theorem quoted from the paper. Whether Corollary 6.2 of the paper yields it exactly, including the range condition (5.2) and sieving up to $`y^8`$, has not been checked against the paper as part of this formalization.
* `MertensProductHypothesis` states $`\prod_{u \lt p\le v}(1-1/p)\ge c\log u/\log v`$ for $`u_0\le u\le v`$. It follows from Mertens' third theorem, which Mathlib does not contain. Mathlib's Chebyshev bounds alone give the wrong exponent.

## What is proved in Lean

* **Encoding.** `matchable_of_rough_search`: if for each $`d\le n`$ one of $`\lfloor m/d\rfloor+1,\ldots,\lfloor m/d\rfloor+H`$ is coprime to the primorial, then $`f(n,m)\le nH`$. The products are distinct because a rough cofactor is coprime to every $`d'\le n`$.
* **Periodicity and CRT uniformity.** `f_add_lcm` proves period $`L`$. `card_noRough_div` lifts the sample to $`[0,L^2)`$ and shows that $`\lfloor m/d\rfloor`$ runs over complete periods modulo the primorial. `sum_range_mul_crt` is the counting form of the Chinese remainder theorem.
* **Late primes.** `late_sieve` proves, by induction over the primes, that the proportion of residues deleting every site of a set $`U`$ is at most $`(1-q)^{|U|}`$. The sites must be pairwise incongruent modulo each prime. The step is the inequality $`(1-r)^s+(s/p)r(1-r)^{s-1}\le(1-q)^s`$, proved as `sum_pow_sub_le` from `two_term_binomial`.
* **Combination.** `noRough_count_le` splits the primorial at $`w=y^8`$ and combines the early-sieve input with the late-prime bound. `mean_le_of_failProb` and `tail_le_of_failProb` carry out the union bound over $`d`$ and the bound $`f\le n^2`$. For every $`n`$ and $`H`$, they give a mean at most $`nH+n^3\beta`$ and a tail proportion at most $`n\beta`$, where $`\beta`$ is the failure proportion.
* **Parameters.** `y_bounds` and `failProb_le` set $`y=\lceil C\,Y(n)\rceil`$ and choose $`C`$ in terms of $`A`$ and the hypothesis constants. They prove the failure proportion is $`O(n^{-A-1})`$ for large $`n`$.

## Not covered

The lower bound $`n(\log n)^{1-o(1)}`$ of §3 and the prime-case asymptotic with the constant $`24^{1/3}\Gamma(4/3)`$ in [the prime proof](PRIMES.md) are not formalized. The two hypotheses above remain unformalized inputs: the first is a tailored consequence of published results together with three unformalized steps of §2, and the second is a classical theorem. The formalization is therefore conditional: the upper bound is proved in Lean from those two hypotheses, not unconditionally.

## Check

`lake build Conjectures.ErdosPomeranceMeanMatching` and `lake env lean -DwarningAsError=true` succeed under the pinned toolchain. The module is imported by `lean/Conjectures.lean` and its main theorems are in the axiom audit of `scripts/verify_lean.sh`. `#print axioms`, run from an importing file, for the main theorem, the tail theorem and `f_le_iff` reports only `propext`, `Classical.choice` and `Quot.sound`.
