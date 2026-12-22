# Lean formalization of the prime-to-general comparison

The module `Erdos711DistinctMultiples` formalizes the whole theorem of [the written proof](transfer.md): both quantitative bounds and the equivalence of the three subpower statements. It assumes no hypotheses. Its only axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Lean source](../../lean/Conjectures/Erdos711DistinctMultiples.lean)

## Definitions

- `Guarantees A h` says that **every** block of $`h`$ consecutive integers $`X,\ldots,X+h-1`$, with $`X\in\mathbb Z`$, contains distinct multiples of the elements of the finite set $`A\subset\mathbb N`$. Formally, there is a map $`g`$ that is injective on $`A`$, with $`X\le g(a)\lt X+h`$ and $`a\mid g(a)`$.
- `P n`, `H n` and `f n` are the least natural numbers (`sInf`) satisfying the defining property for the primes up to $`n`$, for $`\{1,\ldots,n\}`$, and for every set of $`n`$ distinct integers at least two, respectively. For `f n` the block length is `f n * A.sup id`, the multiplier times the maximum $`M`$ of $`A`$, and $`M`$ is not bounded in terms of $`n`$. The lemmas `guarantees_P`, `guarantees_H` and `guarantees_f` prove that each defining set is nonempty, so these minima are attained.
- `L n` is `⌈(P (12 * n) : ℝ) / (4 * n)⌉₊`, which is $`L=\lceil P(12n)/(4n)\rceil`$.
- `NearLinear F` means that $`n^{1-\varepsilon}\le F(n)\le n^{1+\varepsilon}`$ eventually for every $`\varepsilon>0`$, which is $`F(n)=n^{1+o(1)}`$. `Subpower F` is the same with exponents $`\pm\varepsilon`$, which is $`F(n)=n^{o(1)}`$.

## Main theorems

**Lean excerpt**

```lean
theorem main_bounds : ∃ C : ℝ, ∃ N : ℕ, ∀ n ≥ N,
    (H n : ℝ) ≤ C * n * (L n : ℝ) ^ 2 * Real.log n ∧
    (f n : ℝ) ≤ C * (L n : ℝ) ^ 3 * Real.log n

theorem equivalence :
    (NearLinear P ↔ NearLinear H) ∧ (NearLinear H ↔ Subpower f) ∧
      (NearLinear P ↔ Subpower f)
```

Thus $`H(n)\ll nL^2\log n`$ and $`f(n)\ll L^3\log n`$ hold with one absolute constant for all large $`n`$. The two equivalences are also available separately as `nearLinear_P_iff_nearLinear_H` and `nearLinear_H_iff_subpower_f`.

## How the proof is formalized

- **Inequality (1).** `crt_rows` gets the shift from Mathlib's `Nat.chineseRemainderOfFinset` and applies the guarantee at length $`4nL\ge P(12n)`$, which `guarantees_L` supplies.
- **Inequality (3).** `bounded_rows` averages over the translates $`t\in[4n,11n]`$ and gives $`s\,\pi[5n,11n]\le(7n+1)L\lvert S\rvert`$.
- **Inequality (4).** `general_rows` replaces the random rotation and scale with explicit pigeonhole arguments. The rotation is $`\alpha=k/Q`$, with $`Q`$ a prime larger than every modulus and every integer $`k\in[0,Q)`$ considered (`rot_close_card`, `exists_separated`). The scale is $`R=\rho/380`$, with every integer $`\rho\in[80n,228n]`$ considered (`many_prime_scales`, `scale_step`). The new steps are $`p_d=\lfloor R(19+u_d)\rfloor`$ in place of $`\lfloor R(2+u_d)\rfloor`$, and the deletion step first restricts to at most $`n/40`$ moduli. These changes only affect absolute constants. They keep every new step in $`[4n,12n]`$ and make the floors cover all of $`[5n,11n]`$. The lemma `new_point_eq` is the identity showing that each original point has at most $`20L^2`$ images, so $`\lvert S\rvert\gg s/(L^2\log n)`$ as in the written proof.
- **Prime count.** `primesMid_lower` proves $`n\log 2\le 4(\log n)\,\pi[5n,11n]`$ for $`n\ge10^{11}`$ from Mathlib's Chebyshev bounds `Chebyshev.theta_ge` and `Chebyshev.theta_le_log4_mul_x`. The written proof uses the prime number theorem on $`[5n,10n]`$ and $`[6n,8n)`$. The changed parameters above remove that dependence, so the formalization needs no hypothesis about primes.
- **Matchings.** `guarantees_of_rows` cuts a block into $`K`$ sub-blocks of length $`LM`$ and adds the lower bounds for the disjoint unions. It then applies Hall's theorem `Finset.all_card_le_biUnion_card_iff_existsInjective'`.
- **Equivalence.** `half_le_P` gives $`P(n)\ge n/2`$ from Bertrand's postulate. `P_le_H` gives $`P(n)\le H(n)`$, and `n_le_H` gives $`H(n)\ge n`$. `H_le_mul_f` proves $`H(n)\le nf(n-1)`$ using a spare point for the modulus one, and `one_le_f` proves $`f(n)\ge1`$. `L_le_of_P_le` and `H_upper_of_P_upper` convert a bound $`P(12n)\le(12n)^{1+\delta}`$ into $`H(n)\le n^{1+3\delta}`$ and $`f(n)\le n^{4\delta}`$.

## Scope

The formalization covers the full theorem of the written proof. As in the written proof, it does not decide whether the three equivalent statements are true, and it gives no sharp order for $`P`$, $`H`$ or $`f`$. The constants are explicit in the source, for example `C4` and the threshold $`10^{11}`$, but they are not optimized.

Check the module with `lake build Conjectures.Erdos711DistinctMultiples`. [ProofAudit](../../lean/ProofAudit.lean) checks `main_bounds` and `equivalence`. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`.
