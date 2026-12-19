# Lean formalization of the zero-or-two lower bound

The Lean module `FranklFurediZeroTwo` formalizes the main finite theorem of the
[written proof](PROOF.md) and a finite form of the fixed-even-cap extension. It contains no
`sorry`, no custom axioms and no `native_decide`. Every main theorem depends only on
`propext`, `Classical.choice` and `Quot.sound`.

[Lean source](../../lean/Conjectures/FranklFurediZeroTwo.lean)

## Main theorem

`FranklFurediZeroTwo.frankl_furedi_zero_two_lower_bound` states the theorem of
[PROOF.md](PROOF.md). For all $`r\ge2`$ and $`n\ge r+1`$ there is a family $`H`$ of
$`r`$-subsets of `Fin n` such that every $`(r+1)`$-subset contains exactly zero or exactly
two members of $`H`$, and

```math
\frac{1}{800r^2}\binom nr\le |H| .
```

**Lean excerpt**

```lean
theorem frankl_furedi_zero_two_lower_bound (r n : ℕ) (hr : 2 ≤ r) (hn : r + 1 ≤ n) :
    ∃ H : Finset (Finset (Fin n)),
      (∀ e ∈ H, e.card = r) ∧
      (∀ S : Finset (Fin n), S.card = r + 1 →
        (H.filter (fun e => e ⊆ S)).card = 0 ∨ (H.filter (fun e => e ⊆ S)).card = 2) ∧
      (n.choose r : ℝ) / (800 * r ^ 2) ≤ H.card
```

`frankl_furedi_zero_two_lower_bound_nat` gives the same statement with the inequality
`n.choose r ≤ 800 * r ^ 2 * H.card` in the natural numbers.

## Extension to the caps $`\{0,2,\ldots,2k\}`$

`FranklFurediZeroTwo.frankl_furedi_even_cap_lower_bound` states the following. For
all $`k\ge1`$, $`r\ge1`$ and $`n`$ there is an $`r`$-uniform family on `Fin n` in which
every $`(r+1)`$-set contains an even number of edges, at most $`2k`$, and which has at least
$`\binom nr/(800\,r^{1+1/k})`$ edges. This makes the order $`r^{-1-1/k}`$ claimed in the last
section of PROOF.md explicit for every finite $`n`$. With $`k=1`$ it recovers the main bound.

**Lean excerpt**

```lean
theorem frankl_furedi_even_cap_lower_bound (k r n : ℕ) (hk : 1 ≤ k) (hr : 1 ≤ r) :
    ∃ H : Finset (Finset (Fin n)),
      (∀ e ∈ H, e.card = r) ∧
      (∀ S : Finset (Fin n), S.card = r + 1 →
        Even (H.filter (fun e => e ⊆ S)).card ∧ (H.filter (fun e => e ⊆ S)).card ≤ 2 * k) ∧
      (n.choose r : ℝ) / (800 * (r : ℝ) ^ ((1 : ℝ) + 1 / k)) ≤ H.card
```

## What the definitions model

- Labels are a map `ℓ : α → F` into a finite field. In the final theorems
  $`F=\mathbb F_p`$ for a Bertrand prime $`p`$, with $`16r^3\lt p^2\le100r^3`$ in the main
  theorem. `cls ℓ E i` is the class of label $`i`$ in $`E`$ and `cnt ℓ E i` is its size.
- `choices ℓ E` consists of the sets $`T\subseteq E`$ that omit exactly one vertex of every
  occupied class. When classes have at most two vertices, these are the sets choosing one
  vertex in each doubled class. `bit ℓ f E` is the sum modulo two of the global bits
  $`f(T)`$ over these choices. The bits are shared by all sets, as PROOF.md requires.
- `Q ε a b c` is the occupancy condition with tests 1 and 2: every class has at most two
  vertices, the number of occupied labels has parity $`\varepsilon`$, and a singleton label
  $`x`$ satisfies both power-sum equations, including the summand $`\sum_{i\in D}i`$.
  For $`r`$-sets, the parity of $`|D|=r-|P|`$ is equivalent to the parity of $`|P|`$, so
  this is the same family of constructions. `IsEdge` adds test 3, `bit = 1`, and `graph`
  collects all $`r`$-sets that pass.
- `Qk` and `IsEdgeK` give the cap-$`2k`$ version. Classes may have up to $`2k`$ vertices
  and the second equation uses $`\sum_i d_i\,i`$ with $`d_i=\max(c_i-1,0)`$.

## Proof structure in Lean

- `parent_zero_or_two` proves the parent argument for every labeling, every
  $`\varepsilon,a,b`$ and every bit assignment. For any finite set $`S`$, the number of
  vertices whose deletion gives an edge is $`0`$ or $`2`$. The cases are the same as in
  PROOF.md: a triple class (`bit_sum_triple`: the three bit tests sum to zero), a
  singleton pair (`Q_single_pair`: the quadratic determines the unordered pair, using
  $`2\ne0`$), and a double class (`Q_double_unique`, `choices_erase_double`). Parity
  separates the last two cases (`Q_single_double`). `parent_even_le` is the cap-$`2k`$
  version. It uses `bit_sum_class` for a class of any size $`h\ge2`$.
- The averaging is exact finite double counting, without probability.
  `two_mul_card_bit_one` shows that exactly half of all bit assignments pass the bit test
  of a given set, using the involution that flips one bit at a fixed choice.
  `exists_bits` then keeps half of any family, and the parity bit keeps half again.
  `sum_goodAB_ge` sums over all labelings $`\ell:\alpha\to F`$ and all $`(a,b)`$. With
  $`q=\lvert F\rvert`$ and $`q^2>16r^3`$ it proves that the number of pairs consisting of a
  labeling and a parameter pair $`(a,b)`$ for which a fixed $`r`$-set passes tests 1 and 2
  is at least $`rq^n/2`$. The proof uses the pointwise bound $`[G]\,U\ge r-\#\text{pairs}-r\,\#\text{triples}`$ and
  exact injections showing that each coincidence $`\ell(v)=\ell(w)`$ or monochromatic
  triple occurs for at most $`q^{n-1}`$ or $`q^{n-2}`$ labelings. `exists_large_graph`
  then picks a good triple $`(\ell,a,b)`$ by pigeonhole, which gives
  $`r\binom nr\le 8q^2|H|`$.
- `exists_prime_window` chooses the prime with Mathlib's Bertrand postulate
  `Nat.exists_prime_lt_and_le_two_mul`. `exists_prime_windowK` chooses
  $`p\in(m,2m]`$ with $`m=\lceil4r^{1+1/(2k)}\rceil`$.

## Coverage

The module fully covers the finite main theorem for all $`r\ge2`$ and $`n\ge r+1`$. It also
covers an explicit finite form of the fixed-even-cap extension. Neither statement uses an
unproved hypothesis.

The module does not cover the asymptotic constant $`3/(2e)-o(1)`$. That proof needs the
Poisson limit of the number of monochromatic triples. The cap-$`2k`$ constant
$`\tfrac14((2k+1)!/(ek))^{1/k}`$ is not covered either. The finite statements above use the
cruder constant $`800`$. The upper bound $`1/r`$ recorded in [REVIEW.md](REVIEW.md) is not
formalized.
