# Lean formalization of the weighted fourth moment

The target is the written argument in [MOMENT.md](MOMENT.md). The Lean module proves its inequalities (1) to (6), their supporting lemmas and the example showing that the exponential base two in (2) cannot be lowered. It assumes no external theorem.

These are estimates for Fourier sums and signed sums. No new rate bound follows, and the trifference rate problem stays open.

## Objects

- `Word ι` is the type of words over the three-letter alphabet `ZMod 3`, with coordinates indexed by a finite type `ι`. Words of length $n$ are the case `Fin n`. The theorems whose names end in `_length` state (1), (4) and (5) in that form.
- `IsTrifferent C` says that every three distinct words of the finite set `C` have a coordinate with three pairwise different letters.
- `LetterEmbedding` is any bijection from the letters to the nonzero vectors of $`\mathbb F_2^2`$. The theorems that use the embedding hold for every choice of it.
- `pairing` is the sum of the coordinate determinants and `fourierSum e C a v` is $`S(v)=\sum_{x\in C}a_x(-1)^{[x,v]}`$. Mathlib's `hammingNorm v` counts the nonzero blocks of $v$, and `hammingDist` is the distance $d$.
- `incident e C I v` is the vertex set $`V_v`$ for the retained coordinates $I$. `pairSum` is $`R_v`$ and `collisionSum` is $X$. Projections are padded with zeros on the deleted coordinates.
- `distinctTriples C` is the set of ordered triples of pairwise distinct words and `rainbowCount` is $r(x,y,z)$.
- `trifferencePoly` and `trifferenceDiag` are $P$ and $D$. `tiltedPoly h` and `tiltedDiag h` are $`P_h`$ and $`D_h`$.

The signed triple sum and the polynomials are transcribed from the written note. The note takes them from Lemma 2 and equation (36) of Girardi, Della Fiore, Lami and Dalai. The Lean source was not compared with a formal version of that paper.

## Theorems

`weighted_fourth_moment` is inequality (1). For every trifferent code, arbitrary complex coefficients and every $`1/3\le t\le 1`$,

```math
\sum_{v}t^{|v|}|S(v)|^4\le 9(2+2t)^n\left(\sum_{x\in C}|a_x|^2\right)^2.
```

**Lean excerpt**

```lean
theorem weighted_fourth_moment_length (n : ℕ) (e : LetterEmbedding) (C : Finset (Word (Fin n)))
    (hC : IsTrifferent C) (a : Word (Fin n) → ℂ) (t : ℝ) (ht : 1 / 3 ≤ t) (ht1 : t ≤ 1) :
    ∑ v : BinWord (Fin n), t ^ hammingNorm v * ‖fourierSum e C a v‖ ^ 4 ≤
      9 * (2 + 2 * t) ^ n * (∑ x ∈ C, ‖a x‖ ^ 2) ^ 2
```

`signed_triple_bound` is inequality (4). If $`|a_x|\le 1`$ and $`|c_{yz}|\le 1`$ for distinct $y,z$ in a trifferent code of size $M$, then

```math
\left|\sum_{x,y,z\ \mathrm{distinct}}a_xc_{yz}2^{-d(y,z)}(-1)^{r(x,y,z)}\right|\le 5M(9/2)^{n/4}.
```

**Lean excerpt**

```lean
theorem signed_triple_bound_length (n : ℕ) (C : Finset (Word (Fin n))) (hC : IsTrifferent C)
    (a : Word (Fin n) → ℂ) (c : Word (Fin n) → Word (Fin n) → ℂ) (ha : ∀ x ∈ C, ‖a x‖ ≤ 1)
    (hc : ∀ y ∈ C, ∀ z ∈ C, y ≠ z → ‖c y z‖ ≤ 1) :
    ‖∑ q ∈ distinctTriples C, a q.1 * c q.2.1 q.2.2 * (1 / 2) ^ hammingDist q.2.1 q.2.2 *
        (-1) ^ rainbowCount q.1 q.2.1 q.2.2‖ ≤ 5 * #C * (9 / 2) ^ ((n : ℝ) / 4)
```

`offDiagonal_bound` is inequality (5) for $`0\le p\le 1`$.

**Lean excerpt**

```lean
theorem offDiagonal_bound_length (n : ℕ) (C : Finset (Word (Fin n))) (hC : IsTrifferent C)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    |trifferencePoly C (1 + 2 * p) - trifferenceDiag C (1 + 2 * p)| ≤
      5 * (1 + ((9 / 2) ^ (1 / 4 : ℝ) - 1) * p) ^ n
```

`tilted_offDiagonal_bound` is inequality (6) for every tilt $`h\ge 0`$ and $`0\le p\le 1`$, with $`E=e^h`$ and $`L=(9/2)^{1/4}`$:

```math
|P_h(1+2p)-D_h(1+2p)|\le 5\left((1-p)E+pL\,\frac{4E-E^{-1}}{3}\right)^n.
```

For the empty code Lean sets $1/M$ to zero, so (5) and (6) also hold there with both polynomials equal to zero.

## Supporting results

| Lean theorem | Statement |
| --- | --- |
| `card_incident_le` | Inequality (2): at most $`2^{k+1}`$ incident words when $k$ coordinates are deleted |
| `sum_norm_pairSum_sq_le` | Inequality (3), multiplicities included |
| `average_collisionSum_le`, `average_pairSum_energy_le` | The two averages over projections |
| `parseval_projections` | Parseval averaged over projections |
| `sum_half_pow_dist_le_one` | The box bound $`\sum_{y\ne x}2^{-d(x,y)}\le 1`$ for each word |
| `sum_offDiag_half_pow_dist_le` | Its sum over the code, at most $M$ |
| `card_le_of_isTrifferent` | $`M\le 2(3/2)^n`$ |
| `rainbowCount_parity` | $`r(x,y,z)\equiv[x,y+z]+[y,z]\pmod 2`$ |
| `card_pairs_le_two` | Each sum comes from at most two ordered pairs of distinct words |
| `signed_triple_bound_uniform`, `uniform_base_bounds` | The bound $`10\left(\tfrac32(9/2)^{1/4}\right)^n`$, with base between 2.18471 and 2.18472 |
| `restriction_local`, `tilt_expansion` | The local factors for (5) and the local expansions for (6) |
| `incidence_matching_example` | For all $k$ and $m$, a trifferent code with injective retained projections and a projected sum of weight one whose graph is a matching on $`2\binom{k}{m}`$ words |
| `incidence_base_two_optimal` | No bound $`K\beta^k`$ with $`0\le\beta\lt 2`$ can replace (2) |

The written example is the case $`m=\lfloor(k-1)/2\rfloor`$ of `incidence_matching_example`.

## Differences from the written proof

- The rank bound in (2) uses a basis of a quotient space in place of a spanning forest.
- The averages over random projections and restrictions are finite weighted sums.
- The last step of (1) uses $`|R+B|^2\le\tfrac32|R|^2+3|B|^2`$ in place of the triangle inequality. The constant is still nine.
- Hölder's inequality in (4) is two applications of Cauchy–Schwarz.
- Inequality (5) is deduced from (6) at $h=0$.

## Scope

The Lean results cover all the mathematical statements proved in the note. They do not cover its comparisons with the literature, such as the base 2.22548 in the earlier estimate and the growth rates of known constructions. They do not define the rate $`R_3`$ or prove any bound for it.

All proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound`.

[Lean source](../../lean/Conjectures/TrifferenceFourthMoment.lean)
