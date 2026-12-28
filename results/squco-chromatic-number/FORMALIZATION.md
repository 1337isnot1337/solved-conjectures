# Lean formalization

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3450) with Claude Sonnet 5.6.

The written theorems of this result are proved in Lean 4. The sources are
[SqucoChromaticNumber.lean](../../lean/Conjectures/SqucoChromaticNumber.lean) and
[SqucoChromaticNumber/Tables.lean](../../lean/Conjectures/SqucoChromaticNumber/Tables.lean),
with namespace `SqucoChromaticNumber`. The only axioms used are `propext`, `Classical.choice`
and `Quot.sound`. The finite checks are run by the kernel (`decide +kernel`).

## Main statements

**Lean excerpt**

```lean
def square (G : SimpleGraph V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ (G.Adj u v ∨ ∃ w, G.Adj u w ∧ G.Adj w v)

def IsSquco (G : SimpleGraph V) : Prop := Nonempty (square G ≃g Gᶜ)

def HasSqucoGraph (n q : ℕ) : Prop :=
  ∃ G : SimpleGraph (Fin n), IsSquco G ∧ G.chromaticNumber = q ∧ G.cliqueNum = q

theorem theorem_one (q : ℕ) (hpp : IsPrimePow q) (hq : q % 4 = 3) (h : 191 ≤ q) :
    HasSqucoGraph (q ^ 3) q

theorem theorem_two (q : ℕ) (hpp : IsPrimePow q) (hq : q % 4 = 3) (h : 43 ≤ q) :
    HasSqucoGraph (q ^ 3) q

theorem squco_unbounded (B : ℕ) : ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
    IsSquco G ∧ (B : ℕ∞) < G.chromaticNumber ∧ B < G.cliqueNum

theorem chromaticNumber_squco_not_bounded :
    ¬ ∃ B : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), IsSquco G → G.chromaticNumber ≤ B
```

- `theorem_one` and `theorem_two` are Theorems 1 and 2. The proof of `theorem_one` uses no
  table.
- `squco_unbounded` says that chromatic number and clique number are both unbounded on squco
  graphs, and `chromaticNumber_squco_not_bounded` is the negative answer to Problem 30.
- `square_adj_iff_edist` shows that `square` joins exactly the distinct vertices at distance at
  most two, in the sense of Mathlib's extended distance.

## The lemmas and the objects they use

A set of points of $`\mathrm{PG}(2,q)`$ in Lemma 1 is modelled by the cone of nonzero vectors
over it (`IsCone`). The graph $`G_S`$ is `cayley D`, and `offSecant K D` is the cone of
$`S^\circ`$. The line $`\mathrm{PG}(1,q)`$ is Mathlib's projectivization of $`\mathbb F_q^2`$,
and `coneOf S` is the cone of the conic points $`c(S)`$. A half is a set with `Half`, meaning
that it is invariant under $`g^2`$ and that $`g`$ maps it onto its complement. `Good S` says
that $`S`$ is bad for no $`\iota_Q`$ with $`Q`$ off the conic.

| Written statement | Lean |
| --- | --- |
| Lemma 1 | `lemma_one` |
| The map $`c`$ is injective, and the conic has $`q+1`$ points | `conicPoint_injective`, `card_conic` |
| A point is on the conic if and only if $`xz=y^2`$ | `mem_conic_iff` |
| A line meets the conic in at most two points | `mk_eq_of_vero_mem_pair` |
| The line $`x+z=0`$ misses the conic | `vero_off_line` |
| The orbits of $`g`$ have size four, and there are $`(q+1)/4`$ of them | `exists_line_coords` |
| There are $`2^{(q+1)/4}`$ halves, each with $`(q+1)/2`$ points | `card_halves`, `card_half` |
| Lemma 2 | `lemma_two` |
| Lemma 3 | `lemma_three` |
| Lemma 4 | `lemma_four` |
| Inequality (1) and the existence of a good half for $`q\ge191`$ | `inequality_one` (the square of (1)), `count_inequality`, `exists_good_half` |
| The sixteen halves of Section 4 | `tableOK_43` to `tableOK_179` |

In `lemma_four` the exponent is $`\lfloor k/2\rfloor+1`$ with $`k=(q+1)/4`$, which is at least
as strong as the written bound.

## The table

`halfNumber` holds the sixteen hexadecimal numbers of the written table, and `halfList` rebuilds
each half from its number by the written rule. For each prime the kernel checks that the set is
a half and that every point $`Q`$ off the conic has a listed point $`a`$ with $`\iota_Q(a)`$
different from $`a`$ and again in the set. The theorem `good_half_of_check` proves that these
checks give a good half. This test goes through the involutions of Lemma 2 and is not the
line-marking algorithm of `check.py`.

## Not covered

The computational remarks outside the theorems are not formalized: the vector counts for
$`q=43`$ printed by `check.py`, the cross-checks listed in the review, and the enumeration for
$`q\le31`$.

## Related work

[idyllic47](https://github.com/idyllic47/squco-chromatic-lean4) has a Lean proof of a form of
the criterion of Lemma 1 for primes (`squco_of_secants`) and of one graph with chromatic number
67. The present development is independent of it.
