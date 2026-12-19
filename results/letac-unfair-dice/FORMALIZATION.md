# Lean formalization of Letac’s dice theorem with two representations

The final statement is `LetacUnfairDice.letac_unfair_dice_two_representations` in [the Lean source](../../lean/Conjectures/LetacUnfairDice.lean). It formalizes the full [theorem](README.md) without sorry, custom axioms or native computation. The axiom report is `[propext, Classical.choice, Quot.sound]`.

**Lean excerpt**

```lean
theorem letac_unfair_dice_two_representations (p q : ℤ →₀ ℝ)
    (hp0 : ∀ i, 0 ≤ p i) (hq0 : ∀ j, 0 ≤ q j)
    (hp1 : ∑ i ∈ p.support, p i = 1) (hq1 : ∑ j ∈ q.support, q j = 1)
    (hunif : ∀ m n, sumLaw p q m ≠ 0 → sumLaw p q n ≠ 0 → sumLaw p q m = sumLaw p q n)
    (htwo : ∀ n, (reps p.support q.support n).card ≤ 2) :
    (∀ i ∈ p.support, p i = 1 / p.support.card) ∧
    (∀ j ∈ q.support, q j = 1 / q.support.card) ∧
    (∀ n, sumLaw p q n ≠ 0 → (reps p.support q.support n).card = 1)
```

## What the definitions model

The laws of X and Y are finitely supported functions $`p,q:\mathbb Z\to\mathbb R`$. They are nonnegative and sum to one, so their supports S and T are the finite supports of the two random variables. `reps S T n` is the set of pairs $`(i,j)\in S\times T`$ with $`i+j=n`$. Independence of X and Y is not a separate hypothesis: it is built into the definition of `sumLaw` as the convolution of p and q. Thus `sumLaw p q n` is the probability $`P(X+Y=n)=\sum_{i+j=n}p_iq_j`$ for independent X and Y. Its support is the set of attainable sums. The hypothesis `hunif` says that X + Y is uniform on its support, and `htwo` says that every integer has at most two representations.

In words, the conclusion says that X is uniform on S, Y is uniform on T, and every attainable sum has exactly one representation.

## Structure of the proof

The normalized problem is the structure `Setup`: weights in $`(0,1]`$ on S and T, with at most two representations and with the weights summing to one at each attainable total. `Setup.not_hasFrac` proves that no weight is fractional. The modules follow the written proof.

| Module | Content |
| --- | --- |
| `Basic` | partners, the unit weights at the extreme labels, integrality of the weights |
| `Partners` | at most three pairs with a common difference, collisions in a row |
| `Rect` | the rectangle lemma via indicator polynomials |
| `Common` | the first fractional pair and the common fractional maximum $`M=1-ab`$ |
| `Mahler`, `CaseA` | the [return paths](paths.md) and the Mahler-measure obstruction when $`a+b=1`$ |
| `CaseB`, `CaseBExact` | the [first count](count.md) and its equality case when $`a+b\lt1`$ |
| `CaseBSecond` | the [second class](second.md): inequality (9), $`K\lt M`$, the class $`A_K`$ and the repeated count |

The main file reduces the probabilistic statement to `Setup`. It divides by the largest probabilities and shows that the common value of the law of X + Y is their product.

## Coverage

The theorem is covered in full generality: arbitrary finite supports in $`\mathbb Z`$ with gaps, and arbitrary real probabilities. The broader Letac conjecture, with three or more representations of some sum, is not covered. This file adds Lean verification only and does not change the [audit](audit.md) or review status of the written proof.

[Lean source](../../lean/Conjectures/LetacUnfairDice.lean) · [Lean submodules](../../lean/Conjectures/LetacUnfairDice/)
