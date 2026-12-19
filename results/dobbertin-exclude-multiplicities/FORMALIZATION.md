# Lean formalization of the APN power bound

[Overview](README.md) · [All APN powers](ALL-POWERS.md) · [Lean source](../../lean/Conjectures/DobbertinExcludeMultiplicities.lean)

The module `Conjectures.DobbertinExcludeMultiplicities` formalizes the theorem of [ALL-POWERS.md](ALL-POWERS.md) for every APN power map $`x\mapsto x^d`$, $`d>0`$, on $`K=\mathbb F_{2^n}`$ with $`n\ge3`$. The field is Mathlib's `GaloisField 2 n`. Every quantified object is the one in the written statement. No character-sum estimate is assumed as a hypothesis: the Walsh orthogonality relations, the fourth-moment identities, the two-square certificate and the Gold bound $`W_3^2\le4q`$ used on the horizontal axis are proved in the module.

## Definitions

- `IsAPN f` says that for every $`h\ne0`$ and every $`c`$ the equation $`f(x+h)+f(x)=c`$ has at most two solutions.
- `graph f` is the finite set $`S=\{(x,f(x)) : x\in K\}\subseteq K\times K`$.
- `exclMult f p` is $`m(p)`$: the number of three-element subsets of `graph f` whose sum is $`p`$. These are the unordered triples of distinct graph points summing to $`p`$.
- `IsBinarySidon S` says that the sum of two distinct elements of $`S`$ determines the unordered pair. `IsMaximalBinarySidon S` adds that no point outside $`S`$ can be adjoined with the property preserved.

## Main theorems

`DobbertinExcludeMultiplicities.apn_power_exclude_multiplicity` states that the graph is a maximal binary Sidon set, that every off-graph point has $`m(p)\ge1`$, and that every off-graph point with nonzero first coordinate has $`m(p)\ge 2^n/88-1/3`$.

**Lean excerpt**

```lean
theorem apn_power_exclude_multiplicity (n : ℕ) (hn : 3 ≤ n) [Fintype (GaloisField 2 n)]
    [DecidableEq (GaloisField 2 n)] (d : ℕ) (hd : 0 < d)
    (hf : IsAPN (fun x : GaloisField 2 n => x ^ d)) :
    IsMaximalBinarySidon (graph (fun x : GaloisField 2 n => x ^ d)) ∧
      (∀ p ∉ graph (fun x : GaloisField 2 n => x ^ d),
        1 ≤ exclMult (fun x : GaloisField 2 n => x ^ d) p) ∧
      (∀ p ∉ graph (fun x : GaloisField 2 n => x ^ d), p.1 ≠ 0 →
        ((2 : ℝ) ^ n) / 88 - 1 / 3 ≤ exclMult (fun x : GaloisField 2 n => x ^ d) p)
```

`DobbertinExcludeMultiplicities.apn_power_vertical` gives the same quantitative bound at a vertical point $`(0,b)`$, $`b\ne0`$, when $`n`$ is odd or $`b`$ is not a cube. This is exactly the exception allowed in the written theorem.

**Lean excerpt**

```lean
theorem apn_power_vertical (n : ℕ) (hn : 3 ≤ n) [Fintype (GaloisField 2 n)]
    [DecidableEq (GaloisField 2 n)] (d : ℕ) (hd : 0 < d)
    (hf : IsAPN (fun x : GaloisField 2 n => x ^ d)) (b : GaloisField 2 n) (hb : b ≠ 0)
    (hcase : Odd n ∨ ¬ ∃ y : GaloisField 2 n, y ^ 3 = b) :
    ((2 : ℝ) ^ n) / 88 - 1 / 3 ≤ exclMult (fun x : GaloisField 2 n => x ^ d) (0, b)
```

`DobbertinExcludeMultiplicities.apn_power_distance` states that every other APN map differs from $`x^d`$ in at least $`\max\{2,\lceil q/88+2/3\rceil\}`$ positions. Because the count is an integer, the two real inequalities are equivalent to this bound.

**Lean excerpt**

```lean
theorem apn_power_distance (n : ℕ) (hn : 3 ≤ n) [Fintype (GaloisField 2 n)]
    [DecidableEq (GaloisField 2 n)] (d : ℕ) (hd : 0 < d)
    (hf : IsAPN (fun x : GaloisField 2 n => x ^ d)) (G : GaloisField 2 n → GaloisField 2 n)
    (hG : IsAPN G) (hne : G ≠ fun x => x ^ d) :
    2 ≤ (univ.filter fun x => G x ≠ x ^ d).card ∧
      ((2 : ℝ) ^ n) / 88 + 2 / 3 ≤ (univ.filter fun x => G x ≠ x ^ d).card
```

## Proof structure

The intermediate results hold over any finite field `K` of characteristic two with $`|K|=2^n`$.

- `moment_bound` proves $`44\,C(1,t)\ge3q-88`$ for $`t\ne0,1`$ from the fourth and second Walsh moments and the two-square certificate of Section 1 of [ALL-POWERS.md](ALL-POWERS.md).
- `horizontal_bound` proves the same inequality at $`(1,0)`$. The kernel of $`x\mapsto x^d`$ on $`K^\times`$ has one or three elements (`card_Gk_cases`); in the second case the fibers agree with those of the cube, and `W3_sq_le` proves $`W_3^2\le4q`$ by the Gold quadratic-form argument.
- `Cnt_le_six_mul` links ordered triples to `exclMult`, and `rep_all` proves that every off-graph point is a sum of three distinct graph points. For $`n\in\{3,4\}`$ the proof uses `classify3` and `classify4`, which show that every APN power is a Frobenius twist of the cube there; the vertical axis uses `vertical_pos`.
- `maximal_sidon`, `exclMult_pos`, `exclMult_bound`, `exclMult_vertical_bound` and `distance_bound` are the field-generic forms of the three main theorems.

## Coverage

The module completely formalizes the theorem of [ALL-POWERS.md](ALL-POWERS.md): maximality of the Sidon graph, $`m(p)\ge1`$ off the graph, the bound $`m(p)\ge q/88-1/3`$ off the vertical axis and on the vertical axis outside nonzero cubes in even dimension, and the distance bound. It does not cover the Dobbertin-specific asymptotic $`m(p)=Q/6+O(Q^{9/10})`$ of [PROOF.md](PROOF.md), which uses Lang–Weil, the effective bound of [FINITE.md](FINITE.md), the exact vertical counts of [MOMENT.md](MOMENT.md) and [TRANSFER.md](TRANSFER.md), or a quantitative bound at nonzero cubes in even dimension. At those exceptional vertical points only $`m(p)\ge1`$ is proved.

## Checks

`lake build Conjectures.DobbertinExcludeMultiplicities` completes. The module contains no `sorry`, `admit`, custom axiom or native computation. For each of the three main theorems, the axiom audit in `scripts/verify_lean.sh` reports only `propext`, `Classical.choice` and `Quot.sound`.
