# Lean formalization of the construction (part 2)

The Lean development covers part 2 of the [full statement](README.md#the-full-statement), the construction in [construction.md](construction.md). The final statement is `JohnsonNearlySidonBlocks.nearly_sidon_long_blocks`. It depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`.

**Lean excerpt**
```lean
theorem nearly_sidon_long_blocks (h : ℕ) (hh : 2 ≤ h) (f : ℕ → ℝ) (hf : Tendsto f atTop atTop) :
    ∃ A : ℕ → Finset ℤ, ∃ N₀ : ℕ,
      (∀ n, N₀ ≤ n → (A n).card = n ∧ (∀ a ∈ A n, 0 < a) ∧
        ∀ r s : ℕ, r + s = h →
          (blockCount (signedSumset (A n) r s) 1 : ℝ) ≤ f n ∧
          RunsAtLeast (signedSumset (A n) r s) ((n : ℝ) ^ h / f n)) ∧
      ∀ r s : ℕ, r + s = h →
        Tendsto (fun n => ((signedSumset (A n) r s).card : ℝ) /
          ((n : ℝ) ^ h / (r.factorial * s.factorial))) atTop (𝓝 1)
```

In words: fix $`h\ge 2`$ and any real function $`f`$ with $`f(n)\to\infty`$. Then for every $`n\ge N_0`$ there is one set $`A_n`$ of exactly $`n`$ positive integers that satisfies the following for every pair $`r+s=h`$ at once, including $`r=0`$ and $`s=0`$:

* $`b_1(rA_n-sA_n)\le f(n)`$;
* every element of $`rA_n-sA_n`$ lies in a run of at least $`n^h/f(n)`$ consecutive integers of the sumset, so every maximal block has at least that length;
* $`|rA_n-sA_n|\cdot r!\,s!/n^h\to 1`$.

The definitions are in [Basic.lean](../../lean/Conjectures/JohnsonNearlySidonBlocks/Basic.lean):

* `iterSum A k` is the $`k`$-fold sumset with repetition, with `iterSum A 0 = {0}`.
* `signedSumset A r s` is $`rA-sA`$.
* `blockCount S d` is $`b_d(S)=\lvert\{x\in S: x-d\notin S\}\rvert`$.
* `RunsAtLeast S ℓ` says that each element of $`S`$ lies in an interval of at least $`\ell`$ consecutive integers contained in $`S`$.

## Proof structure

The modules follow the written construction.

* [Arith.lean](../../lean/Conjectures/JohnsonNearlySidonBlocks/Arith.lean) holds the divisible-difference nodes, Lagrange weights and the base-$`K`$ and power-sum vanishing lemmas.
* [Cover.lean](../../lean/Conjectures/JohnsonNearlySidonBlocks/Cover.lean) builds the signed Vandermonde modular cover. It defines the moduli $`m_j=p+jD`$, the CRT digit sets and the box reduction through the adjugate. Its theorem `cover` states that any $`h`$ distinct colours with any signs cover every residue modulo $`L=\prod m_j`$.
* [Special.lean](../../lean/Conjectures/JohnsonNearlySidonBlocks/Special.lean) defines the mixed-radix special digits near the progression ends (`special_cover'`).
* [Identity.lean](../../lean/Conjectures/JohnsonNearlySidonBlocks/Identity.lean) and [Params.lean](../../lean/Conjectures/JohnsonNearlySidonBlocks/Params.lean) prove the interval identity `Aset_identity`:
```math
rA-sA=\bigcup_{d\in rB-sB}\bigl[Ld-s(L-1),\,Ld-s(L-1)+h(L-1)\bigr].
```
The proof covers three cases: a special coarse point, a repeated colour, and the carry correction by Bezout coefficients.
* [Count.lean](../../lean/Conjectures/JohnsonNearlySidonBlocks/Count.lean) proves the counting bound `card_Bsumset_ge`:
```math
q^{\underline h}\,m^h\le |rB-sB|\,r!\,s!.
```
* [Size.lean](../../lean/Conjectures/JohnsonNearlySidonBlocks/Size.lean) bounds the size of the set, the block count $`b_1\le (qm)^h`$ and the run length $`L`$, and shows $`L\,|rB-sB|\le |rA-sA|`$ (`sumset_props`).
* [Construct.lean](../../lean/Conjectures/JohnsonNearlySidonBlocks/Construct.lean) proves the fixed-$`q`$ theorem `construct`. It chooses $`p\equiv 1 \pmod D`$ proportional to $`n`$ and pads one coarse point to reach exactly $`n`$ elements. The bounds are $`b_1\le B_q`$, runs of length at least $`c_q n^h`$ and $`|rA-sA|\,r!\,s!\ge \ell_q n^h`$, where $`\ell_q\to 1`$.
* [Main.lean](../../lean/Conjectures/JohnsonNearlySidonBlocks/Main.lean) diagonalizes over $`q\to\infty`$ against the given $`f`$. The upper bound comes from $`|rA-sA|\le\binom{n+r-1}{r}\binom{n+s-1}{s}`$.

[Lean source (entry module)](../../lean/Conjectures/JohnsonNearlySidonBlocks.lean)

## Not covered

* Part 1, the divergence theorem in [divergence.md](divergence.md), is outside the construction module. Its argument uses weak limits and a zero count for entire functions. An [external Lean proof](README.md#external-lean-proof-of-the-mission-goal) of part 1, outside this development, is recorded separately. Its statement does not include the location bound for order two.
* The order-two location bound $`A_n\subseteq[1,(2+o(1))n^2]`$ is not formalized. The Lean sets are positive integers with no bound on their size.

The written result is still recorded as having no independent mathematical review. This formalization checks part 2 by machine. It does not review part 1.
