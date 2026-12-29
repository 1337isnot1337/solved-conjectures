# Lean formalization

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3782) with Claude Opus 5.6.

All three theorems of the [written proof](PROOF.md) are proved in Lean, and so are its Lemmas 1, 2 and 3 and the answers to Cameron's question. The proofs assume no published theorem. Only the wider statement in the remark after Theorem 3 keeps the theorem of Konvisser and Jonah as a hypothesis.

- [Main module](../../lean/Conjectures/AbelianMinimumCovers.lean)
- [Definitions and embeddings](../../lean/Conjectures/AbelianMinimumCovers/Basic.lean)
- [Polynomial sequences](../../lean/Conjectures/AbelianMinimumCovers/Sequences.lean) and [Lemma 2](../../lean/Conjectures/AbelianMinimumCovers/Hall.lean)
- [Lemma 3](../../lean/Conjectures/AbelianMinimumCovers/Homocyclic.lean) and [Theorem 3](../../lean/Conjectures/AbelianMinimumCovers/Families.lean)
- [Products of a cyclic and an elementary abelian group](../../lean/Conjectures/AbelianMinimumCovers/ProductBound.lean), [the case of equality](../../lean/Conjectures/AbelianMinimumCovers/ProductExclusion.lean) and [small exponents](../../lean/Conjectures/AbelianMinimumCovers/SmallCases.lean)
- [The example group](../../lean/Conjectures/AbelianMinimumCovers/ExampleGroup.lean) and [the covers built from it](../../lean/Conjectures/AbelianMinimumCovers/Construction.lean)

All names below are in the namespace `AbelianMinimumCovers`.

## Definitions

**Lean excerpt**

```lean
def Embeds (A : Type u) (G : Type v) [Group A] [Group G] : Prop :=
  ∃ f : A →* G, Function.Injective f

abbrev C (n : ℕ) : Type := Multiplicative (ZMod n)

def ContainsAllAbelian (n : ℕ) (G : Type u) [Group G] : Prop :=
  ∀ (A : Type) [CommGroup A], Nat.card A = n → Embeds A G

def f (m : ℕ) : ℕ := ∑ i ∈ Finset.Icc 1 m, m / i

def NoSmallerNonabelian (p m : ℕ) : Prop :=
  ∀ (G : Type) [Group G] [Finite G], (∃ a b : G, a * b ≠ b * a) →
    ContainsAllAbelian (p ^ m) G → p ^ f m ≤ Nat.card G
```

`Embeds A G` says that $`G`$ has a subgroup isomorphic to $`A`$. `NoSmallerNonabelian p m` is the statement that Cameron asks about. The bound $`p^{f(m)}`$ in it is the least order of an abelian group that contains all abelian groups of order $`p^m`$. This is Corollary 7.6 of the source paper, and `isLeast_abelian_cover` proves it for every prime $`p`$ and every $`m`$. By `abelianCover_unique`, every abelian group of this order that contains all of them is isomorphic to `AbelianCover p m`, the product of the cyclic groups of order $`p^{\lfloor m/i\rfloor}`$ for $`1\le i\le m`$.

## Results

| Lean theorem | Statement |
|---|---|
| `theorem_one` | For $`q\ge3`$ the least order of a finite group that contains $`C_{2^q}`$, $`C_4^2`$ and $`C_2^4`$ is $`2^{q+3}`$. The least order of an abelian one is $`2^{q+4}`$. |
| `isLeast_cover_two` | The least order of a finite group that contains all abelian groups of order $`2^m`$ is $`2^{g(m)}`$. |
| `theorem_two` | $`g(m)=f(m)`$ for $`m=1,2,3,5`$, $`g(4)=7=f(4)-1`$, and $`g(m)\le f(m)-\lfloor m/6\rfloor`$ for $`m\ge6`$. |
| `hasAbelianMinimumCover_two_iff` | For $`m\ge1`$ the abelian groups of order $`2^m`$ have an abelian minimum cover exactly when $`m\in\{1,2,3,5\}`$. |
| `exists_minimum_abelian_cover` | Theorem 3 for a finite family of finite abelian $`p`$-groups of rank at most $`p-1`$: some finite abelian group contains all of them, and no finite group that contains all of them is smaller. |
| `abelian_minimum_is_minimum` | Theorem 3 in the written wording: a smallest abelian cover is smallest among all finite covers. |
| `exists_smaller_nonabelian` | For $`p=2`$ and $`m=4`$ or $`m\ge6`$ some smaller non-abelian group contains all abelian groups of order $`2^m`$. |
| `isLeast_cover_of_prime` | For $`p\gt m`$, or $`p`$ odd and $`m\le5`$, the least order of a finite cover is $`p^{f(m)}`$. |
| `no_smaller_nonabelian_two_iff` | For $`p=2`$ and $`m\ge1`$ the statement in the question holds exactly when $`m\in\{1,2,3,5\}`$. |
| `noSmallerNonabelian_of_lt_prime` | It holds for $`p\gt m`$. |
| `noSmallerNonabelian_of_odd` | It holds for odd $`p`$ and $`m\le5`$. |

The bounds `card_ge_of_lt_prime` and `card_ge_of_odd_of_le_five` behind the last two rows hold for all finite groups, abelian or not. The lemmas of the written proof are `lemma_one`, `exists_normal_of_exponent_prime` (Lemma 2) and `card_ge_of_homocyclic` (Lemma 3). The order of the group $`G_q`$ is `card_Gq`.

**Lean excerpt**

```lean
theorem no_smaller_nonabelian_two_iff {m : ℕ} (hm : 1 ≤ m) :
    NoSmallerNonabelian 2 m ↔ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 5

theorem exists_minimum_abelian_cover {ι : Type*} [Finite ι] (A : ι → Type v)
    [∀ i, CommGroup (A i)] [∀ i, Finite (A i)] (hA : ∀ i, IsPGroup p (A i))
    (hr : ∀ i, Group.rank (A i) ≤ p - 1) :
    ∃ (K : Type) (_ : CommGroup K) (_ : Finite K), (∀ i, Embeds (A i) K) ∧
      ∀ (G : Type u) [Group G] [Finite G], (∀ i, Embeds (A i) G) → Nat.card K ≤ Nat.card G
```

In the second statement $`p`$ is a prime. `Group.rank` is the least number of generators.

## Differences from the written proof

- **Lemma 2.** The written proof cites P. Hall's theorem on regular $`p`$-groups. The Lean proof shows directly that the elements $`x`$ with $`x^p=1`$ are closed under multiplication in a group of class less than $`p`$. It uses the group of polynomial sequences of Lazard and Leibman.
- **Odd $`p`$ and $`m\le5`$.** The written proof cites Konvisser and Jonah. The Lean proof does not need them. By `card_ge_of_odd`, for odd $`p`$ and $`m\ge4`$ a finite group that contains all abelian groups of order $`p^m`$ has order at least $`p^{2m}`$, and $`f(4)=8`$, $`f(5)=10`$. The argument is close to the written one for $`p=2`$, $`m=5`$. In a group of order $`p^{2m-1}`$ the elementary abelian subgroup of order $`p^m`$ would be normal with cyclic quotient, and this excludes a subgroup $`C_{p^2}^2`$.
- **Lemma 3.** The induction works with abelian sections of the group instead of subgroups. The same induction, applied to abelian groups, gives the lower bounds for abelian covers.

## What is not covered

- The remark after Theorem 3 also states the conclusion of Theorem 3 for all finite families of abelian $`p`$-groups of rank at most 5, for every odd $`p`$. In Lean this is `exists_minimum_abelian_cover_of_normalization`, stated for any rank bound $`R`$. Its hypothesis `hKJ` says that a finite $`p`$-group with an elementary abelian subgroup of order $`p^n`$, $`n\le R`$, has a normal one of the same order. For odd $`p`$ and $`R=5`$ this is the theorem of Konvisser and Jonah, which is not proved here.
- Like the written proof, the Lean development does not settle odd $`p\le m`$ with $`m\ge6`$ or the exact value of $`g(m)`$ for $`m\ge6`$.

## Earlier Lean work

The [`yachi/lean-playground` repository](https://github.com/yachi/lean-playground/commit/7f8fe60817bbf468b6f15fbadc0479735148366a) proved the case $`q=3`$ of Theorem 1 in Lean on 6 November 2026, as the [result page](README.md) explains. It does not treat the set of all abelian groups of order $`p^m`$. No code from it is used here.

## Check

The modules build with the pinned toolchain. The theorems named above depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`.
