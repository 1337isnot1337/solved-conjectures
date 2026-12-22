# Lean formalization of the order ratio theorem

The whole theorem of the [written proof](PROOF.md) is proved in Lean with no unproved hypothesis. This includes the asymptotic, the exact maximum and its equality case for every order from ten onwards, the comparison with noncyclic groups, and the small orders.

There are two modules.

- [LeQiuExactRatio.lean](../../lean/Conjectures/LeQiuExactRatio.lean), namespace `LeQiuExactRatio`, contains the final theorems.
- [LeQiuOrderRatio.lean](../../lean/Conjectures/LeQiuOrderRatio.lean), namespace `LeQiuOrderRatio`, contains the definitions, the Wong–Coppersmith bound, the covering lemma for pairs and an asymptotic that assumes Kneser's theorem.

Neither uses `sorry`, custom axioms or `native_decide`. The final theorems depend only on `propext`, `Classical.choice` and `Quot.sound`.

## Definitions

For a finite set `A` in an additive abelian group, `kfold A k` is the $k$-fold sumset $kA$ with repetition, and $`0A=\{0\}`$. `upTo A h` is the union of $iA$ over $0\le i\le h$. `IsStrongOrder A t` says $t$ is the least positive integer with $tA=G$. `IsWeakOrder A h` says $h$ is the least integer with $\bigcup_{i\le h}iA=G$. `ratioSet G` is the set of ratios $t/h$ over all finite subsets with both orders finite, and `g G` is its supremum. For a finite group `g_mem_ratioSet` proves that this supremum is attained, so it is the maximum in the source.

`D n` is the least weak order among the pairs $`\{a,a+1\}`$ in $\mathbb Z/n\mathbb Z$. It is defined as an infimum of natural numbers, and `D_attained` proves that a pair attains it for $n\ge2$.

## Main theorems

In `ratio_le`, `ratio_eq_iff` and `g_lt_of_not_isAddCyclic`, `G` is any finite abelian group and `Nat.card G` is its order. In the first two, `A` is a subset of `G`.

**Lean excerpt**

```lean
theorem ratio_le [Finite G] (hn : 10 ≤ Nat.card G) {A : Finset G} {t h : ℕ}
    (ht : IsStrongOrder A t) (hw : IsWeakOrder A h) :
    (t : ℝ) / h ≤ ((Nat.card G : ℝ) - 1) / D (Nat.card G)

theorem ratio_eq_iff [Finite G] (hn : 10 ≤ Nat.card G) {A : Finset G} {t h : ℕ}
    (ht : IsStrongOrder A t) (hw : IsWeakOrder A h) :
    (t : ℝ) / h = ((Nat.card G : ℝ) - 1) / D (Nat.card G) ↔
      (∃ a b : G, a ≠ b ∧ A = {a, b} ∧ AddSubgroup.zmultiples (b - a) = ⊤) ∧
        h = D (Nat.card G)

theorem g_eq {n : ℕ} (hn : 10 ≤ n) : g (ZMod n) = ((n : ℝ) - 1) / D n

theorem g_lt_of_not_isAddCyclic [Finite G] {n : ℕ} (hcard : Nat.card G = n) (hn : 10 ≤ n)
    (hG : ¬ IsAddCyclic G) : g G < g (ZMod n)

theorem g_two : g (ZMod 2) = 1

theorem g_small {n : ℕ} (h3 : 3 ≤ n) (h9 : n ≤ 9) :
    g (ZMod n) = max 2 (((n : ℝ) - 1) / D n)

theorem g_asymptotic (n : ℕ) (hn : 100000 ≤ n) :
    |g (ZMod n) - Real.sqrt ((n : ℝ) / 3)| ≤ 7 * (n : ℝ) ^ ((1 : ℝ) / 4)

theorem g_isBigO :
    ∃ C : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      |g (ZMod n) - Real.sqrt ((n : ℝ) / 3)| ≤ C * (n : ℝ) ^ ((1 : ℝ) / 4)
```

In words, let $G$ be a finite abelian group of order $n\ge10$ and let $A$ have strong order $t$ and weak order $h$. Then

```math
\frac th\le\frac{n-1}{D(n)}.
```

Equality holds exactly when $A$ has two elements whose difference generates $G$ and $h=D(n)$. So the cyclic group has maximum $(n-1)/D(n)$, each of its maximizers is such a pair, and every noncyclic group of the same order has a strictly smaller maximum.

## The proof in Lean

- `large_set_bound`: in every finite abelian group of order $n$, a set with at least three elements satisfies $2t\le n$ and $2t\le(h+1)^2$. For integer $t$ this is the written bound $t\le\min(\lfloor n/2\rfloor,\lfloor(h+1)^2/2\rfloor)$. The proof passes to the quotient by the stabilizer of $(t-1)A$, as in the written argument. It uses Kneser's theorem for all abelian groups, `kneser_general` in [PlagneExactOrder.lean](../../lean/Conjectures/PlagneExactOrder.lean), and `wong_coppersmith` when the image of $A$ has two elements.
- `pair_generates` and `pair_orders`: if a pair has finite strong order, its difference generates the group. If the difference generates a group of order $n\ge2$, the strong order is $n-1$ and the weak order is at least $D(n)$.
- `D_le_large`: if $n\ge10000$ and $r=\lfloor\sqrt n\rfloor$, then $D(n)\le2r-3$. Parameters in the covering lemma `cover_consec` are chosen explicitly. This replaces Rødseth's theorem, which is not formalized.
- `beats_D`: for every $n\ge10$ other than 17 and 25, the pair ratio is larger than any ratio that `large_set_bound` allows. For $n\lt10000$ the kernel evaluates a search over the parameters of `cover_consec`. The orders 15, 35, 49 and 143 use explicit pairs.
- `triples_17` and `triples_25`: at orders 17 and 25 the bound leaves one possible tie each, $(h,t)=(3,8)$ and $(4,12)$, and only for sets of three elements. The kernel checks all three-element subsets of the two cyclic groups, stored as bit patterns. `triple_exponent_five` handles the noncyclic group of order 25.
- `g_small` needs no enumeration. For $n\le9$, `large_set_bound` gives $t\le2h$ for sets with at least three elements. The set of nonzero elements has strong order two and weak order one when $n\ge3$, by `two_le_g`.
- `kneserHypothesis_holds` proves the hypothesis `KneserHypothesis` of the earlier module from `kneser_general`. The two asymptotic theorems then follow from their conditional versions there.

## Scope

Every part of the theorem in the written proof is covered. The finite checks are evaluated inside the Lean kernel and do not rely on [verify.py](verify.py).

Some intermediate statements of the written argument are not formalized because the Lean proof does not need them. These include Rødseth's bound $D(n)\lt\sqrt{3n}+(3n)^{1/4}+5/2$ for $n>1200$, the translation between steps $1,s$ and consecutive pairs, the test with $K(n)$ from the verifier, and the list of numerical values of the maximum for orders two to nine, of which only the value at two is stated in Lean.

[Lean source](../../lean/Conjectures/LeQiuExactRatio.lean)
