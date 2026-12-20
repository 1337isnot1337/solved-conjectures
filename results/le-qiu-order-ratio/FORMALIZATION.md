# Lean formalization of the order ratio asymptotic

The target is the main asymptotic of the [written proof](PROOF.md): for the cyclic group of order $n$,

```math
g(\mathbb Z/n\mathbb Z)=\sqrt{n/3}+O(n^{1/4}).
```

The module is [LeQiuOrderRatio.lean](../../lean/Conjectures/LeQiuOrderRatio.lean), namespace `LeQiuOrderRatio`. It checks with no `sorry`, no custom axioms and no `native_decide`. Every theorem below depends only on `propext`, `Classical.choice` and `Quot.sound`.

## Definitions

For a finite set `A` in an additive abelian group, `kfold A k` is the $k$-fold sumset $kA$ with repetition. It is defined recursively, with $`0A=\{0\}`$. `upTo A h` is the union of $iA$ over $0\le i\le h$. `IsStrongOrder A t` says $t$ is the least positive integer with $tA=G$. `IsWeakOrder A h` says $h$ is the least integer with $\bigcup_{i\le h}iA=G$. `ratioSet G` is the set of $t/h$ over all finite subsets with both orders finite, and `g G` is its supremum. In a finite group this set is finite (`ratioSet_finite`), so the supremum is the maximum in the source's definition. The main theorems use `ZMod n`.

## Main theorems

**Lean excerpt**

```lean
theorem g_asymptotic (hK : KneserHypothesis) (n : ℕ) (hn : 100000 ≤ n) :
    |g (ZMod n) - Real.sqrt ((n : ℝ) / 3)| ≤ 7 * (n : ℝ) ^ ((1 : ℝ) / 4)

theorem g_isBigO (hK : KneserHypothesis) :
    ∃ C : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      |g (ZMod n) - Real.sqrt ((n : ℝ) / 3)| ≤ C * (n : ℝ) ^ ((1 : ℝ) / 4)
```

The two directions are proved separately.

- `le_g` (unconditional): for $n\ge 100000$, $\sqrt{n/3}-7n^{1/4}\le g(\mathbb Z/n\mathbb Z)$.
- `g_le` (assumes `KneserHypothesis`): for $n\ge3$, $g(\mathbb Z/n\mathbb Z)\le\sqrt{n/3}+1$.

The supporting results are as follows.

- `wong_coppersmith`: if every element of a finite abelian group $G$ is $ia+jb$ with $i+j\le h$, then $3\lvert G\rvert\le(h+2)^2$. It is proved from scratch through the minimum-distance diagram, which is shown to be the L-shaped region. `pair_weak_lower` restates it as $\sqrt{3n}-2\le h$ for every pair in $\mathbb Z/n\mathbb Z$.
- `exists_consec_small_weak`: for $n\ge100000$ some pair $`\{a,a+1\}`$ has weak order at most $\sqrt{3n}+6n^{1/4}+15$. In place of Rødseth's theorem it uses an explicit L-shape with parameters $p$, $q=p+1$, $x$, $y$. It proves the covering lemma `cover_consec` and an integer parameter search `exists_params`. Rødseth's Theorem 3, the bound $D(n)<\sqrt{3n}+(3n)^{1/4}+5/2$ for $n>1200$ cited by the written proof, is not formalized; the weaker explicit bound suffices for the $O(n^{1/4})$ asymptotic.
- `consec_strong`: $`\{a,a+1\}`$ has strong order $n-1$. `pair_strong_le`: every pair of finite strong order has strong order at most $n-1$. `pair_ratio_le` gives the unconditional pair bound $t/h\le\sqrt{n/3}+1$.
- `large_set_bound` (assumes `KneserHypothesis`): if $\lvert A\rvert\ge3$, $t\ge2$ and $h\ge1$, then $2t\le n$ and $2t\le h^2+3h$. This is the written proof's quotient argument. It is carried out with the stabilizer $H$ of $(t-1)A$ and the $H$-periodic sets $iA+H$ inside $\mathbb Z/n\mathbb Z$. It uses $2t\le h^2+3h$, which is slightly weaker than the written bound $t\le\lfloor(h+1)^2/2\rfloor$ and suffices for the asymptotic.

## The Kneser hypothesis

Kneser's addition theorem is not in Mathlib, so `KneserHypothesis` states it as an explicit hypothesis. For every $n$ and nonempty $A,B\subseteq\mathbb Z/n\mathbb Z$, let $H$ be the stabilizer of $A+B$. Then

```math
\lvert A+H\rvert+\lvert B+H\rvert\le\lvert A+B\rvert+\lvert H\rvert .
```

The stabilizer `stab S` is the set of $g$ with $`S+\{g\}=S`$. The hypothesis is used only in the upper bound, for sets of size at least three. Consequently `g_asymptotic`, `g_isBigO`, `g_le` and `large_set_bound` are conditional on it. The theorems `le_g`, `wong_coppersmith`, `pair_weak_lower`, `pair_ratio_le`, `pair_strong_le`, `exists_consec_small_weak` and `consec_strong` are unconditional.

## Scope

Covered: the main asymptotic with explicit constants. These are $C=7$ for $n\ge100000$, and the upper bound $\sqrt{n/3}+1$ holds for every $n\ge3$. The result is conditional only on the precisely stated Kneser theorem.

Not covered: the classification for $n\ge10$, that every maximizer is a pair with generating difference and that $g=(n-1)/D(n)$. Also not covered are the comparison with noncyclic abelian groups, the small values for $n\le9$ and the finite computation below 4,096 in [verify.py](verify.py). The exact written larger-set bound $t\le\min(\lfloor n/2\rfloor,\lfloor(h+1)^2/2\rfloor)$ is replaced by the weaker $2t\le\min(n,h^2+3h)$.

[Lean source](../../lean/Conjectures/LeQiuOrderRatio.lean)
