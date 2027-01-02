# Lean formalization of the step-two inversion theorem

**The unconditional Lean result covers only the sizes $`4\le n\le131`$, together with the last 128 places at every size $`n\ge132`$ and the first 60 places at every size $`n\ge4096`$.** The complete statement is proved in Lean only from two hypotheses, `CertificateClaim` and `AnalyticClaim`. Both are claims of the written proof itself, not of the literature. We tried the other routes first. Formalizing the analytic part (the Fourier estimate, the path construction and the middle and tail analyses) was out of reach. So was a kernel replay of the C++ certificate through size 4095, which makes about $`1.1\times10^{10}`$ comparisons. Taking these two claims as hypotheses was the only route left to a statement for all $`n`$.

The target is [Dukes, Conjecture 4.1(ii)](https://arxiv.org/pdf/math/0412222#page=11), with the equality cases of the [written proof](INVERSION.md). The Lean source is [DukesInvolutionInversions.lean](../../lean/Conjectures/DukesInvolutionInversions.lean), and its submodules are in the [DukesInvolutionInversions folder](../../lean/Conjectures/DukesInvolutionInversions). All statements live in the namespace `DukesInvolutionInversions`. The main theorems use only the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Definitions

`invs w` is the number of pairs $`i\lt j`$ in `Fin n` with $`w(i)\gt w(j)`$. `count n k` is the number of permutations `w` of `Fin n` with `w (w i) = i` for every `i` (the identity included) and `invs w = k`. So `count n k` is the number $`a_{n,k}`$ of the written proof. These definitions agree with the goal statement `Prove2MeDukesOrdinary.step_two` in the repository's prove2me mission.

## Main theorems

`step_two_le_131` proves the conjecture with its equality cases for $`4\le n\le131`$. It needs no hypotheses.

**Lean excerpt**

```lean
theorem step_two_le_131 (n k : ℕ) (hn : 4 ≤ n) (hn' : n ≤ 131) (hl : 2 ≤ k)
    (hu : k + 2 ≤ n.choose 2) :
    count n (k-2) * count n (k+2) ≤ (count n k)^2 ∧
    (count n (k-2) * count n (k+2) = (count n k)^2 ↔
      (n = 4 ∧ (k = 2 ∨ k = 4)) ∨ (n = 6 ∧ (k = 3 ∨ k = 5)))
```

`step_two` proves the same statement for every $`n\ge4`$, from the two hypotheses described below.

**Lean excerpt**

```lean
theorem step_two (hc : CertificateClaim) (ha : AnalyticClaim) (n k : ℕ) (hn : 4 ≤ n)
    (hl : 2 ≤ k) (hu : k + 2 ≤ n.choose 2) :
    count n (k-2) * count n (k+2) ≤ (count n k)^2 ∧
    (count n (k-2) * count n (k+2) = (count n k)^2 ↔
      (n = 4 ∧ (k = 2 ∨ k = 4)) ∨ (n = 6 ∧ (k = 3 ∨ k = 5)))
```

`parity_unimodal_le_131` proves that each parity subsequence $`j\mapsto a_{n,2j+q}`$ with $`q\in\{0,1\}`$ is unimodal for $`4\le n\le131`$. It uses `oneMode` from the signed-involution module. `parity_unimodal` proves the same for every $`n\ge4`$ from the same two hypotheses. Both use the written proof's argument: positive entries have no zero between them, and adjacent ratios in each parity do not increase.

## Proved end ranges at larger sizes

`strict_left` proves the strict inequality $`a_{n,i-2}a_{n,i+2}\lt a_{n,i}^2`$ for every $`n\ge4096`$ and $`2\le i\le60`$. This is the direct calculation in "The first 60 places" of [the low-count section](LEFT.md). The matching numbers $`B_j=\binom{n-j}{j}`$ give $`B_j\le a_{n,j}`$. The upper bound by compositions into odd parts is formalized in exact integer arithmetic. In place of the estimate $`1.017^2`$, the ratio bound $`B_{l-1}/B_l\le1/62`$ gives $`a_{n,j}\cdot62^j\le B_jT_j`$ with $`T_j=\sum_m\mathrm{comp}(j,m)\,62^m`$, and the kernel checks $`T_{i-2}T_{i+2}\,i(i-1)\lt 62^{2i}(i+1)(i+2)`$ for $`2\le i\le60`$ (`left_check`).

**Lean excerpt**

```lean
theorem strict_left (n i : ℕ) (hn : 4096 ≤ n) (hi : 2 ≤ i) (hi' : i ≤ 60) :
    count n (i-2) * count n (i+2) < count n i ^ 2
```

`strict_right` proves the strict inequality for every $`n\ge132`$ at the indices $`k`$ with $`2\le\binom n2-k\le128`$. This covers the range of "The last 128 places" in [the high-count section](RIGHT.md), and more sizes, by a different argument. Put $`r_n(d)=a_{n,N-d}`$ with $`N=\binom n2`$. The recurrence gives, for $`2\le d\le n`$, the relation $`r_{n+2}(d)=r_{n+2}(d-2)+r_n(d)`$. Also $`r_{n+2}(d)=r_n(d)`$ for $`d\le1`$. So in each parity class $`r_{n+2}`$ is the sequence of prefix sums of $`r_n`$ there. Prefix sums of a positive log-concave sequence are strictly log-concave. A kernel check at sizes 130 and 131 starts the induction. At odd sizes the entry $`r_n(1)`$ is zero (`count_top_sub_one`), and the comparison at $`d=3`$ is then trivial.

**Lean excerpt**

```lean
theorem strict_right (n k : ℕ) (hn : 132 ≤ n) (hk : 2 ≤ k) (hk' : k + 2 ≤ n.choose 2)
    (hd : n.choose 2 ≤ k + 128) :
    count n (k-2) * count n (k+2) < count n k ^ 2
```

## The two hypotheses

`CertificateClaim` states the strict inequality for $`132\le n\le4095`$ and $`2\le k\le\binom n2-129`$. This is the part of the [finite certificate](FINITE.md) beyond the sizes checked in Lean and outside `strict_right`.

`AnalyticClaim` states the strict inequality for $`n\ge4096`$ and $`61\le k\le\binom n2-129`$. This is the part of the analytic proof, in [the middle range](MIDDLE.md), [the high counts](RIGHT.md) and [the low counts](LEFT.md), that the two proved end ranges do not cover. It rests on [the path construction](PATH.md) and [the Fourier estimate](FOURIER.md).

**Lean excerpt**

```lean
def CertificateClaim : Prop :=
  ∀ n, 132 ≤ n → n ≤ 4095 → ∀ k, 2 ≤ k → k + 129 ≤ n.choose 2 →
    count n (k-2) * count n (k+2) < count n k ^ 2

def AnalyticClaim : Prop :=
  ∀ n, 4096 ≤ n → ∀ k, 61 ≤ k → k + 129 ≤ n.choose 2 →
    count n (k-2) * count n (k+2) < count n k ^ 2
```

## Recurrence and degree

`gf n x` is the inversion generating function $`\sum_w x^{\mathrm{inv}(w)}`$ over involutions, in any commutative semiring. `gf_rec` proves [Dukes, Proposition 2.8](https://arxiv.org/pdf/math/0412222#page=6) from the definition:

```math
F_{n+2}(x)=F_{n+1}(x)+\left(\sum_{r=0}^{n}x^{2(n-r)+1}\right)F_n(x).
```

The proof splits on whether the last letter is fixed, with the bijections `fixP` and `swapP`. `count_rec` is the coefficient form. `count_eq_zero` shows that $`a_{n,k}=0`$ for $`k\gt\binom n2`$. `count_top` gives $`a_{n,\binom n2}=1`$, and `count_top_sub_one` gives $`a_{n,\binom n2-1}=0`$ for odd $`n\ge3`$.

## The finite check

For $`n\le131`$ the kernel evaluates a packed-integer form of the recurrence. The row $`n`$ is the natural number $`F_n(2^W)`$, and each coefficient is a base-$`2^W`$ digit. `rowPair_eq` and `digit_row` prove that the checker reads the true values of `count`. `okC_of_scan` turns a successful scan into the inequality and the equality classification at every interior index. The five files `Ranks00To80`, `Ranks81To100`, `Ranks101To115`, `Ranks116To124` and `Ranks125To131` each settle one range of sizes by `decide +kernel`. None uses `native_decide`.

## Not formalized

- The comparisons for $`132\le n\le4095`$ away from the top 128 places, taken as `CertificateClaim`.
- The analytic proof for $`n\ge4096`$ at $`61\le k\le\binom n2-129`$, taken as `AnalyticClaim`. This includes the Fourier estimate, the path construction and the middle-range argument.
- The consequence for finite Coxeter groups in [the landing page](README.md). It also needs the signed-involution theorem and the Hart–Rowley tables.
- The equivalence with Hart–Rowley, Conjecture 6.1(a), beyond the statement of `step_two`. The step-two inequalities are exactly log-concavity of the two parity subsequences.
