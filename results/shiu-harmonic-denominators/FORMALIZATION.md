# Lean formalization of the multiplicative-gap theorem

The module `ShiuHarmonicDenominators` formalizes the [written proof](PROOF.md). It uses Mathlib's `harmonic n` for $H_n$ and `Rat.den` for its reduced denominator. The least common multiple $L_n=\mathop{\mathrm{lcm}}(1,\ldots,n)$ is `lcmUpTo n := (Finset.Icc 1 n).lcm id`. The proof has one hypothesis, `EmsalemHyperplaneBound`, a published transcendence theorem that is not in Mathlib. Everything else is proved, including Kronecker's approximation theorem. The axiom check shows only `propext`, `Classical.choice` and `Quot.sound`.

[Lean source](../../lean/Conjectures/ShiuHarmonicDenominators.lean)

## Main theorems

**Lean excerpt**

```lean
theorem harmonic_den_gap (hE : EmsalemHyperplaneBound) (A : ℝ) (X : ℝ) :
    ∃ x : ℝ, X ≤ x ∧ ∀ n : ℕ, x ≤ n → (n : ℝ) ≤ A * x → (harmonic n).den < lcmUpTo n

theorem not_shiuConjecture (hE : EmsalemHyperplaneBound) : ¬ ShiuConjecture

theorem not_shiuConjectureEventually (hE : EmsalemHyperplaneBound) :
    ¬ ShiuConjectureEventually
```

In words: for every real $A$ (the interesting case is $A>1$) and every bound $X$, some $x\ge X$ has $d_n\lt L_n$ for every integer $n\in[x,Ax]$. `ShiuConjecture` says that positive constants $c,C$ satisfy $cx/\log x\le G(x)\le Cx/\log x$ for all real $x>1$. Shiu states the bounds with strict inequalities; the non-strict form is weaker, so refuting it also refutes the strict form. `ShiuConjectureEventually` asks for this only when $x\ge X_0$. Here $G(x)$ is `fullDenCount x`, the number of integers $1\le n\le\lfloor x\rfloor$ with `(harmonic n).den = lcmUpTo n`. Both forms are refuted. The proof does not say which bound fails.

The gap theorem in the proof's own form is `gap_theorem`. For every integer $K\ge3$ and every $X$, it gives a real $R\ge X$ with $R>0$ such that $d_n\lt L_n$ for every integer $n$ with $2R\le n\le KR$.

## The hypothesis

**Lean excerpt**

```lean
def EmsalemHyperplaneBound : Prop :=
  ∀ (d : ℕ) (α : Fin d → ℝ), (∀ q : Fin d → ℚ, ∑ i, α i * (q i : ℝ) = 0 → q = 0) →
    ∀ (ι : Type) [Fintype ι] (v : ι → Fin d → ℝ), (∀ k i, v k i ∈ logSpan) →
      (∀ k, ∑ i, α i * v k i = 0) → LinearIndependent ℚ v → Fintype.card ι ≤ d * (d - 1)
```

Here `logSpan` is the $\mathbb Q$-span of $\log p$ over the primes $p$. Its elements are logarithms of algebraic numbers. Emsalem's theorem, stated on [page 13-2 of Waldschmidt's notes](https://webusers.imj-prg.fr/~michel.waldschmidt/articles/pdf/LIL.pdf#page=110), covers every complex hyperplane $V\subset\mathbb C^d$ with $V\cap\mathbb Q^d=0$. It bounds the $\mathbb Q$-dimension of $V\cap\mathcal L^d$ by $d(d-1)$. The Lean statement is the special case in which $V$ has a real normal vector $\alpha$ and the vectors are real with coordinates in `logSpan`. The rationality condition on $\alpha$ is exactly $V\cap\mathbb Q^d=0$, and it forces $\alpha\ne0$ when $d\ge1$.

## What is proved

- `den_lt_lcmUpTo_of_witness` is the prime-witness lemma. Suppose $p$ is prime, $m\ge1$, $k\ge1$, $H_k\in p\mathbb Z_{(p)}$ and $kp^m\le n\lt(k+1)p^m$. Then `(harmonic n).den < lcmUpTo n`. The supporting lemmas show that $p^mH_n$ is $H_k$ plus terms in $p\mathbb Z_{(p)}$ and that $d_n$ divides $L_n$. They also show that $p\mid u_k$ for some prime $p$ when $k\ge2$ (`exists_pdiv_harmonic`) and that $H_{s-1}\in s\mathbb Z_{(s)}$ for every odd prime $s$ (`pdiv_harmonic_pred`).
- `kronecker` proves `KroneckerContinuous`: given $\mathbb Q$-linearly independent reals $\omega_i$, any targets $\theta_i$, $\varepsilon>0$ and $T$, some $t\ge T$ puts every $t\omega_i-\theta_i$ within $\varepsilon$ of an integer. The proof is Bohr's mean-value argument. It averages $\lvert 1+\sum_i e(t\omega_i-\theta_i)\rvert^{2k}$ over an arithmetic progression of times and applies the Cauchy–Schwarz inequality to the letter counts of words.
- `fresh_of_emsalem` derives the proof's fresh-frequency lemma from the hypothesis: each finite-dimensional rational subspace of $\mathbb R$ contains $1/\log p$ for only finitely many primes $p$. It follows the written argument, including the affine differences $x_p-x_{p_0}$ and the rational independence of logarithms of distinct primes (`log_primes_indep`, proved from unique factorization).
- `gap_of_kronecker_fresh` is the covering argument. The interiors of the cells $[k,k+1]$ use primes dividing the numerators of $H_k$ through an integral basis of their reciprocal logarithms. The boundaries use fresh odd primes $s_j$ placed with $w_j=s_j-1/2$. The explicit tolerances are $\eta=1/(8\sum_j s_j)$ and $\delta=\eta/(2K)$. `cover`, `interior_approx` and `boundary_approx` carry out the real-number estimates.
- `harmonic_den_gap` takes $K=\max(3,\lceil 2A\rceil)$ and $x=2R$. `fullDenCount_eq_of_gap` shows $G(KR)=G(2R)$, and the comparison of logarithms gives $cK\lt4C$ when $R>K+1$ (already from the non-strict bounds), which contradicts the choice of $K$.

## Not covered

Emsalem's theorem is a hypothesis, not a proof. This is the only unformalized mathematical input. The finite check `check_example.py` is not reproduced in Lean, and the open question whether $G(x)$ is unbounded is not addressed.

## Checks

The module compiles with `lake env lean -DwarningAsError=true Conjectures/ShiuHarmonicDenominators.lean` and with `lake build Conjectures.ShiuHarmonicDenominators` under the repository lakefile. It uses Lean 4.35.0 and Mathlib v4.35.0. It contains no `sorry`, custom axiom or `native_decide`. `#print axioms` gives `[propext, Classical.choice, Quot.sound]` for `kronecker`, `fresh_of_emsalem`, `gap_theorem`, `harmonic_den_gap`, `not_shiuConjecture` and `not_shiuConjectureEventually`.
