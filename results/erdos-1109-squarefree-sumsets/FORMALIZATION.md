# Lean formalization of the squarefree-sumset bounds

The module `Erdos1109SquarefreeSumsets` formalizes the two assertions of the [written proof](slicing.md). Let $A\subseteq[1,N]$ be a set of naturals such that $a+b$ is squarefree for all $a,b\in A$, doubles included, and put $m=\lvert A\rvert$.

1. `Erdos1109SquarefreeSumsets.energy_bound` proves that, for all sufficiently large $N$, the additive energy satisfies $E(A)\le m^{3-c/\log\log N}$ for an absolute constant $c>0$. The proof is unconditional.
2. `Erdos1109SquarefreeSumsets.size_bound_of_supEstimate_of_yuLemma4` proves $m\le N^{11/15-c'/\log\log N}$ for all sufficiently large $N$ and an absolute constant $c'>0$. It assumes two explicitly stated external estimates, which are not proved in Lean: `SupEstimate`, a classical analytic estimate (Sobolev–Gallagher sup bound with Bernstein's inequality), and `YuLemma4`, an external preprint estimate (Yu, Lemma 4, 11 December Zenodo version; unrefereed, and the 12 December revision was not compared). `YuLemma4` has been checked only against the quotation in [slicing.md](slicing.md); whether Yu's lemma holds without a dyadic cutoff, as item 4 of [slicing-audit.md](slicing-audit.md) asserts, rests on that written source check, not on Lean.

Both final theorems depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Main statements

**Lean excerpt**

```lean
def additiveEnergy (A : Finset ℕ) : ℕ :=
  ((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2) |>.card

theorem energy_bound :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N →
      (∀ a ∈ A, ∀ b ∈ A, Squarefree (a + b)) →
        (additiveEnergy A : ℝ) ≤ (A.card : ℝ) ^ (3 - c / Real.log (Real.log N))

theorem size_bound_of_supEstimate_of_yuLemma4 (hS : SupEstimate) (hY : YuLemma4) :
    ∃ c' : ℝ, 0 < c' ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N →
      (∀ a ∈ A, ∀ b ∈ A, Squarefree (a + b)) →
        (A.card : ℝ) ≤ (N : ℝ) ^ (11 / 15 - c' / Real.log (Real.log N))
```

`additiveEnergy A` counts ordered quadruples $(a,b,c,d)\in A^4$ with $a+b=c+d$. The lemma `additiveEnergy_eq_addEnergy` proves that it equals Mathlib's `A.addEnergy A`. The proof takes $c=\eta/16$ with $\eta=1/20000$ and $N_0=\lceil e^{2^{24}}\rceil$; the size bound takes $c'=11\eta/7680$.

## Hypotheses for the size bound

`SupEstimate` is the Sobolev–Gallagher estimate used for display (2) of the written proof. It says that there is a constant $C_1$ such that, for every $N\ge1$, every trigonometric polynomial $T(t)=\sum_{k\le 2N}c_k e(kt)$ and every choice of points $t_j\in[j/N,(j+1)/N]$ for $0\le j\lt N$,

```math
\sum_{j\lt N}\lvert T(t_j)\rvert^2\le C_1 N\sum_{k\le 2N}\lvert c_k\rvert^2 .
```

It follows from the pointwise bound for a squared supremum, Parseval and Bernstein's inequality, with $C_1=1+8\pi$; none of these analytic facts is formalized here.

`YuLemma4` is the four-fraction count of [Yu's Lemma 4](https://doi.org/10.5281/zenodo.25101048), 11 December version, in the form quoted in the written proof. `sampleSet X` is the set of pairs $(p,a)$ with $p$ prime, $3\le p\le X$ and $1\le a\lt p^2$, representing the point $a/p^2$. Distinct pairs give distinct points. `minor P R` is $p^2 a'-p'^2 a$ for $P=(p,a)$ and $R=(p',a')$. `yuQuadruples X Y` contains the 4-tuples of sample points on distinct prime bases with `minor` in the range $(0,Y]$ for every pair $i\lt j$; positivity of the minors is the increasing order. The hypothesis states that there are constants $C_0,K$ such that this set has at most $KY^4(\log 2X)^{C_0}$ elements whenever $X\ge2$ and $X^{1/8}\le Y\le X^{1/2}$.

No prime-counting hypothesis is needed: the lower bounds for primes up to $X$ are derived from Mathlib's Chebyshev bound `Chebyshev.theta_ge`.

## What is proved

- `stability`: the stability inequality on $\mathbb Z/p^2\mathbb Z$. For a probability measure $\mu$ whose support has at most half the elements and whose mass on each residue class mod $p$ is at most $3/4$, the sum of $(\mu_a\mu_b\mu_c\mu_d)^{3/4}$ over $a+b=c+d$ is at most $1-\eta$.
- `energy_le_aux`: the adaptive-prime induction. If $2\le Q$, $50\log N\le\theta(Q)$, $\delta>0$ and $8\delta\log Q\le\eta$, then every subset $U$ of $A$ has energy at most $\lvert U\rvert^{3-\delta}$. It uses the fibre decomposition of the energy by residues mod $p^2$, Hölder interpolation and a logarithmically weighted choice of a good prime.
- `energy_params` and `energy_bound`: the choice $Q=\lceil 100\log N\rceil$ and $\delta=\eta/(8\log Q)$, and the conversion to the stated form.
- `sample_sum_prime`, `dichotomy`, `size_given_energy` and `size_bound_of_supEstimate_of_yuLemma4`: Parseval at the points $k/p^2$ together with the half-support condition, the slicing of $[0,1)$ into $N$ intervals, the count of crowded intervals by `YuLemma4`, the Hölder step and the optimization at $X=N^{(4+\beta)/(15+\beta)}$ with the energy exponent from `energy_bound`.

## Differences from the written proof

- The constants are explicit and far from optimal.
- An interval counts as crowded when it contains at least 12 sample points, rather than 4. This changes only constants.
- The supremum $L_I$ is replaced by the maximum of $\lvert S\rvert^2$ over the sample points in $I$, which suffices because `SupEstimate` holds for any choice of one point per interval.

## Coverage

The energy bound is fully formalized. The size bound is formalized conditionally: the Lean proof is complete relative to `SupEstimate` and `YuLemma4`, which remain explicit hypotheses. Proving `SupEstimate` in Lean would remove one hypothesis; `YuLemma4` is an external preprint result. This page records a kernel check only; it is not an independent mathematical review of the written proof.

## Checks

Build the module with `lake build Conjectures.Erdos1109SquarefreeSumsets` from the `lean` directory. The file ends with `#print axioms` for both final theorems, which report `[propext, Classical.choice, Quot.sound]`.

[Lean source](../../lean/Conjectures/Erdos1109SquarefreeSumsets.lean)

Integration is still pending. The module is not yet imported by `lean/Conjectures.lean`, and `docs/lean-status.md`, `docs/lean-status-written.md`, the result's landing page, `CONTENTS.md` and the README Results emoji have not been updated. These must be updated before publication. Compilation was run in the local session environment because no homelab host was attached.
