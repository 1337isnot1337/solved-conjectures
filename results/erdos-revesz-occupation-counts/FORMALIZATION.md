# Lean formalization of the exact visit counts (partial)

**Status: partial.** Both main theorems of the [written proof](PROOF.md), Theorem 1 and Theorems 2–3, are not formalized, and neither are the results of [BOUNDARY.md](BOUNDARY.md). From [CRITERION.md](CRITERION.md), the variance estimate (1) of §§2–3 is not formalized either. It is the note's own claim. It enters the development only as the explicit hypothesis `CriterionVarianceBound`, and only the divergent half of the block frequency theorem and the two threshold formulas depend on it. No cited published theorem is assumed. Everything else listed below is proved without hypotheses and depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`.

Lean source (namespace `ErdosRevesOccupationCounts`): [root module](../../lean/Conjectures/ErdosRevesOccupationCounts.lean), [Walk](../../lean/Conjectures/ErdosRevesOccupationCounts/Walk.lean), [Crossings](../../lean/Conjectures/ErdosRevesOccupationCounts/Crossings.lean), [Kernels](../../lean/Conjectures/ErdosRevesOccupationCounts/Kernels.lean), [Frequency](../../lean/Conjectures/ErdosRevesOccupationCounts/Frequency.lean), [Model](../../lean/Conjectures/ErdosRevesOccupationCounts/Model.lean), [Criterion](../../lean/Conjectures/ErdosRevesOccupationCounts/Criterion.lean) and [Statements](../../lean/Conjectures/ErdosRevesOccupationCounts/Statements.lean).

## The model

A path is `ω : ℕ → Bool`, and `step (ω i)` is its increment $`\pm1`$. The position is `S ω n` $`=\xi_0+\dots+\xi_{n-1}`$, so $`S_0=0`$. The law `W` is `Measure.infinitePi` of fair coins, so the increments are independent fair signs. Visits are counted at the times $`0,\dots,n`$, as on p. 59 of Erdős and Révész.

* `L ω n x` is $`L_n(x)=\#\{0\le t\le n:S_t=x\}`$.
* `f ω r n` is $`f_r(n)`$, the `Set.ncard` of $`\{x\in\mathbb Z:L_n(x)=r\}`$.
* `c`, `up` and `down` count the crossings of the edge $`\{a,a+1\}`$ in both directions, upwards and downwards. So `down ω n a` is the $`D_a`$ of PROOF §1.
* `B ω n` is the number of edges crossed exactly once.

## Proved without hypotheses

**Walk facts** (`Walk.lean`).

* `readme_example`: along $`0,1,2,1,2`$ we have $`f_1(2)=3`$, $`f_2(2)=0`$, $`f_1(4)=1`$ and $`f_2(4)=2`$.
* `sum_mul_f`: conservation of visits, $`\sum_{r=1}^{n+1} r f_r(n)=n+1`$.
* `L_le`, `f_eq_zero_of_lt` and `f_succ_eq_zero`: $`L_n(x)\le\lfloor n/2\rfloor+1`$. Hence $`f_r(n)=0`$ for $`r\gt n+1`$, and for $`n\ge1`$ no site has $`n+1`$ visits. CRITERION §5 uses the latter.
* `exists_small_level`: for $`R\ge1`$ some $`1\le r\le R`$ has $`f_r(n)R(R+1)\le2(n+1)`$. This is the limit on the size of the cap in REVIEW.md.
* `count_from_one`: if visits are counted at the times $`1,\dots,n`$, the number of sites with $`r`$ visits is $`f_r(n-1)`$ for the restarted walk $`S_{t+1}-S_1`$ (PROOF §11, CRITERION §1).
* `f_congr`: $`f_r(n)`$ depends only on the first $`n`$ signs.

**Crossing identities** (`Crossings.lean`). These are the path-by-path facts behind the discrete Ray–Knight construction of PROOF §1 and §10.

* `two_L_eq`: $`2L_n(a)=c_n(a-1)+c_n(a)+[a=0]+[a=S_n]`$.
* `up_sub_down`: net flow, $`\mathrm{up}_n(a)-D_a=[0\le a\lt S_n]-[S_n\le a\lt 0]`$.
* `sum_c`: $`\sum_a c_n(a)=n`$.
* `c_odd_iff`: an edge is crossed an odd number of times exactly when it lies between $`0`$ and $`S_n`$.
* `B_eq_of_pos`: equation (4) in edge form. If $`S_n=x\gt 0`$, then $`B(n)=\#\{0\le a\lt x:D_a=0\}`$.
* `L_eq_middle`: for $`0\le a\le S_n`$, $`L_n(a)=1+D_a+D_{a-1}`$.
* `L_eq_outer`: for $`a`$ outside the interval between $`0`$ and $`S_n`$, $`L_n(a)=D_{a-1}+D_a`$.
* `L_at_return` and `time_at_return`: at a return to zero, $`L_n(\pm a)=Z^\pm_{a-1}+Z^\pm_a`$ for $`a\ge1`$, and $`L_n(0)=1+Z^+_0+Z^-_0`$. The time is $`n=2\sum_a\mathrm{up}_n(a)`$, twice the total population $`\sum_s(Z^+_s+Z^-_s)`$ (PROOF §10).

**Kernels** (`Kernels.lean`). Here `P` and `Q` are the kernels (3) and (5). Only the kernels as functions are formalized; the statement that the crossing counts form Markov chains with these kernels (PROOF §1) is not.

* `hasSum_P` and `hasSum_Q`: both kernels are stochastic.
* `sum_P_diag` and `sum_Q_diag`: equation (9), each diagonal sum equals $`1/2`$.
* `one_sub_F_iterate`: the iterate formula of BOUNDARY §II, for $`\rho\ge0`$ and $`z\le1`$.

```math
1-F^{\circ s}(z)=\frac{\rho^s(1-z)}{1+(\rho+\dots+\rho^s)(1-z)} .
```

* `g_iterate` and `prod_g_iterate`: equation (6), $`g_t(s)=1-(1-s)/(1+t(1-s))`$ and $`\prod_{b=1}^t g_b(s)=1/(1+t(1-s))`$ for $`s\le1`$.
* `Ppow_zero_right`: the first half of equation (7), $`P^t(j,0)=(t+1)^{-1}(t/(t+1))^j`$. Hence `Ppow_zero_zero` gives $`P^t(0,0)=1/(t+1)`$, and `not_summable_Ppow_zero_zero` proves that the series of return probabilities diverges (recurrence, PROOF §2).
* `Q_mono`: $`Q(i,j)\le Q(i,j+1)`$ for $`j+2\le i`$. This is the ratio argument of §10.
* `trialInterval_nonempty`, `trialInterval_symm` and `trialInterval_card`: the interval $`I_r`$ of §9 is nonempty, closed under $`i\mapsto r-i`$, and satisfies $`|I_r|\ge(h+1)/3`$.
* `bridge_atoms`: the six returning four-step bridges and the atoms at zero and one used in §7.

**Counting and confinement** (`Model.lean`).

* `W_real_eq_count`: an event determined by the first $`n`$ signs has probability equal to the fraction of the $`2^n`$ sign words that realize it. `count_fraction_mono` shows that longer words give the same fraction. This is the identity $`p_j=\mathbb E X_j`$ of CRITERION §1.
* `confinement`: for $`T\ge1`$, $`\mathbb P(|S_t|\lt T\text{ for }0\le t\le n)\ge\cos(\pi/(2T))^n`$ (the confinement bound of PROOF §10; its use there, that no new sites are visited, is not formalized). The proof uses the eigenfunction $`\cos(\pi x/(2T))`$ of the killed walk.

**Block frequency, abstract form** (`Frequency.lean`). Let $`E_j`$ be any measurable events on a probability space, with $`p_j=\mathbb P(E_j)`$, $`A_J=\sum_{j\le J}p_j`$ and $`N_J=\sum_{j\le J}\mathbf 1_{E_j}`$. The theorem `block_frequency` is CRITERION §4.

* If $`\sum_j p_j\lt \infty`$, almost surely only finitely many $`E_j`$ occur.
* If $`\sum_j p_j=\infty`$ and $`\mathop{\mathrm{Var}}N_J\le C(1+A_J)`$ for all $`J`$, then almost surely $`N_J/A_J\to1`$.

**Lean excerpt**

```lean
theorem block_frequency (hE : ∀ j, MeasurableSet (E j)) (C : ℝ)
    (hvar : ∀ J, variance (blockN E J) μ ≤ C * (1 + blockA μ E J)) :
    (Summable (blockP μ E) → ∀ᵐ ω ∂μ, ∀ᶠ j in atTop, ω ∉ E j) ∧
    (¬ Summable (blockP μ E) →
      ∀ᵐ ω ∂μ, Tendsto (fun J => blockN E J ω / blockA μ E J) atTop (𝓝 1))
```

**Blocks** (`Criterion.lean`). The blocks are `block j` $`=[B_j,B_{j+1})`$ with $`B_j=2^{2^j}`$.

* `exists_mem_block` and `block_unique`: the blocks partition the times $`n\ge2`$.
* `frequently_iff_blocks`: a condition holds at infinitely many times exactly when infinitely many blocks contain a time where it holds.
* `IsBlockTest j X` says that $`X`$ is determined by the histograms $`(f_k(n))_k`$ for $`n\in I_j`$. `IsBlockTest.dependsOn` and `blockP_eq_count` show that $`p_j`$ is the word fraction of CRITERION §1.
* `eventually_lt_of_summable`: with convergent series, the count is below the threshold at all late observations.
* `f_localTime_origin_pos`: on every path the target $`r(n)=L_n(0)`$ gives $`f_{r(n)}(n)\ge1`$. So the zero liminf cannot hold on one event for all sequences at once.

## Proved from the unformalized variance estimate

`CriterionVarianceBound` states one constant $`C`$ such that $`\mathop{\mathrm{Var}}N_J\le C(1+A_J)`$ for every choice of block tests. This is the form obtained in CRITERION §3, and the bound $`CA_J`$ of §2 implies it. From it, `block_frequency_theorem` gives the block frequency theorem for every family of block tests. The observation set $`T\subseteq\mathbb N`$ and the targets $`r(n)`$ are arbitrary.

* `limsup_criterion`: almost surely, for every integer $`m`$, $`f_{r(n)}(n)\ge m`$ at infinitely many $`n\in T`$ if and only if $`\sum_j p^{\ge}_j(m)=\infty`$.
* `liminf_criterion`: the same holds for $`f_{r(n)}(n)\le m`$ and $`\sum_j p^{\le}_j(m)`$.

For integer-valued counts these are exactly the displayed formulas for the unscaled limsup and liminf in CRITERION §1. The final evaluation of the liminf as zero is not formalized; it uses (16) and §10 of the proof.

## Not formalized

`Statements.lean` records the following statements as Lean propositions only. Nothing assumes them.

* `Theorem1Comparison`: inequality (1).
* `Theorem1Uniform`: the order bound and (2).
* `Theorem1LimitSet`: the limit set $`[0,1/16]`$, which uses the singleton constant of Feng and Hao.
* `Theorem2` and `Theorem2Frequency`: Theorem 2.
* `Theorem3Bound` and `Theorem3`: (18) and the infinite limsup.
* `BoundaryEndpoint` and `BoundaryZero`: the curves $`g_5`$ and $`g_c`$ with $`c\gt 5`$ from the README and BOUNDARY.md.

Also not formalized:

* the integral test and the selected-interval result of BOUNDARY.md;
* the variance estimate (1) of CRITERION §§2–3, by coupling or by entropy;
* the undecidability remark of CRITERION §5, beyond `f_succ_eq_zero`;
* the estimates (8), (10), (11) and (13)–(17), the second half of (7), and equation (19);
* the distributional Ray–Knight construction of PROOF §1, the identity $`\mathbb E W=1/2`$ of §3, the cutoff argument of §4 and the transfer of §8;
* the positive upper frequency part of Theorem 3 within deterministic subsequences;
* Newman's singleton mean $`\mathbb E f_1(n)=2`$.

The cited results of Major, Feng and Hao, Tóth, Kesten, Csáki, Kabanovich and Newman, and the Hewitt–Savage zero-one law, are used only in those unformalized parts, so none of them appears as a hypothesis.
