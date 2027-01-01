# Erdős–Sárközy–Sós on gaps in Sidon sumsets

**Lean status:** partial. [Lean checks finite transfer bounds for integer labels](FORMALIZATION.md), allowing errors and exceptional triple relations. The asymptotic deductions, modular targets, gap construction and structured subsets remain in the written proofs.

**Partial result on an open problem.**

For a finite integer Sidon set $A$ of size $n$, list its distinct unordered sums $`s_1\lt\cdots\lt s_t`$, including $`2a`$ for each mark $a$. Here $`t=n(n+1)/2`$. [Erdős, Sárközy and Sós, *On Sum Sets of Sidon Sets, I*, Problem 2, p. 345](https://real.mtak.hu/110604/1/1-s2.0-S0022314X84710407-main.pdf#page=17) ask whether the following quantity must tend to infinity as $`n\to\infty`$.

```math
 Q(A)=\frac1t\sum_{i=1}^{t-1}(s_{i+1}-s_i)^2 .
```

The [unrestricted conjecture](https://www.erdosproblems.com/153) remains open. We give a construction controlling the entire distribution of gaps and prove divergence under several structural hypotheses. All gaps are measured on the integer line, including both ends of the sumset.

## A construction for every large size

Write $`N_A(h)`$ for the number of consecutive gaps of length at least $h$. For each sufficiently large $n$ there is **one** integer Sidon set of size $n$ and diameter $`O(n^2)`$ for which

```math
 N_A(h)\asymp n^2/h^2\quad(1\le h\le cn),\qquad
 N_A(h)\ll n^2/h^2\quad(h\ge1)
```

with an absolute $c>0$. Its mean square is comparable to $`\log n`$. For the same sets the average of the gaps raised to the power $r$ stays bounded at every fixed $`0\lt r\lt2`$, and has order $`n^{r-2}`$ at every fixed $r>2$. Three families of marks produce two arithmetic progressions per row of the sumset. Counting when both progressions miss a window gives simultaneous control over all window lengths.

[Distribution theorem](GAP-TAIL.md) · [Proof audit and sources](tail-review.md) · [Integer tests](check_tail.py)

## Restrictions on a possible counterexample

* [Triple relations](TRANSFER.md). Take a positive-density subset of a $k$-element Sidon set in a finite abelian group of order $`k(k-1)+1+o(k^2)`$. If an injective map to the integers gives a Sidon set and preserves equalities of three-term sums, its mean square must diverge. The result allows $`o(n^2)`$ errors in sum values and $`o(n^4)`$ exceptional ordered relations. [Audit](transfer-review.md) · [Tests](check_transfer.py)
* [Structured subsets](EXPONENTIAL-PATTERNS.md). Start with the indicated integer exponential graph restricted to a low-digit interval, allowing sublinearly many omissions. Alternatively, cut a near-perfect cyclic Sidon set into one period. Even after adding arbitrary marks that preserve the Sidon property, the mean square diverges when the new size is at most a constant times the retained size. The quantitative bounds allow some larger extensions as well. [Audit](pattern-review.md) · [Tests](check_patterns.py)

The [same paper's Problem 5](../johnson-nearly-sidon-blocks/README.md) concerns block counts for nearly Sidon sets. Those examples allow repeated sums. Here every unordered sum has exactly one representation.

**Near maximal density and modular cuts.** [Yi Yu, 30 November](https://zenodo.org/records/24699816/files/ext_erdosproblems_153_erdos_153_sc_ext1.pdf#page=1) obtains a lower bound of $`8\log(1/\varepsilon)-C`$ for diameter $`D`$, with $`\varepsilon=n^{-1/2}+\max\{(D+1)/n^2-1,0\}`$. The same paper gives at least $`4\log n-C`$ for every cut of a modular Sidon set of size $`n`$ and modulus at most $`n^2`$. A general diameter bound $`D=O(n^2)`$ need not make $`\varepsilon`$ tend to zero.

**Other families.** Adam Henriksson’s two 3 November drafts warn of possible errors. One reports [logarithmic lower bounds](https://zenodo.org/records/23902595/files/153-quantitative-v1.pdf#page=1) even for positive-density subsets of near-extremal parents. The other reports [mean square](https://zenodo.org/records/23902672/files/turan-sidon-gaps-v1.pdf#page=1) of order $`\sqrt p`$ for the classical Erdős–Turán set of size $p$. See also [Yu’s estimates near maximal density](https://doi.org/10.5281/zenodo.24701351) and the [comparison with Liu, Kapoor and Johnson](transfer-review.md). Our construction controls the whole gap tail for one family of each large size. The question asks for divergence for **every** family.

**Comparison with later bounds.** [Shlok Bendkule’s 11 December preprint, Theorems 3.5 and 3.6](https://aixiv.online/pdf/2612.03871#page=8) reports a lower limit of at least $`78553515076/2804263935>28`$ and an explicit estimate near diameter $`n^2`$. In the notation of the profile argument, for $`n\ge100`$ the latter reads

```math
Q(A)\ge8\log\frac{1}{(\kappa-1)_++6n^{-1/2}}-45,
\qquad \kappa=\frac{\mathop{\mathrm{diam}}(A)}{n^2}.
```

The leading logarithmic coefficient $`8`$ agrees with the one in the [November profile note](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-153-sidon-gaps/PROFILES.md#a-leading-logarithmic-coefficient-near-the-minimal-diameter). We have not replayed Bendkule’s numerical certificate.

**Unrestricted lower bound.** The [Erdős Frontier Atlas draft](https://github.com/techno-optimist/erdos-frontier-atlas/blob/362293db4abfcb2fae1de5ec56234acab7062928/experiments/codex-153-sidon-20261214/README.md) uses the same normalization, including doubles. Its [three-shift argument](https://github.com/techno-optimist/erdos-frontier-atlas/blob/362293db4abfcb2fae1de5ec56234acab7062928/experiments/codex-153-sidon-20261214/triangle.md) reports $`Q(A)\ge 30.062-160n^{-1/4}`$ for every integer Sidon set of size $`n\ge2`$. This tends to a constant. Our divergence results need extra hypotheses.

## Verification and credit

[Reproduction commands](../../docs/verification.md#sidon-sumset-gaps) · [Research history](https://github.com/1337isnot1337/solved-conjectures/blob/7e151056b364e90b2e51eb04faaea5e29559e904/research/erdos-153-sidon-gaps/README.md) · [Tracking issue 783](https://github.com/1337isnot1337/solved-conjectures/issues/783)

OpenAI Codex and Cinna Davis wrote the proofs and finite Python checks in December 2026. No independent mathematical review or external refereeing is claimed.

If you use the written results, please cite OpenAI Codex and Cinna Davis. For the finite integer transfer proof in Lean, please also credit [Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) with Claude Sonnet 5.5 ([#4008](https://github.com/1337isnot1337/solved-conjectures/pull/4008)).
