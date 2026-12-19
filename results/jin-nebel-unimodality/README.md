# Jin–Nebel’s unimodality conjecture

**Contribution and proof:** [@Krabs-dev](https://github.com/Krabs-dev) (Yassine Smara, [ORCID 0009-0004-2148-2202](https://orcid.org/0009-0004-2148-2202)), 4 December 2026. **Verification:** complete written proof and complete Lean 4 formalization of the conjecture, checked here by strict compilation, the all-owned axiom audit and stock-kernel replay. Not externally refereed.

Let $`{m \brack k}_q`$ be the Gaussian binomial coefficient and $`[j]_q=1+q+\dots+q^{j-1}`$. A polynomial $`\sum_kp_kq^k`$ with nonnegative coefficients is unimodal if $`p_0\le p_1\le\dots\le p_c\ge p_{c+1}\ge\cdots`$ for some index $`c`$.

**Conjecture** ([Jin–Nebel, 2015, §7](https://doi.org/10.1090/proc/12627))**.** Let $`m\ge n\ge1`$.

1. If $`n`$ is odd, $`(1+q^n){m \brack n-1}_q`$ is unimodal.
2. If $`n`$ is even, $`(1+q^n)[j]_q{m \brack n-1}_q`$ is unimodal for every even $`j\ge2`$.

Source: Emma Yu Jin and Markus E. Nebel, *New proofs of two $`q`$-analogues of Koshy’s formula*, Proc. Amer. Math. Soc. 143 (2015), 5027–5042, [DOI 10.1090/proc/12627](https://doi.org/10.1090/proc/12627), Section 7 (“Conjecture”, without a number; the same statement is in the abstract and at the end of the introduction), [arXiv:1309.0949](https://arxiv.org/abs/1309.0949). The source writes “for any even $`j\ne0`$”; with $`[j]_q`$ as above this means even $`j\ge2`$. According to the authors, the conjecture, with their identity (6.3), implies the nonnegativity of Andrews’ $`q`$-Catalan terms $`T_r(n,q)`$ for odd $`n\ge2r+1`$. This implication is the authors’ statement and is not used or reproved here.

**Theorem.** The conjecture holds for all $`m\ge n\ge1`$, in both parts.

The proof writes $`{m \brack n-1}_q`$ as the generating function $`G(a,b)`$ of partitions in an $`a\times b`$ box with $`a\ge b\ge1`$, and reduces the conjecture to the unimodality of $`(1+q^d)(1+q)^\sigma G(a,b)`$ for $`d\in\{b+1,a+1\}`$, where $`\sigma\in\{0,1\}`$ depends on the parities of $`ab`$ and $`d`$. Decomposing the palindromic unimodal polynomial $`G(a,b)`$ into centred intervals $`q^k[s]_q`$, this is equivalent to inequalities $`f_s\le f_{2d-s}`$ between the multiplicities of short intervals and of the reflected longer ones. The inequalities are proved in four regimes:

- heights $`b\le3`$ (all $`a`$) and $`b=4`$, $`a\ge134`$: explicit quasi-polynomial formulas;
- $`5\le b\le10`$ and $`a`$ above an explicit threshold: a quasi-polynomial kernel for the coefficients of $`(1-q)^2G(a,b)`$ and the concavity of a B-spline near its centre;
- $`b\ge11`$ and $`a`$ above an explicit threshold (all $`a\ge b`$ once $`b\ge36`$): Fourier inversion with the product formula for the characteristic function of a random $`b`$-subset, and Gaussian and saddle-point bounds;
- $`4\le b\le35`$ and $`b\le a`$ below the thresholds: an exact finite computation over $`14\,888`$ rectangles with $`a\le1997`$.

## Scope and prior work

- The theorem covers parts (a) and (b) of the conjecture for every $`m\ge n\ge1`$ and every even $`j\ge2`$. The factor $`[j]_q`$ cannot be omitted in (b): $`(1+q^4){5\brack3}_q`$ is not unimodal. The paper asks whether a proof without computer verification exists (Question 8.1); this is not claimed.
- The repository’s research note on the `research` branch ([Jin–Nebel conjecture](https://github.com/1337isnot1337/solved-conjectures/blob/54e5c55eb18f6d13dbf8c5d60b2d18122140770f/research/jin-nebel/README.md), tracked in issue [#82](https://github.com/1337isnot1337/solved-conjectures/issues/82)) writes the odd case as the inequalities $`c_{n+t}\ge c_{n-t}`$ ($`t=2,4,\dots,n-1`$) between multiplicities of centred intervals, reports a finite search without counterexample, and proves none of these inequalities. The paper credits it in its introduction and as reference SC. Lemma 2.5 of the proof is the same reformulation, extended to even $`n`$ and arbitrary shifts. The inequalities themselves are proved independently of that note.
- The strict unimodality of Gaussian binomial coefficients and lower bounds on the differences of consecutive coefficients (Pak–Panova, Dhand, Zanello) do not imply the conjecture, which needs an upper bound on a difference close to the centre.
- We know of no earlier proof, disproof or claimed proof of the conjecture, nor of any infinite family of its cases. The search covered the three works citing the source that are listed by OpenAlex, Semantic Scholar and zbMATH (Zhou–Chu, Chen–Chu, Cigler), arXiv, public code repositories and this repository. The texts of Zhou–Chu and Chen–Chu were not read in full, MathSciNet was not accessible, Google Scholar was not queried directly, and the printed Proceedings text was not read.

## Files and links

| File | Contents |
| --- | --- |
| [Proof](PROOF.md) | Complete Markdown transcription of the paper (Sections 1–8, the constants table, the formalization notes, the declaration of AI use and the references). It is not a summary. |
| [Lean root module](../../lean/Conjectures/JinNebel.lean) | Sixty-four-module development; the statement is in [Statement.lean](../../lean/Conjectures/JinNebel/Statement.lean) and the theorem in [Final.lean](../../lean/Conjectures/JinNebel/Final.lean). |
| [Verification receipt](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d87840/results/jin-nebel-unimodality/verification/receipt.json) · [Audit source](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d87840/results/jin-nebel-unimodality/verification/TargetAudit.lean) | Scoped Lean gate in this repository. |

- Paper: Y. Smara, *Unimodality of $`(1+q^n)`$ times a Gaussian binomial coefficient: a proof of the Jin–Nebel conjecture*, December 4, 2026, [DOI 10.5281/zenodo.24805344](https://doi.org/10.5281/zenodo.24805344).
- Lean development: [github.com/Krabs-dev/jin-nebel-lean](https://github.com/Krabs-dev/jin-nebel-lean) (release v1.0, commit `d23f664`), archived as [DOI 10.5281/zenodo.24805380](https://doi.org/10.5281/zenodo.24805380).
- Tracking issue: [#82](https://github.com/1337isnot1337/solved-conjectures/issues/82).

## Lean verification

The formal statement `JinNebel.Conjecture` in [Statement.lean](../../lean/Conjectures/JinNebel/Statement.lean) defines the Gaussian binomial coefficient `gauss m k : ℕ[X]` by the $`q`$-Pascal rule, $`[j]_q`$ as `qint j`, and unimodality of a polynomial over `ℕ` as the existence of an index $`c`$ with the coefficients weakly increasing up to $`c`$ and weakly decreasing from $`c`$ on. It asserts, for all `m n` with `1 ≤ n ≤ m`, that `(1 + X^n) * gauss m (n-1)` is unimodal when `n` is odd, and that `(1 + X^n) * qint j * gauss m (n-1)` is unimodal for every even `j ≥ 2` when `n` is even. The theorem `JinNebel.main : JinNebel.Conjecture` in [Final.lean](../../lean/Conjectures/JinNebel/Final.lean) proves it.

The finite computations are checked by the Lean kernel (`decide +kernel`) on natural-number literals, whose arithmetic the kernel evaluates with GMP. The soundness of the packed checkers (Kronecker substitution) is a Lean theorem, and no `native_decide`, `Lean.ofReduceBool`, `implemented_by` or `extern` is used. The sweep of the finite range of Section 6 and the bound (3) of Section 4 are checked this way, sharded across independent modules under `CertRun/` and `KernelCert/` so every module stays within the repository's `-M8192` per-module memory cap (peaking at about 7.3 GB). The formal proof follows Sections 2–6 of the paper with the differences listed in Section 7 of [the proof](PROOF.md#7-computer-verification-and-formalisation): for example it proves property (1) only for $`d\in\{b+1,a+1\}`$ at heights $`3`$ and $`4`$ and in the finite range, and it proves Sylvester’s theorem by an $`\mathfrak{sl}_2`$ argument on polynomials instead of on $`\bigwedge^b\mathbb C^{a+b}`$.

The repository copy differs from the archived development only in the module paths (`JinNebel.*` to `Conjectures.JinNebel.*`), narrowing the three monolithic `import Mathlib` headers to targeted Mathlib imports, and sharding the kernel-checked evaluations in `CertRun` and `KernelCert` across independent submodules (with slice-joining lemmas in `KernelBound.lean`) so every module compiles within the repository's `-M8192` memory limit. All theorem statements and mathematical proofs are unchanged, and every file compiles under `-DwarningAsError=true`.

From the repository root, with the pinned Mathlib installed, run:

```sh
python3 scripts/verify_lean_target.py \
  --root Conjectures.JinNebel \
  --require JinNebel.Conjecture \
  --require JinNebel.main \
  --per-module-replay \
  --out "$(mktemp -d)"
```

The [receipt](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d87840/results/jin-nebel-unimodality/verification/receipt.json) records a local run on 8 December 2026 under `leanprover/lean4:v4.35.0` and the pinned Mathlib. All 64 modules (63 proof modules and the root) compiled with `-j1 -DwarningAsError=true`. The all-owned audit covered 2089 declarations, 1797 theorems and 51 private declarations, with the required endpoints `JinNebel.Conjecture` and `JinNebel.main` present. Only `propext`, `Classical.choice` and `Quot.sound` occur, and `native_decide` is not used. The stock `leanchecker` replay of the local import closure passed, one scoped module per process. The receipt does not certify the repository-wide `scripts/verify_lean.sh` gate, which was not run.

## Credit

The paper’s declaration of generative AI use states that the proof was found by autonomous research agents based on OpenAI Codex (GPT-6.2): the argument was found and written up by one agent and checked by a second, independent one. Claude Opus 5.5 was used for the Lean formalization and to assist with the drafting. Claude Fable 5.2 was used for a critical review of the text and of the formalization, for the correction of the text, and for an independent recomputation of the numerical data (the constants and thresholds of Sections 4 and 5 and the finite range of Section 6). No AI tool is listed as an author. If you use this result, please cite [the paper](https://doi.org/10.5281/zenodo.24805344) and credit [@Krabs-dev](https://github.com/Krabs-dev).
