# Borwein–Choi on cyclotomic Littlewood polynomials

[Issue 58](https://github.com/1337isnot1337/solved-conjectures/issues/58) · 11 December 2026 · **Open, with partial progress**

## Question and scope

[Peter Borwein and Kwok-Kwong Stephen Choi, *On Cyclotomic Polynomials with ±1 Coefficients*, Conjecture 4.1, page 13 of the authors' copy](https://www.sfu.ca/~schoia/paper/cyclo1.pdf) ([1999 publication](https://doi.org/10.1080/10586458.1999.10504628)) ask whether every Littlewood polynomial of length $`N`$ whose roots are roots of unity has the form

```math
P(x)=\pm\prod_{j=1}^s G_{p_j}\!\left(\varepsilon_j x^{\prod_{i\lt j}p_i}\right),
\qquad
G_p(x)=1+x+\cdots+x^{p-1}.
```

Here the coefficients are signs from degree zero through $`N-1`$, the $`p_j`$ are primes with product $`N`$ and the $`\varepsilon_j`$ are signs. Repetitions are allowed. The reverse implication follows directly by expanding with mixed-radix digits and taking the roots of the factors.

[The seven-prime proof](seven.md) gives a written argument for **all $`N=4M`$ with $`M`$ a product of seven distinct odd primes**. It imposes no condition on the spacing or size of the primes. Other powers of two and nonsquarefree seven-prime parts are outside this statement. The general conjecture remains open in this work.

## What is used and what changes

The key source is [Kevin Fathi, *Prime Blocks and Additive Divisor Obstructions in Cyclotomic Littlewood Polynomials*](https://doi.org/10.5281/zenodo.24850536), main PDF dated 4 December 2026, deposited 5 December UTC. Its SHA-256 is `b3ab303fe82b159576ce70355edde648eaf33765be6e12f72468873bf5bcfd46`. All Fathi numbers refer to this version.

- Theorem 3.14 covers $`4M`$ through six odd primes with unrestricted exponents. Theorem 9.3 handles seven squarefree primes at every dyadic height under restrictions on the small primes or on prime sizes. Corollary H.34 gives necessary conditions at height two. Proposition H.35 treats the first seven odd primes at this height.
- The proof here takes Fathi's reduction, signed count (H.2) and witness comparison (H.4) as inputs. It uses the three disjoint pairs of H.34 simultaneously to restrict the prime supports needed by the corrections in (H.2). This gives a uniform upper bound of one half of the required count. For example, the statement covers the odd part $`3\cdot5\cdot7\cdot11\cdot13\cdot17\cdot23`$ without relying on a size test. Individual lengths may also be covered by other tests in the preprint.
- This is a Codex-assisted research note for this repository. The proof is conditional on the quoted preprint results as stated. No independent review of the argument or full audit of the preprint has been performed. There is no Lean formalization.

## Arithmetic check

Run `python3 check_seven.py` from this folder. It independently enumerates abstract prime supports using the three required pairs, allowing extra distances and counting overlapping prescriptions. It checks 408 nonempty groups. Its largest ratio bounds for one, two and three exterior primes are respectively $`1/8,27/64,21/80`$. It checks the end of the count. The analytic reduction and the derivation of the prime restrictions are in the proof.

## Bounded prior-resolution check

On 11 December 2026 the initial catalogue and issue check found the existing open issue and no matching published solution or competing active claim. The target was searched under both authors, cyclotomic Littlewood and sign polynomials, Conjecture 4.1, the DOI and [Hong–Cao](https://arxiv.org/abs/1807.11693). The review included the authors' sites, [Akhtari–Choi](https://doi.org/10.1016/j.jnt.2007.02.010), later papers, arXiv, citation records, Crossref and DataCite including Zenodo, figshare and ResearchGate. Checking the version family on Zenodo found the December paper above, which is considerably stronger than the earlier indexed abstract.

Repository and registry searches included the project branches, open and closed issues and PRs, personal proof repositories, Principia Math, Lee Marshall's results, formal-conjectures, mathlib, trureturing, open-math-agents, and public problem and AI-proof indexes. The project, formal and tracker searches included object and author aliases. Some large GitHub trees were truncated, so targeted issue and PR searches supplemented them. OpenAlex was rate-limited and some citation and author endpoints were inaccessible. The bounded search found no proof of the full conjecture or prior statement establishing the entire seven-prime family here. It cannot establish priority or exclude a consequence of other work.
