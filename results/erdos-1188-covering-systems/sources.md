# The question and earlier results

Screened December 11, 2026 for [issue 1461](https://github.com/1337isnot1337/solved-conjectures/issues/1461).

## Exact target

The source for the two limits is [Pedro Martins, *The number of minimal covering systems with distinct moduli*, Question 6.7, p. 26](https://zenodo.org/records/23427851). This is the October 16 version, [DOI 10.5281/zenodo.23427851](https://doi.org/10.5281/zenodo.23427851), checked against the PDF and the version history under [the concept DOI](https://doi.org/10.5281/zenodo.23406126). Its Theorems 1.1 and 1.7 bound the limiting lower and upper values of
```math
\frac{\log F(x)}{x\log x}\quad\text{and}\quad \frac{k(x)}x
```
by $0.0672$ and $1-\log 2$ for the former and $0.2128$ and $1-\log 2$ for the latter. The question asks for both limits and in particular whether the second attains the upper constant and whether the first stays strictly below it. The [November assessment of the paper](https://www.erdosproblemaday.com/submission/8gfcew) also distinguishes this question from the order of growth. The answer in the [proof](proof.md) attains both upper constants.

[The maintained statement of Erdős 1188](https://www.erdosproblems.com/1188) asks for an estimate of $F(x)$. The distinction in [the discussion](https://www.erdosproblems.com/forum/thread/1188) matters. In [Erdős's 1980 survey, printed p. 95](https://www.renyi.hu/~p_erdos/1980-03.pdf#page=7), the distinctness requirement and the subsequent observation about the minimum modulus indicate a packing of systems with mutually disjoint moduli. That is a different question. Nor do we impose the [problem 1189](https://www.erdosproblems.com/1189) condition that no proper subset of the moduli can cover even after all residues are reassigned.

## What is used

Martins's smoothness bound for a minimal system and his observation that one may permute choices within groups are important precedents. His construction splits classes according to successive auxiliary prime residues. In Remark 6.6 he identifies a limitation of the size of the permutations in that construction. Here we impose consistency of a word across many factors of a modulus by small auxiliary congruences. This allows permutation groups of size $x^{1-2/h+o(1)}$ for arbitrarily large fixed $h$.

We give the argument for smoothness explicitly. The analytic inputs are the classical prime number theorem $\pi(t)\sim t/\log t$, the resulting bound on $\sum_{p\le t}\log p$, and Mertens's second theorem for the reciprocal sum over primes. Their applications in the proof only require real $t$ tending to infinity, with the auxiliary parameters fixed. All congruence lifting uses the Chinese remainder theorem for coprime moduli.

## Nearby results checked

- [Balister, Bollobás, Morris, Sahasrabudhe and Tiba](https://arxiv.org/abs/1904.04806) count minimal covering systems by the number of classes. Their count allows repeated moduli and has no such upper cutoff on the moduli. Restricting the family changes the scale.
- [Ulam's April manuscript](https://www.ulam.ai/research/erdos1188.pdf) obtains a lower bound of $(1/2-o(1))x$ for $\log F(x)$ using a frame model. A proposed sharper linear scale there is already excluded by Martins.
- [Star Fleet's solution](https://www.starfleetmath.com/solutions/3ba934e6-6256-435e-bbd1-2a2ddc1ac5a7), the [catalogued Lean statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1188.lean) and the [linked proof](https://github.com/williamjblair/lean-proofs/blob/4f915a323443bfb1709a6805a013812016dca88a/starfleet/erdos-1188/Research/SparseAsymptotic.lean) concern $\log\log F(x)/\log x\to1$. The [aiXiv entry](https://aixiv.online/abs/2609.00359) and [proof claims](https://www.erdosproblems.com/forum/thread/1188/proof-claims) cover that scale. [Justin Sun Prize submission 5637](https://github.com/TheJustinSunPrize/awards/pull/5637) claims to formalize the order $x\log x$ for $\log F(x)$. [open-math-agents 80679](https://github.com/lefttosolve2/open-math-agents/pull/80679) explicitly limits its scope to recorded bounds. These are comparisons of statements. We have not independently rebuilt the external Lean projects.
- [Klein, Koukoulopoulos and Lemieux](https://arxiv.org/abs/2212.01299) bound the $`j`$th smallest modulus, a different extremal parameter. Results on exact coverings, odd coverings, the minimum modulus, fixed period or irreducibility of a set of moduli also do not yield the lower bounds here.

## Search coverage and limits

- Searched for variations of Erdős 1188, Erdos1188, Pedro Martins, the title and record identifiers, Question 6.7, counts of minimal distinct covering systems, maximum size with bounded moduli, the smooth upper constant and limits for $F(x)$ and $k(x)$. Checked [DataCite](https://api.datacite.org/dois/10.5281/zenodo.23427851) including Zenodo, figshare, ResearchGate and Valency queries, arXiv, aiXiv, Hexagon, Palomar, Star Fleet, AI Proof Watch, Erdős Problem a Day and the problem thread. The concept record lists versions 23406127 and 23427851. The latest endpoint returned the latter. DataCite and [OpenAlex W7222246176](https://openalex.org/W7222246176) reported zero citations. The separate OpenAlex citing-works endpoint hit quota and Semantic Scholar did not resolve the DOI. These records cannot exclude unindexed manuscripts.
- GitHub repository, issue and PR searches included Formal Conjectures, open-math-agents, the Justin Sun Prize, personal repositories and Omega. Compared the source discussion in [MATH-PROGRAMME 2725](https://github.com/grandchallenge/MATH-PROGRAMME/pull/2725). Checked Principia's Lean problem files and solution texts at `a1b337195`, the Omega development and research indexes, the OpenAI manuscript index, Mathlib, Lee Marshall's result and release indexes, Math Discoveries, graph-theory-AI, 10m-u and count-ex-machina. Some tree and search results are capped, and a filename search can miss an embedded result. MathDB's public search and the direct Wikipedia request returned access errors. Social-media and author searches were limited to publicly indexed results.
- The prepublication comparison of main at `68cd93d75` and research at `1ad9e6933` found the separate Erdős–Selfridge work on odd moduli and this research package. Fresh open and closed issue and PR searches found no other claim to these constants. I found no earlier resolution of these two limits in the material checked.

The new construction, written proof and finite check were developed with Codex for Cinna Davis's collection. The earlier bounds and problem formulations retain the authorship above.
