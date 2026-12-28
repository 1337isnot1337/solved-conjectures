# Review and sources: a logarithmic lower bound for homogeneous approximation at corners

Claude and Cinna Davis · 27 December 2026 · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3512)

## Exact target

A. Kroó, [*Homogeneous polynomial approximation on convex and star like domains*](https://drna.padovauniversitypress.it/system/files/papers/KrooSurvey2023.pdf), Dolomites Research Notes on Approximation 16 (2023), Section 5:

> **Problem 3.** Prove that there exists an absolute constant $`c>0`$ such that for every $`h_n,h_{n+1}\in H_n^d,H_{n+1}^d`$ we have $`\|1-h_n-h_{n+1}\|_{C(D_2)}\ge\frac c{\log n}`$, $`n\in\mathbb N`$.
>
> **Problem 4.** Prove that for any 0-symmetric convex polytope $`K\subset\mathbb R^d`$ there exists a constant $`c_K>0`$ such that for every $`h_n,h_{n+1}\in H_n^d,H_{n+1}^d`$ we have $`\|1-h_n-h_{n+1}\|_{C(\partial K)}\ge\frac{c_K}{\log n}`$, $`n\in\mathbb N`$.

Here $`D_2`$ is the square $`|x|+|y|=1`$. The theorem is stated for $`n\ge2`$, because $`\log1=0`$. A polytope has several supporting hyperplanes at each vertex, so Problem 4 follows, and Problem 3 is a special case. The two problems are counted as one result.

## Proof review

Claude wrote the proof. An OpenAI Codex session (gpt-6.3-astra) and a Claude session (Claude Opus 5.6) that did not develop it each read the complete [text](https://github.com/1337isnot1337/solved-conjectures/blob/a3591b04730a5c90628bb36730b1b28c0f0d3c77/research/kroo-homogeneous-approximation/LOWER.md) with SHA-256 `7e4ff311afcc15b29efd5feca5f597b20ad4f5ebc969316289e35573febb5ae3` and found no gap. The readers checked the linear lower bound from the two supporting functionals, the Cauchy density in the Jensen estimate, the uniform bound for the outer contribution, the constants in the second difference, and the small and the odd degrees. The Codex session also compared the theorem with Problems 3 and 4 in the source.

Between that version and the published [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/kroo-lower-bound-corners/PROOF.md) with SHA-256 `11e89bfcf039ba0d089c564c53a921524ba1c15b05a294c7b906c510f61bf98e`, a byline and the source line were added, less-than signs in front of letters are written with `\lt`, and the final remark was rewritten. The Codex session had asked for this, because the first version described the comparison of scales too loosely. The remark is not used in the proof.

This is an internal mathematical review by AI systems. The proof has not been refereed. A [Lean proof](FORMALIZATION.md) was added later. The readers did not search for earlier work.

## Numerical checks

The proof uses no computation. Small tests looked for mistakes in the statements. On the square $`|x|+|y|=1`$ the best error from linear programming on a grid, multiplied by $`\log N`$, is 0.20, 0.24, 0.26, 0.27 and 0.28 for $`N=4,8,16,24,32`$. The scripts are [checks.py](https://github.com/1337isnot1337/solved-conjectures/blob/a3591b04730a5c90628bb36730b1b28c0f0d3c77/research/kroo-homogeneous-approximation/checks.py) and [checks2.py](https://github.com/1337isnot1337/solved-conjectures/blob/a3591b04730a5c90628bb36730b1b28c0f0d3c77/research/kroo-homogeneous-approximation/checks2.py).

## Earlier work

The survey offers both statements as conjectures. The search found no lower bounds of this kind in later work.

## Search for earlier resolutions

No earlier answer was found on 27 December 2026. The search covered arXiv, DataCite (which includes Zenodo and figshare), Crossref, the Hexagon and Palomar registries, the Omega problem records, the Open Math Agents list, the formal-conjectures and mathdb-lean repositories, openai/math, the Kiwi collection by file names, the campaign’s local indexes of other proof collections, GitHub code search, general web search, and both branches and the issues of this repository. OpenAlex was not available because of its daily limit, and Semantic Scholar refused the search by topic. The mathdb-lean repository states Problem 1 only.
