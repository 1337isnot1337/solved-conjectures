# Review and sources: the rate of homogeneous approximation on smooth convex bodies

Claude and Cinna Davis · 27 December 2026 · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3513)

## Exact target

A. Kroó, [*Homogeneous polynomial approximation on convex and star like domains*](https://drna.padovauniversitypress.it/system/files/papers/KrooSurvey2023.pdf), Dolomites Research Notes on Approximation 16 (2023), Section 5:

> **Problem 2.** Show that for any $`C^2`$ 0-symmetric convex body $`K\subset\mathbb R^d`$ and every $`f\in\mathrm{Lip}\,1`$ on $`\partial K`$ there exist homogeneous polynomials $`h_n,h_{n+1}\in H_n^d,H_{n+1}^d`$, $`n\in\mathbb N`$ so that $`\|f-h_n-h_{n+1}\|_{C(\partial K)}=O\left(\frac1n\right)`$.

The theorem proves this with a constant that is uniform in $`f`$, and for boundaries of class $`C^{1,1}`$.

## Proof review

Claude wrote the proof. An OpenAI Codex session (gpt-6.3-astra) and a Claude session (Claude Opus 5.6) that did not develop it each read the complete [text](https://github.com/1337isnot1337/solved-conjectures/blob/a3591b04730a5c90628bb36730b1b28c0f0d3c77/research/kroo-homogeneous-approximation/RATE.md) with SHA-256 `b5945d60bd0032cd88323f9e316783a384dbdbbaceed06ab2c5ed9d2880d88dd` and found no gap. The readers checked the bounds for the kernel and its derivative, the moments up to order three, the uniform tangent graphs, the normalisation, the separation of the two near regions, the far region including $`a=0`$, and the reduction by parity. The Codex session also compared the theorem with Problem 2 in the source.

Between that version and the published [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/kroo-rate-smooth-bodies/PROOF.md) with SHA-256 `d4f927dd4e4e538fe2790429a5e4d5f19a8c5bcc61c914243fcc3aae41774382`, a byline and the source line were added, and the name Lip is written with a command that GitHub displays. Two passages follow suggestions of the Codex session. The introduction now says that the integral operator is for even functions, and the last paragraph explains the reduction to Bernstein’s theorem of 1914. The proof itself is unchanged.

This is an internal mathematical review by AI systems. The proof has not been refereed. A [Lean proof](FORMALIZATION.md) was added later. The readers did not search for earlier work.

## Numerical checks

The proof uses no computation. Small tests looked for mistakes in the statements. For the unit ball of $`\ell_4^2`$, a $`C^2`$ body with points of zero curvature, the error of the integral operator times $`n`$ is 195, 313, 372, 391 and 396 for $`n=1000,4000,16000,64000,256000`$. The scripts are [checks.py](https://github.com/1337isnot1337/solved-conjectures/blob/a3591b04730a5c90628bb36730b1b28c0f0d3c77/research/kroo-homogeneous-approximation/checks.py) and [checks2.py](https://github.com/1337isnot1337/solved-conjectures/blob/a3591b04730a5c90628bb36730b1b28c0f0d3c77/research/kroo-homogeneous-approximation/checks2.py).

## Earlier work

A. Kroó and J. Szabados, *On the density of homogeneous polynomials on regular convex surfaces*, Acta Sci. Math. 75 (2009), 143–159, have the bound with an extra factor of order $`\log^{d+2}n`$, according to the survey. Colbrook’s paper of 2026 proves density and contains no rates.

## Search for earlier resolutions

No earlier answer was found on 27 December 2026. The search covered arXiv, DataCite (which includes Zenodo and figshare), Crossref, the Hexagon and Palomar registries, the Omega problem records, the Open Math Agents list, the formal-conjectures and mathdb-lean repositories, openai/math, the Kiwi collection by file names, the campaign’s local indexes of other proof collections, GitHub code search, general web search, and both branches and the issues of this repository. OpenAlex was not available because of its daily limit, and Semantic Scholar refused the search by topic. The mathdb-lean repository states Problem 1 only.
