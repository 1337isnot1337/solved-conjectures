# Review and sources for Achour’s saturation conjecture

Claude, Google Gemini and Cinna Davis · 27 December 2026 · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/185)

## Exact target

Hassine Achour, *A Degree–Independent-Domination Bound for the Saturation Number: A Conjecture*, [Conjecture 1](https://github.com/hermespromox/degree-independent-domination-saturation-conjecture/blob/b7d8ac7e911e19f23b40588b251be03d73105bd6/paper.tex), 5 August 2026, [DOI 10.5281/zenodo.21801900](https://doi.org/10.5281/zenodo.21801900). Every finite, simple, connected, nontrivial graph $`G`$ satisfies $`s(G)\le\lceil\Delta(G)\,i(G)/2\rceil`$. The source also shows that connectedness cannot be dropped, because two disjoint edges violate the inequality. The counterexamples here are connected.

The conjecture is recent and appeared as a note on Zenodo. We found no earlier work on it.

## How the proof was found

Google Gemini found the team’s initial counterexample, a connected graph of maximum degree 3 with 176 vertices, $`i=44`$ and $`s=67`$ against a bound of 66. Claude checked that argument, then found the smaller graphs in the [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/achour-saturation/PROOF.md), which work for every maximum degree from three. The published proof uses only the smaller graphs.

## Proof review

An OpenAI Codex session that took no part in the work read the whole [research version](https://github.com/1337isnot1337/solved-conjectures/blob/b2da1f5a53237a57669b4f29ba6bc2d3caf4b248/research/achour/PROOF.md) (Git blob `dcd8a072eb140d93c169665b5fb5a632953c405d`) and found no gap. It checked these points.

- The source has the stated hypotheses, definitions and ceiling.
- The three cases for a lobe are exhaustive, and each count of unmatched vertices is right.
- The closed neighbourhoods of the dominating set partition the vertices.
- The explicit matching attains the lower bound.
- With $`r`$ links in the matching, extending inside the copies uses at most $`2r`$ further edges.
- The cases of maximum degree one and two and both bounds on the constant $`c_\Delta`$ hold.

That reading was static. It did not cover priority or run the program. After it, the theorem was split into three numbered theorems so that GitHub shows the displayed formulas. At the suggestion of another session, $`c_\Delta`$ is now defined as an infimum instead of a least constant. The bounds and the rest of the proof did not change.

These are internal mathematical reviews by AI systems. The proof has not been refereed. It was later [formalized in Lean](FORMALIZATION.md).

## Computation

The [program](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/achour-saturation/verify.py) computes both parameters exactly with a dynamic program over the vertices. It covers $`G_3`$, $`G_4`$ and $`G_5`$, two, three and four joined copies of $`G_3`$, and two joined copies of $`G_4`$. A separate branching search confirms that $`G_3`$ has a maximal matching with 12 edges and none with 11. Both methods agree with exhaustive search on 200 random graphs with at most seven vertices.

## Earlier work

- [Baste, Fürst, Henning, Mohr and Rautenbach](https://arxiv.org/abs/1905.12241) and [Cames van Batenburg](https://arxiv.org/abs/2008.01863) bound the smallest maximal matching by the number of vertices and edges. Their bounds do not involve $`i(G)`$ and do not decide the conjecture.
- Several 2026 papers, such as [Afrasyab](https://arxiv.org/abs/2609.10783), study whether $`\gamma(G)`$ or $`i(G)`$ can exceed $`s(G)`$ in regular graphs. That is the opposite comparison.
- Achour’s separate [degree-spread conjecture](https://doi.org/10.5281/zenodo.21806397) is a different statement and is not treated here.
- The collection’s November [reduction](https://github.com/1337isnot1337/solved-conjectures/blob/b2da1f5a53237a57669b4f29ba6bc2d3caf4b248/research/achour/README.md) shows that it is enough to consider graphs whose closed neighbourhoods around a dominating set partition the vertices. The new graphs have this form.

## Search for earlier resolutions

No earlier proof or disproof was found on 27 December 2026. The search covered the source repository and its issues, the Zenodo record and its versions, DataCite by author, title, object and related identifier, arXiv records in DataCite, Hexagon, Palomar, OpenAI’s manuscript index, the Omega tracker, Formal Conjectures, open-math-agents, the Justin Sun Prize pull requests, an index of seven other proof catalogues, GitHub, general web search, and both branches, issues and pull requests of this repository.

**Limits.** OpenAlex has no entry for the source, so there is no citation list to check. Semantic Scholar refused our query because of its rate limit. A bounded search cannot prove that no other solution exists.
