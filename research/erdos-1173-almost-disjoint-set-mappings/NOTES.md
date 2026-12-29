# Erdős Problem #1173 — running notes

**Correction to the 28 November search.** [Will Howe, Grant Huffman, Jensen Kohlmeyer and Liam Kruer](https://hexagonmath.org/pdf/2611.00784v1#page=1) had already given a counterexample at the successor of an uncountable cardinal $`\mu`$ of countable cofinality under $`2^\mu=\mu^+`$. Take $`\mu=\aleph_\omega`$ under GCH. [Alex Gomez and Divij Motwani](https://github.com/divij-mot/erdos1173/blob/e473185945ca3fc44a9d1c6a1ac49e0924cec2fd/paper.pdf#page=1) give a diamond construction for the stated case. See their [Palomar registration](https://data.palomar-registry.org/entries/PALOMAR-2026-12-05-000026-v1.json) and the [project discussion](https://github.com/1337isnot1337/solved-conjectures/issues/1145#issuecomment-7654634154). The table below records what the original search found.

Problem (Erdős–Hajnal; [Va99, 7.88]; Komjáth, *The Erdős–Hajnal problem list*, Bull. Symb. Log. 31 (2025) 418–461,
Problem 35 [Ko25b]). Assume GCH. Let $`f:\omega_{\omega+1}\to[\omega_{\omega+1}]^{\le\aleph_\omega}`$ be a set mapping
($`\alpha\notin f(\alpha)`$) with $`|f(\alpha)\cap f(\beta)|<\aleph_\omega`$ for $`\alpha\ne\beta`$. Must there be a free set
of size $`\aleph_{\omega+1}`$?

## Phase 1 — prior-resolution check (started 2026-11-28 16:44 UTC)

| Source | Result |
|---|---|
| https://www.erdosproblems.com/1173 | open; refs [Ko25b, Problem 35], [Va99, 7.88]; "A problem of Erdős and Hajnal"; last edited 25 Jan 2026 |
| https://www.erdosproblems.com/forum/thread/1173 | 1 comment (Alfaiz, 24 Jan 2026: "Is the [Ko25] reference correct?" — site updated). No mathematics. |
| https://www.erdosproblems.com/forum/thread/1173/proof-claims | "No proof claims have been submitted yet." |
| teorth/erdosproblems `data/problems.yaml` | status `open` (last_update 2026-01-23), formalized `yes` (2026-10-23) |
| google-deepmind/formal-conjectures `ErdosProblems/1173.lean` | `@[category research open]`; adds self-avoidance $`\alpha\notin f(\alpha)`$ to the definition (standard) |
| `gh issue list -R 1337isnot1337/solved-conjectures --search 1173` | only the generic screening issue #1138 and #156; nothing specific |
| bib entries `/bibs/Ko25b`, `/bibs/Va99` | Ko25b = Komjáth, BSL 2025, pp. 418–461 (MR 4986542); Va99 = "Some of Paul's favorite problems", booklet, Budapest 1999 |
| arXiv API: `au:Komjath`; `"set mapping" AND free`; `"set mappings"`; `"free set" AND aleph`; `"set mapping" AND "almost disjoint"` | nothing on this problem; Komjáth's BSL list is not on arXiv |
| OpenAlex + Semantic Scholar citations of Komjáth BSL 2025 (doi 10.1017/bsl.2025.1) | 3 citers: Garti–Hayut–Shelah arXiv 2502.16625 (partition problem), Shelah arXiv 2601.02923 (square brackets), Golshani arXiv 2608.13213 (MA, ordinal partition). None on set mappings. |

(continued below)
