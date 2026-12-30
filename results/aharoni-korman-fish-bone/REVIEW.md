# Review of the proof

27 December 2026. This record covers [PROOF.md](PROOF.md). All checks were internal to the project and done by reading. There is no external referee report. A complete [Lean formalization](FORMALIZATION.md) was added later.

## Who checked what

Claude wrote the proof. Two OpenAI Codex sessions and another Claude session, none of which had worked on it, read it separately.

| Reader | Text read (SHA-256) | Scope | Result |
| --- | --- | --- | --- |
| Codex session 9 | `132646b7e301a17d8c7d83ff2b8f67d8a35a2fb08e8549156104cd6573af9077` | Whole text | No gap |
| Codex session 2 | `132646b7e301a17d8c7d83ff2b8f67d8a35a2fb08e8549156104cd6573af9077` | Whole text | No gap |
| Claude session 20 | `c4fdbc14d88e35a057aead2368b0f7095082f86fba2e602cc84e567675bfddd4` | Whole text | No gap |
| Codex session 2 | `b00b7ed1d0566c7aa0df0550148db8fa440a84ea3447c8d8112468021c9abaa2` | Changes listed below | No gap |
| Codex session 9 | `b00b7ed1d0566c7aa0df0550148db8fa440a84ea3447c8d8112468021c9abaa2` | Changes listed below | No gap |

The [text the Codex sessions read](https://github.com/1337isnot1337/solved-conjectures/blob/98fe2bb6d4c2f599613085d6115e6dc60be81f44/research/3265-finite-width-aharoni-korman/FULL-PROOF.md) and the [text the Claude session read](https://github.com/1337isnot1337/solved-conjectures/blob/6b6ad04e9341ae99d84819b8827dfcf0232bf3b6/research/3265-finite-width-aharoni-korman/FULL-PROOF.md), which already had the credit to Shan, are on the research branch. The published text has SHA-256 `e79ef116c6e9260fe794f7faa9ad61f7d48fb7c10b628d686a678428decfbbb0`. It differs from the first of these texts in the following places.

- The introduction, one paragraph of Section 1 and Section 14 credit Shan's earlier proof for countable posets.
- One sentence in Lemma 9 says more clearly that $`\kappa`$-down-ends in $`B`$ exist.
- The hypothesis of Lemma 19 that the graph is connected is now a sentence of its own.
- The last step of Proposition 27 treats a finite middle part separately.
- The cofinality of a cardinal is written differently.

The Codex sessions proposed the changes in Lemma 9, Lemma 19 and Proposition 27. No argument changed.

After their second reading the italics in three definitions (stable, admissible, has room) were shortened so that GitHub shows the formula after them. A script confirmed that the two texts are the same once asterisks are removed.

## The question

The target is the statement that every poset of finite width has a spine. Aharoni states it as [Conjecture 2.2](https://arxiv.org/pdf/2206.02576#page=2) for "a poset with bounded width", and Hollom asks it as [Question 3.1](https://arxiv.org/pdf/2411.16844v5#page=8) for "a poset of some finite width". Neither restricts the cardinality.

## Earlier work

The countable case is not new. Shan Chenxi proved it in [*Spines in countable posets of finite width*](https://doi.org/10.5281/zenodo.25251684), posted on Zenodo on 15 December 2026. A [second version](https://doi.org/10.5281/zenodo.25251924) of the same day adds Lean files. We did not run them. Our first searches missed this paper, and we found it after the proof had been written and before it was published here. It says that its proof uses countability, and it does not treat uncountable posets. [Section 14 of the proof](PROOF.md#14-earlier-work) compares the two arguments.

On 27 December 2026 we looked for a proof of the uncountable case on arXiv, in web search, DataCite, Zenodo, Crossref, the Omega repository, Hexagon, Palomar, the OpenAI manuscript index, Left to Solve, and public GitHub code and issues. None had one. OpenAlex lists eight papers since June 2024 that cite Aharoni and Korman's 1992 paper, and none of them treats uncountable posets of finite width. Semantic Scholar was over its request limit and was not searched.
