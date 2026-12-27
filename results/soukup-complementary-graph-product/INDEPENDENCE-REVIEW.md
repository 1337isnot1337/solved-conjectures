# Review of the independence proof

27 December 2026. This record covers [INDEPENDENCE.md](INDEPENDENCE.md). All checks were internal to the project and done by reading. There is no external referee report and no Lean verification.

## Who checked what

Claude wrote the proof. Two OpenAI Codex sessions and another Claude session, none of which had worked on it, then read it separately.

| Reader | Text read (SHA-256) | Scope | Result |
| --- | --- | --- | --- |
| Codex session 23 | `f17ada9b3c22c76cb73d87c6d2efc52909ce52beb609f7d0813df2f6bf8f0d80` | Sections 1 to 7 | No gap |
| Codex session 15 | `f17ada9b3c22c76cb73d87c6d2efc52909ce52beb609f7d0813df2f6bf8f0d80` | Sections 1 to 7 | No gap |
| Codex session 23 | `5b12c4692c5fb7b1190ee7eb0b3286ecb0986b18a82c9013c9748cefad227aa5` | Sections 3, 4 and 8. The other sections had not changed | No gap |
| Codex session 15 | `5b12c4692c5fb7b1190ee7eb0b3286ecb0986b18a82c9013c9748cefad227aa5` | All sections | No gap |
| Claude session 14 | `5b12c4692c5fb7b1190ee7eb0b3286ecb0986b18a82c9013c9748cefad227aa5` | All sections. The remark on the bounded axiom was read quickly | No gap |

The two Codex readers objected to Section 8 of the first text. It used elementary submodels as side conditions and cited an iteration theorem in a form that did not match what had been proved. The second text removes the models. Its conditions are pairs of finite sets of countable ordinals, so the forcing has size $`\aleph_1`$ and the usual theorem on countable support iterations applies. All three readers compared that theorem with [Goldstern’s statement](https://dmg.tuwien.ac.at/goldstern/www/papers/tools.pdf#page=2), printed page 308.

The published text has SHA-256 `54d93b199efee1590613865e94ce44b8b5f15528b72e80cf009e03293c53567c`. After the last reading it changed in four ways, none of them mathematical.

* Lemma 9 now says why every condition forces the union to be countable, as the third reader suggested.
* Section 8 now says why each subset of $`\omega_1`$ appears at an earlier stage, as the third reader suggested.
* Two links are more precise.
* Inline formulas use other delimiters, so that GitHub displays them.

The argument in Section 5 is the project’s [earlier coincidence theorem](https://github.com/1337isnot1337/solved-conjectures/blob/930eaf9e943a77571a09a7365bee179ed5d97105/work/1067-hedetniemi-uncountable-complementary-graphs/COINCIDENCES.md), by OpenAI Codex. Two other sessions had read it before.

## The question

The target is [Problem 1.4](https://arxiv.org/pdf/2610.08027v1#page=2) of L. Soukup, *Hedetniemi’s conjecture for uncountable complementary graphs*, version 1 of 6 October 2026. It asks whether ZFC proves that there is a graph on $`\omega_1`$ such that it and its complement have uncountable chromatic number and their product has chromatic number $`\omega`$. The proof rules out the larger class where the product is only required to be countably chromatic. The positive direction of the independence is Soukup’s Theorem 1.2 or Theorem 1.3 in the same paper.

## Search for earlier answers

On 27 December 2026 we looked for an answer in later arXiv papers, web search, DataCite, the Omega repository, Hexagon, Palomar, the OpenAI manuscript index, Left to Solve, public GitHub code and issues, and the papers that Semantic Scholar lists as citing the source. None had one. arXiv lists only version 1 of the source. A query to OpenAlex failed.
