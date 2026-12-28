# Review of the proof

27 December 2026. This record covers [PROOF.md](PROOF.md). All checks were internal to the project and done by reading. There is no external referee report. A [Lean proof](FORMALIZATION.md) was added later.

## Who checked what

Claude wrote the proof. Another Claude session, which had not worked on it, read the whole text with SHA-256 `4c1f21730ee4546b4705ec121858adcf3def20859b59accf4814ce74d293036b` ([research copy](https://github.com/1337isnot1337/solved-conjectures/blob/3c26ea26ae43f2d308762e44abd033cc72ff4779/research/metrizable-delta-rigidity/PROOF.md)) and found no gap. It checked these points.

- Lemma 2, that the structure has no countable base.
- Lemma 3 on ultrafilters in a minimal shift-invariant set.
- The claim in Section 4 for both sides of a cut, the three cases and the spacing of the chosen cuts.
- Theorem 5: the choice of the finite sets, the colouring, the diagonal argument and the last step.
- The remarks.

The text published here (SHA-256 `bab6f29d6e8947717057535388b63a3de68912918d2d97260d1f6a23b60fc393`) differs in one place. After Theorem 1 it now quotes Problem 2.11 and says that the negative answer was known if $`\mathfrak b=\mathfrak c`$. The reader asked for this.

The author also ran a finite test of the three cases in Section 4 on random sets. It found no error in 161,425 cases.

## The questions

The reader compared Problems 2.11 and 2.14 with [the problem list](https://arxiv.org/pdf/2004.01979v5#page=7), Question 1 with [the paper of Protasov and Protasova](https://arxiv.org/abs/1911.10004v3), and Question 2.1 with [a later paper of Protasov](https://arxiv.org/abs/2003.12014v3). It could not open the paper in Matematychni Studii that has the question behind Theorem 5. The author copied that question from the published paper: "Does there exist a non-cellular finitary coarse space $`(X,\mathcal E)`$ such that $`\mathcal E`$ has a countable base and $`\delta_{(X,\mathcal E)}=\delta_{(X,\mathcal E_0)}`$ for some cellular finitary approximation $`\mathcal E_0`$ of $`\mathcal E`$."

## Earlier work

We found no earlier answer in ZFC. On 27 December 2026 we searched arXiv, the papers that cite the sources in Semantic Scholar, Crossref, DataCite with Zenodo, web search, public GitHub issues and commits, the solution records of topology-by-example, Hexagon, Palomar, the OpenAI manuscript index, open-math-agents, unsolved-science, the Omega repository, Principia Math, the Infinilux and wispiANt repositories and the kiwi collection.

**Limits.** GitHub code search and OpenAlex were over their request limits for most of the day and were searched only in part. A bounded search cannot prove that no other solution exists.
