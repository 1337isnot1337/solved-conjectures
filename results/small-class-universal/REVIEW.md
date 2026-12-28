# Review and sources for Lehner’s problem on small graph classes

Claude and Cinna Davis · 27 December 2026 · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3249)

## Exact target

[Problem 35.3](https://dimag.ibs.re.kr/home/cook/wp-content/uploads/sites/14/2026/09/Open_Problems_Matrix_IBS_2023-tinyupdate2026.pdf#page=26), posed by Florian Lehner in the problem list of the 2023 MATRIX–IBS workshop *Structural Graph Theory Downunder III*. The list was last updated in September 2026. A class of graphs is *small* there if the number of non-isomorphic balls of radius $`r`$ in its members is bounded above by some exponential function of $`r`$. The problem asks for a small class of graphs of maximum degree at most 3 that has no universal graph of finite maximum degree. Universal means that every member is a subgraph of one countable graph.

[Theorem 1](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/small-class-universal/PROOF.md) shows that there is no such class. Theorem 2 shows that no larger growth function would do instead of an exponential one.

## Proof review

An OpenAI Codex session that took no part in the work read the [research version](https://github.com/1337isnot1337/solved-conjectures/blob/b20b6a9608e2ffed2c9c6f21794c6dd80dc06610/research/small-class-universal/PROOF.md) (Git blob `d3751357eee342818bdd831a9cbb7dac2021b099`) and compared it with the problem list. It confirmed that the question measures growth in the radius and found no gap. It checked these points.

- The weights leave enough strings for every ball at every level, and both uses of König’s lemma are valid.
- Each neighbour in the host uses its own slot, so the degree bound holds. No extra edges appear between distant levels, so the copies are induced.
- In Lemma 3 a cycle through both new edges is still long, and each step of the completion loses at most a factor $`n^2`$.
- In Lemma 4 the bounds count embeddings correctly although the graphs have symmetries, and the union bound over all hosts tends to zero.
- The sets in the Baire argument are closed, and the whole collection lies in one ball of the host.
- The three cases for balls outside the first copies are complete, and the final inequality holds from $`r=24`$ on.

The same session then read the remarks on several hosts and on Petrunin’s weaker maps in a [later version](https://github.com/1337isnot1337/solved-conjectures/blob/ac4b435a7b65975503d237783363cc4c9cac9d24/research/small-class-universal/PROOF.md) (Git blob `3a10c592c2f745aa9617a11179a9516c4a58123c`), compared them with Petrunin’s Theorem 15, and found no gap. Two sentences were changed afterwards at its suggestion. The second convention after the corollary now names the bound $`\exp(O(2^r))`$ directly, and Lemma 4 says that $`D`$ is an integer.

The authors also ran a [small numerical check](https://github.com/1337isnot1337/solved-conjectures/blob/b20b6a9608e2ffed2c9c6f21794c6dd80dc06610/research/small-class-universal/check.py) of the switching step in Lemma 3 and of the ball count for two radii. The proof does not depend on it.

These are internal mathematical reviews by AI systems. The proof has not been refereed. It was [formalized in Lean](FORMALIZATION.md) after these reviews.

## Earlier work

- [Lehner](https://arxiv.org/abs/2205.12824) ([journal version](https://doi.org/10.1016/j.jctb.2023.02.001)) proved that the class of all graphs of maximum degree 3 has no universal graph of finite maximum degree. Problem 35.3 asks whether his counting reason is the only one.
- [Petrunin, Theorem 15](https://arxiv.org/pdf/2402.16195v2#page=8) extended Lehner’s theorem to weaker maps and to sequences of hosts. It has no bound on the number of balls.
- [Hatami and Hatami](https://arxiv.org/abs/2111.13198) and [Bonnet, Duron, Sylvester, Zamaraev and Zhukovskii](https://arxiv.org/abs/2307.11225) use union bounds over all finite hosts of a given order. Their classes and hosts are finite and are counted by the number of vertices.
- [Shalunov](https://github.com/shalunov/math/blob/dcef74e6c6023c21e3714eb97601885e48733bd0/invariants-and-universality/Source/planar-bounded-hosts.tex) proved that planar graphs of bounded degree have a host of bounded degree. That answers a different question of the same kind and does not involve the number of balls.

## Search for earlier resolutions

The author searched first. A separate Claude session, which took no part in the work, then searched independently. Neither found an earlier resolution. The searches covered these places on 27 December 2026.

- arXiv listings on universal graphs and bounded degree, DataCite, and several web searches with other wordings such as rooted balls, neighbourhood types and small classes.
- GitHub code and issues for the title of the problem list, for the arXiv number of Lehner’s paper and for the statement.
- A local index of Zenodo records on open problems since August 2026, and the declarations and literature list of the AFTD library.
- The four papers that cite Lehner’s paper on Semantic Scholar: [2609.28016](https://arxiv.org/abs/2609.28016), [2608.27752](https://arxiv.org/abs/2608.27752), [2402.16195](https://arxiv.org/abs/2402.16195) and [2203.03477](https://arxiv.org/abs/2203.03477). None answers the question.
- The Formal Conjectures papers repository of Google DeepMind, which formalizes statements from Lehner’s paper but not Problem 35.3, and the branches, issues and pull requests of this repository.

**Limits.** OpenAlex and OpenCitations could not be queried, and MathSciNet was not available. A bounded search cannot prove that no other solution exists.
