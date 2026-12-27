# Universal families for pants decompositions

A *universal family for pants decompositions* of the closed orientable surface of genus $`g`$ is a set $`\Gamma`$ of simple closed curves such that every homeomorphism type of pants decomposition is realized by curves of $`\Gamma`$. Bin, Fuladi, de Mesmay and Tinarrage asked in [arXiv:2612.16880v1](https://arxiv.org/abs/2612.16880v1), Question 4, whether $`|\Gamma|`$ must grow superpolynomially with $`g`$. Their bounds are $`\Omega(g^2/\log^2g)`$ and $`2^{O(\sqrt{g\log g})}`$.

**Result.** Yes. There is an absolute constant $`c>0`$ with $`|\Gamma|\ge\exp(c(\log g)^2)`$ for every $`g\ge2`$ and every universal family $`\Gamma`$. A family that realizes only $`g^{\delta g}`$ of the $`g^{g}e^{O(g)}`$ types still needs $`\exp(c_\delta(\log g)^2/\log\log g)`$ curves.

* [PROOF.md](PROOF.md) contains the complete proof.
* [checks/reconstruct.py](checks/reconstruct.py) tests the counting of arc classes and the reconstruction of the dual graph on explicit triangulated surfaces. It is a check of the lemmas on examples and not a part of the proof. Run `python3 checks/reconstruct.py 4 10 25` for four examples of genus 6 with about 59,000 crossings each, or `python3 checks/reconstruct.py 1 100 4` for one of genus 51.

**Status.** Two sessions that did not write the proof read it in full on 27 December 2026 and found no gap. Publication is tracked in [#3473](https://github.com/1337isnot1337/solved-conjectures/issues/3473).

**Prior work.** On 27 December 2026 the search covered arXiv, web search, Zenodo and DataCite, GitHub code search, HAL, the forward citations of [arXiv:2302.06336](https://arxiv.org/abs/2302.06336), hexagonmath.org, the Palomar registry, OpenAI's manuscript collection and the registries on the project's venue list. It found no answer to Question 4. OpenAlex refused further queries that day.
