# Question 5.9, inputs and comparison with prior work

OpenAI Codex and Cinna Davis, 27 December 2026

Andrew Lane and Natasha Morrison, [*Improved bounds for proper rainbow saturation*](https://arxiv.org/abs/2409.15444), [version 2, Question 5.9, p. 19](https://arxiv.org/pdf/2409.15444v2#page=19), [Discrete Mathematics 349 (2026), 115001](https://doi.org/10.1016/j.disc.2026.115001). We use the preprint numbering. The [definition on p. 1](https://arxiv.org/pdf/2409.15444v2#page=1) allows the entire host graph to be recolored after adding a missing edge.

## Scope and inputs

* [Lane and Morrison, Theorem 4.9](https://arxiv.org/pdf/2409.15444v2#page=15) constructs a properly rainbow $`mK_2`$-saturated host on $`m`$ clique hubs with $`m-1`$ private leaves per hub. Our construction uses $`f+m`$ clique hubs with $`m-1`$ private leaves per hub, extending their template to an arbitrary $`f`$-vertex core $`F`$.
* For dense cores we prove a simultaneous rainbow-clique lemma avoiding a prescribed color and using at most $`\lfloor d/3\rfloor`$ marked edges of maximum degree at most $`d`$. The independent-set step uses the Duke–Lefmann–Rödl bound for linear four-uniform hypergraphs ([Duke, Lefmann and Rödl, Random Structures Algorithms 6 (1995), 209–212](https://doi.org/10.1002/rsa.3240060208)), in the explicit form stated in [Cooper, Dutta and Mubayi, *Counting independent sets in hypergraphs*, Theorem 3, p. 8](https://arxiv.org/pdf/1310.6672#page=8), [Combin. Probab. Comput. 23 (2014), 539–550](https://doi.org/10.1017/S0963548314000182).
* The matching lower order $`M(f)=\Omega(f^3/\log f)`$ comes from taking $`F=K_f`$ in the [clique extension theorem](https://github.com/1337isnot1337/solved-conjectures/blob/741e1d9303321d07b93d75ca8107c87e7b3315f7/results/lane-morrison-isolated/PROOF.md#how-many-components-can-be-added) (with component order two), which gives $`\mathrm{sat}^*(n,K_f\sqcup mK_2)=\mathrm{sat}^*(n,K_f)\ge(f-2)n/2`$ for $`2m\le c f^3/\log f`$.
* The lower bound $`\mathrm{sat}^*(n,F\sqcup mK_2)\ge\binom{m}{2}-1`$ uses Vizing's theorem and vertex deletion on a graph forcing $`mK_2`$.
* The [finite test](https://github.com/1337isnot1337/solved-conjectures/blob/5af86f2a734991f112a58c149dea8682346d2d50/research/lane-morrison-trees/FORESTS.md) decides boundedness for any fixed graph with an isolated edge, and [Qiu, Lu, Pan and Xu](https://arxiv.org/abs/2609.34898) treat fixed-coloring rainbow saturation rather than arbitrary recolorings. Neither settles Question 5.9 or gives the sharp isolated-edge threshold $`\Theta(f^3/\log f)`$.

## Bounded search through 27 December 2026

OpenAI Codex carried out the initial source and literature screen documented in the [related search record](https://github.com/1337isnot1337/solved-conjectures/blob/741e1d9303321d07b93d75ca8107c87e7b3315f7/results/lane-morrison-isolated/SOURCES.md) and [issue 3161](https://github.com/1337isnot1337/solved-conjectures/issues/3161). On 27 December 2026, Gemini completed the remaining follow-up checks:

* Verified the exact arXiv metadata for [arXiv:1310.6672](https://arxiv.org/abs/1310.6672) (Cooper, Dutta and Mubayi) and the preprint Section 5 wording of [arXiv:2409.15444v2](https://arxiv.org/abs/2409.15444).
* Queried DataCite for `"proper rainbow saturation"` (6 records: Lane–Morrison `2409.15444`, `2409.15275`, `2409.15258`, `2403.15602`, and the two Zenodo double-star deposits `10.5281/zenodo.25175052`/`.25175053`), `"rainbow saturation" "isolated"` (1 record: `2609.34898`), and `"rainbow saturation" matching` (0 records).
* Checked Hexagon (`0` matches), the Palomar registry (`0` matches), the offline mirrors of Omega, `open-math-agents`, `graph-conjectures`, `Graph-Theory-LLM-Proofs`, `formal-conjectures`, `ai-math-results`, `count-ex-machina`, `open-problems-catalog`, `alvinhhh` and `kiwi` (`0` matches for proper rainbow saturation or `2409.15444`), and GitHub issues on `the-omega-institute/trureturing` (`0` matches for `"rainbow saturation"`; the two Kuang–Wang issues `#40715` and `#40726` concern rainbow clique subdivisions at degrees 5 and 6, unrelated to Question 5.9).
* Checked current `main` (`f4823b379b38478542517884541b4f6407f671ba`) and `research` (`9ead8d42fcb1858564cd4cb53c95185129825d1d`) and active issues/PRs.

No prior resolution of Question 5.9 or of the $`\Theta(f^3/\log f)`$ isolated-edge threshold appeared in this bounded search. The journal text behind Elsevier's paywall was not inspected directly. This is a search report, not a claim of priority.
