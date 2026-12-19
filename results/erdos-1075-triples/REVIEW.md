# Source comparison and verification for the three-uniform partial result

[Overview](README.md) · [Proof](PROOF.md) · [Research issue](https://github.com/1337isnot1337/solved-conjectures/issues/1383)

## Original question and the reduction

[Erdős's 1974 paper, pp. 79–80](https://users.renyi.hu/~p_erdos/1974-10.pdf#page=6), asks about the complete multipartite threshold. [His 1979 survey, pp. 157–158](https://users.renyi.hu/~p_erdos/1979-17.pdf#page=6), singles out triples. Does density just above $`2/9`$ in a sufficiently large simple 3-graph always force a fixed positive improvement on a prescribed smaller number of vertices? This is the remaining uniformity in [Erdős 1075](https://www.erdosproblems.com/1075) and an endpoint case of [837](https://www.erdosproblems.com/837).

Why focus on minimal witnesses? Write $`L`$ for the maximum with weight sum three. In the usual normalization the Lagrangian is $`2L/9`$. If the orders of the minimal witnesses were bounded, there would be a finite family with all Lagrangians strictly above $`2/9`$ and Turán density at most $`2/9`$. Indeed, uniform weights on sufficiently large graphs of density above $`2/9`$ by a fixed amount give value above one. Apply Frankl and Rödl's criterion, [Theorem 1.2 in Baber and Talbot](https://arxiv.org/pdf/1004.3733#page=2).

Conversely, from arbitrarily large minimal witnesses one gets maxima approaching one. In a minimal witness of order greater than $`k\ge3`$, sample $`k`$ vertices independently using any weighting divided by three. Give each draw weight $`3/k`$, combining repeats. Each outcome has value at most one by minimality and the expected value is $`k(k-1)(k-2)P/k^3`$. Thus the maximum is at most $`k^2/((k-1)(k-2))`$. Blow up rational weights giving value greater than one. Every induced subgraph in the blow-up has edge count at most $`L`$ times the cube of its order divided by 27, while the full density tends to a value above $`2/9`$. Taking $`L`$ sufficiently close to one and then a sufficiently large prescribed subgraph order disproves any proposed jump size.

Our result imposes a necessary condition on **all** such sequences. The [concentration argument](radial.md) requires a positive mass tail beyond any fixed number of vertices. The [row theorem](PROOF.md) excludes even approximate versions of one family with arbitrarily many degrees of freedom in its maximizing weights. It leaves other configurations available. In particular the test asks for edges using two positions of one sampled row. An estimate on the ordinary three-class edge density alone would not ensure this.

## Attribution and earlier results

The December 11 [boundary family and derivative test](https://github.com/1337isnot1337/solved-conjectures/commit/c250b267d1736bc2792018feeb0dbcda8483ffb4) are reproduced as [the starting lemma](THREE.md) and [its original checker](three_check.py). The new continuation is by OpenAI Codex under Cinna Davis's direction. Its research commits cover [simultaneous extensions](https://github.com/1337isnot1337/solved-conjectures/commit/9bd74c7b6054973ac3fd5eeb8f0898da2a91923c), [the quadratic criterion and two-row calculation](https://github.com/1337isnot1337/solved-conjectures/commit/89ab1fafa2f62dc92e448a49025cd5aa139b03ac) and [uniform separation](https://github.com/1337isnot1337/solved-conjectures/commit/e2ade1cbd94dc01378a2ba228c1b6046280fbc54).

- [Gu, version 7](https://zenodo.org/records/22667633) treats uniformities at least five. The [four-uniform result](../erdos-1075-uniformity-four/) treats $`3/32`$. Neither establishes the answer for triples.
- [Baber and Talbot](https://arxiv.org/pdf/1004.3733#page=3) describe the small obstructions and eight-vertex numerical evidence. Our two-row certificate concerns a specified quadratic test. We have no claim to the discovery of the eight-vertex phenomenon.
- [Liu and Mubayi](https://arxiv.org/abs/2605.13567) study $`4/9`$. The [subsequent repository disproof](../liu-mubayi-nonjump/) gives lower non-jumps strictly above $`2/9`$. [Shaw](https://arxiv.org/abs/2506.09620), [Liu and Pikhurko](https://arxiv.org/abs/2605.25914), [Li and Liu](https://arxiv.org/abs/2610.07049v2) and [Gillott and Shaw](https://arxiv.org/abs/2612.05804) address different ranges or methods.

The [bounded search record](https://github.com/1337isnot1337/solved-conjectures/issues/1383#issuecomment-7655806084) includes the literature, formal databases, named problem venues and unavailable sources. On December 12 the repeat screen included author names, paper identifiers, both Erdős numbers, Lagrangian concentration, stability, the Hessian and row perturbations. We compared main `89e791d63` and research `e2ade1cbd`, issues and pull requests in both states. The closest repository work was the material above and [the interval question](https://github.com/1337isnot1337/solved-conjectures/issues/1413) in higher uniformity. The Yan–Peng problems concern forbidden configurations for different Lagrangian extremal questions. We found no prior resolution of the triple endpoint or duplicate of these restrictions. The search cannot establish priority.

## Checks and proof dependencies

Run these commands from the repository root with Python 3.12 and assertions enabled. Only the standard library is needed.

```sh
python3 -I -B results/erdos-1075-triples/three_check.py
python3 -I -B results/erdos-1075-triples/check.py
python3 -I -B results/erdos-1075-triples/two.py
python3 -I -B results/erdos-1075-triples/diffuse.py
```

The four checks passed on homelab during development.

1. [Boundary tests](three_check.py) give the three-row link exclusions and check polynomial identities at sample weights. The earlier bit encoding is used only for at most nine old vertices.
2. [Extensions](check.py) test 36 two-row masks, 12 full three-row links, the 2,268 and 27 four-row exclusions, 26 saturated pair patterns and 98 saturated triple patterns. Explicit edge sets replace that bit encoding for the larger graphs.
3. [Projection](two.py) checks the integer matrix identities, all 174 rational certificates and the joint assignment restrictions. Each accepted certificate is tested by evaluating the actual edge sum with integers independently of the weight search.
4. [Diffuse case](diffuse.py) excludes 126 four-row stars and checks homogeneous link masks, their one- and two-row extensions and 224 cases for completions. The proof uses the finite Ramsey theorem only for existence of a sufficiently large homogeneous subset.

The uniform result needs the quantitative link argument and the two-row exclusion. It does not require the separate simultaneous-extension polynomial inequality. In the uniform argument sample sizes grow slowly enough for the union bound. The passage to pair labels uses a maximum with all coordinates positive, which is guaranteed by vertex minimality. The final loss is counted once per vertex incident to a reverse pair, regardless of the number of its partners. These points are essential to the quantifiers in the proof.

This is a computer-assisted proof of a partial result. The checks do not verify the hand arguments. No independent mathematical review, external refereeing or Lean verification is claimed. The [owner's temporary review exception](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264) applies to this publication.
