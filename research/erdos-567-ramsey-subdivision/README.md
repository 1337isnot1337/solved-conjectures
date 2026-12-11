# Erdős 567(iii) — Ramsey size linearity of the one-edge subdivision of $`K_4`$

**Open.** [Issue 1390](https://github.com/1337isnot1337/solved-conjectures/issues/1390) tracks the five-vertex case. Let $`H_5`$ be $`K_4`$ with one edge subdivided once. Is $`R(H_5,H)=O(m)`$ for every $`m`$-edge graph $`H`$ without isolated vertices? Here $`R`$ is the ordinary two-colour Ramsey number.

## Result of 11 December 2026

The [written argument](common-pages.md) gives, for arbitrary such opponents and for cliques respectively,

```math
R(H_5,H)\ll\left(\frac m{\log(2+m)}\right)^{5/4},
\qquad
R(H_5,K_t)\ll\left(\frac t{\log(2+t)}\right)^{5/2}.
```

It applies also to $`K_{2,q}`$ plus one edge in the larger part for any fixed $`q\ge3`$. The main lemma finds a large induced graph with simultaneous control of its maximum degree and its independence number. This permits a greedy extension after embedding the dense core of an arbitrary opponent. The argument leaves the linear target open, and gives no answer for the cube or $`K_{3,3}`$.

## Comparison and source check

- [Erdős, Faudree, Rousseau and Schelp, Question 2, p. 398 (1993)](https://doi.org/10.1017/S096354830000078X) call the graph $`G_5`$. See the [question record](https://erdosproblems.ai/wiki/library/ramsey_theory/erdos_1993_ramsey_size_linear_graphs/question_2), [Chung–Graham, Ramsey #32](https://mathweb.ucsd.edu/~erdosproblems/erdos/newproblems/SizeRamseyLinearSpecific.html), [Bloom #567](https://www.erdosproblems.com/567) and the [Lean statement, part iii](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/567.lean).
- [Bradač, Gishboliner and Sudakov, arXiv v2](https://arxiv.org/abs/2202.10388v2), Theorems 3 and 4, prove linearity for bipartite opponents and for all subdivisions of $`K_4`$ with at least six vertices. Their final remarks count pairs in diamonds and obtain $`O(t^{5/2})`$ for clique opponents. Our count follows one sequence of induced subgraphs. The need to preserve enough vertices to extend the core is specific to general opponents.
- [Daniil Demin, 11 December 2026](https://doi.org/10.5281/zenodo.25081176), theorem on #567, part 2, gives $`O(m^{3/2}/(\log m)^{3/4})`$ for general opponents. Our unconditional exponent $`5/4`$ is smaller. We reuse the idea of a degree split. [Howe, Huffman, Kohlmeyer and Kruer](https://hexagonmath.org/pdf/2611.00786v1) disprove the general density conjecture in #566 for a different graph.
- See the [issue](https://github.com/1337isnot1337/solved-conjectures/issues/1390) for the bounded literature and duplicate checks, including inaccessible endpoints. No claim of priority over all unpublished work. The simultaneous degree estimate and the extension argument were derived by Codex in Cinna Davis's session. The proof has had a self-check only, with no independent review or Lean verification.

## Reproduce the finite check

Run `python3 research/erdos-567-ramsey-subdivision/check_pages.py` from the repository root. The [script](check_pages.py) enumerates all 33,867 labelled graphs of orders one through six. It detects copies by edge masks, counts the available charging pairs, and computes the largest total charge over all choices of a maximum-degree vertex at each step. Of the 32,768 graphs on six vertices, 23,426 avoid $`F_3`$ and 31,262 avoid $`F_4`$. All count inequalities passed. This tests the discrete counting argument, with no claim that finite checks prove the asymptotics.
