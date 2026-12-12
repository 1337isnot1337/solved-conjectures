# Maximum primitivity index for generalized doubly nonnegative matrices

[Tracking issue #1615](https://github.com/1337isnot1337/solved-conjectures/issues/1615)
· [Proof](walks.md) · [Boundary examples](boundary.md) · [Exact checks](check_walks.py)

**Partial result, 12 December 2026 UTC.** For a primitive matrix the
index is the first positive integer $`m`$ such that $`A^m`$ is strictly
positive in every entry. Han, Johnson and Paparella ask for its maximum
and the maximizing supports among entrywise nonnegative diagonalizable
matrices of order $`n`$ with nonnegative real spectrum.

[Theorem 1](walks.md) bounds the start of strict positivity of any
entry in terms of a walk, the number of distinct vertices visited and a
cycle it meets. [Theorem 2](walks.md#a-sufficient-condition-on-the-graph)
gives the sharp maximum $`\lfloor3(n-1)/2\rfloor`$ for every $`n\ge3`$
in a class specified solely by the support. Start with all vertices on
cycles of length at most three. Adjoin any vertex completing a directed
cycle with vertices already reached. The upper bound holds if this
process reaches the whole graph. This includes supports with a nested
sequence of cycle covers, one on each prefix in some order.

[An infinite family](boundary.md) shows that the marking hypothesis
does restrict the original class. Both the general upper bound and the
classification of maximizers are open here. The
[real-power question](https://github.com/1337isnot1337/solved-conjectures/issues/1587)
is separate.

## Sources

- [Han, Johnson and Paparella, arXiv v3, Question 4.2 and Lemma 4.3](https://arxiv.org/abs/1407.7059v3)
  and [journal reference](https://doi.org/10.1080/03081087.2016.1223009).
  Their upper bound is $`2n-3`$ for $`n\ge3`$.
- [Tony Newton, 6 December 2026, Theorem 1 and Section 3](https://doi.org/10.5281/zenodo.24883577).
  Newton gives the lower bound for every order, realizes the directed
  triangle chain with positive simple spectrum and reports matching
  upper bounds through nine. His Lemma 7 uses parity in the exponential
  zero count for individual entries. The new step here is to count
  gaps for the additive monoid of detours meeting a whole visited set.
  The determinant quotient is essential for the dependence on the size
  of that set.
- [Colbrook, MF-15](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/references/colbrook-matrix-functions-2026-09-11/manuscripts/MF-15.tex)
  concerns eventual nonnegativity at real exponents.

## Check and scope

From this directory run the following command using standard Python.

```sh
python3 check_walks.py
```

The script checks all endpoint bounds on 30 triangle-chain supports
and checks 30 singular or repeated-spectrum examples. For the three
boundary instances it evaluates the characteristic polynomial directly
by rational determinants, locates all eigenvalues by opposite signs
and counts the exact primitivity indices. The proof does not depend
on a numerical search. It uses Newton's all-order lower bound as a
literature input.

The arguments and checks were developed by OpenAI Codex for Cinna
Davis's research project. This is a self-checked manuscript with no
independent review or Lean formalization. The
[issue](https://github.com/1337isnot1337/solved-conjectures/issues/1615)
records the bounded prior-work screen and access limitations.
