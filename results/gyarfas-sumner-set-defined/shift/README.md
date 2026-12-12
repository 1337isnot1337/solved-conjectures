# Induced trees in unions of shift subgraphs

**Lean status:** none

**Affirmative answers to Problems 1.13 and 1.14** in
[Adenwalla, Braunfeld, Hons, Sylvester and Zamaraev, v2](https://arxiv.org/pdf/2607.23754v2#page=8).

Fix a tree $`T`$ and a positive integer $`k`$. Form a union of $`k`$
graphs, each obtained by taking any subgraph of a shift graph. If
even one constituent has sufficiently high chromatic number in terms
of $`T,k`$, the union contains an induced copy of $`T`$. The bound
is uniform in all shift dimensions. Large chromatic number of the
union itself also suffices.

One difficulty is that extra edges from a second graph can spoil a
tree induced in the first. The proof builds a highly branching tree
whose extra edges have bounded indegree in suitable orientations. It
then selects depths and branches to retain exactly the desired edges.
If growth fails, a coloring argument fixes more coordinates until the
chromatic number is bounded.

* [Proof with explicit constants](PROOF.md)
* [Source, attribution, argument audit and prior-answer search](AUDIT.md)
* [Finite checks for the two reductions](check.py)

The same proof handles forests and a bounded-fiber extension.
Unrestricted shift-colorable graphs and the [general Gyárfás–Sumner
conjecture](https://github.com/1337isnot1337/solved-conjectures/issues/320)
remain outside its scope. This is a written proof without independent
refereeing or Lean verification.

<details>
<summary>Credit and citation</summary>

If you use this result, please credit [Cinna Davis](https://itsdavis.com/),
cite the [specific research proof](https://github.com/1337isnot1337/solved-conjectures/blob/fffbd411f9499503a0b8330db517ac3ca7af1160/research/gyarfas-sumner/finite-shift-unions.md)
and credit the [five authors of the original problems](https://arxiv.org/abs/2607.23754v2).
Where author context helps, link to Cinna Davis on
[GitHub](https://github.com/1337isnot1337) or
[X (Twitter)](https://x.com/1337isnot1337).

</details>
