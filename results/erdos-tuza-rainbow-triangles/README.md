# Erdős–Tuza’s rainbow disjoint-triangles problem

**Yes for all sufficiently large orders.** If each vertex of $K_{6d+1}$ has exactly $d$ incident edges in each of six colors and $d\ge104$, then two vertex-disjoint triangles together use all six colors. The first admissible order covered is 625.

[Proof](proof.md) · [Explicit reduction](palette-reduction.md) · [Audit](audit.md) · [Six-point checker](check_six.cpp) · [Integer weights](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d87840/results/erdos-tuza-rainbow-triangles/six-weights.txt)

## Why six points suffice

Earlier work confined a possible counterexample to one family of ten rainbow-triangle palettes. For a coloring in that family, sample six independent infinite words over the vertices. Read each edge at the first differing letter. This preserves the palette restriction and makes each color to a fresh word exactly uniform.

An integer score on six points then has expectation zero by balance. Exhaustion shows that it is always nonnegative. It is positive when all edges have color 0, an event forced with positive probability by taking six different prefixes over the two endpoints of one color-0 edge. The contradiction excludes the entire remaining family.

## Scope

**The six-cycle in [Erdős #811](https://www.erdosproblems.com/811).** [Li, Xing and Liu, 7 December, Theorem 1](https://zenodo.org/records/24912214/files/manuscript.pdf#page=2) claim that the minimum number of rainbow six-cycles over all balanced six-colorings of $`K_{6d+1}`$ has order $`d^5`$ for large admissible $`d`$. The [13 December submission by avivorly](https://lefttosolve.com/r/93533) addresses existence for all sufficiently large orders congruent to one modulo six. Its [statement](https://github.com/lefttosolve2/open-math-agents/blob/dfb50a3e217eb2076bb02afb46614bef97a8b5a5/statements/erdos-811.lean#L34-L46) specifies six distinct vertices and six distinct colors. The [proof file](https://github.com/lefttosolve2/open-math-agents/blob/dfb50a3e217eb2076bb02afb46614bef97a8b5a5/proofs/erdos-811.lean#L7799-L7829) supplies `main_proof`. We compared the targets without rerunning Lean or independently reviewing the counting proof. The construction here requires two disjoint triangles whose edges use all six colors.

Both $`2K_3`$ and $`K_{2,3}`$ have six edges. The first consists of two disjoint triangles on six vertices. The second is a complete bipartite graph on five vertices. [6l5uar’s 6 December paper](https://github.com/6l5uar/erdos-811/blob/e11092399de5a6ebe5d1db57aa4ef1a9587b1af2/paper/erdos811.tex#L45-L47) left both cases open for six colors. The [20 December revision](https://github.com/6l5uar/erdos-811/blob/2d6ea6fc601497455c265db6e5a7a8bb3a15aece/paper/erdos811.tex#L80) cites our $`d\ge104`$ argument for the two triangles and [proves a separate bound for the bipartite graph](https://github.com/6l5uar/erdos-811/blob/2d6ea6fc601497455c265db6e5a7a8bb3a15aece/paper/erdos811.tex#L138-L145) for admissible $`d\ge1048`$.

The result answers the $2K_3$ case of [Erdős and Tuza, Problem 1](https://doi.org/10.1016/S0167-5060(08)70377-7), singled out in the [Clemen–Wagner introduction](https://arxiv.org/pdf/2303.15476#page=1). It leaves the smaller orders and the other graphs in [Erdős 811](https://www.erdosproblems.com/811) separate. The threshold is sufficient, with no optimality claim. For [Cayley colorings](../../docs/research-results/erdos-tuza-rainbow-triangles/all-cayley.md) there is an all-orders result and a uniform positive density. See also the [earlier constructions and restricted cases](../../docs/research-results/erdos-tuza-rainbow-triangles/README.md).

This is a computer-assisted proof by OpenAI Codex and Cinna Davis, 12 December 2026. The [reproduction instructions](../../docs/verification.md#verifying-rainbow-disjoint-triangles) cover the integer checks. No independent mathematical review or Lean verification is claimed.
