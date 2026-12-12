# Goodman's coefficient conjecture for multivalent functions

**Partial result.** For a polynomial of degree at most $`p`$ in a
univalent function, the proposed sharp estimate holds for every
$`n>p`$ when $`p`$ is sufficiently large. It also holds at every
$`n>p`$ when $`p\le3`$. In every degree the proven ranges include
the first three indices above the degree, $`n-p-1\le p/200`$ and
$`n\ge20(p-1)`$.

Write the composition as $`\sum b_j z^j`$ on the unit disk. In these
ranges the conclusion is

```math
 |b_n|\le\sum_{k=1}^p
 \frac{2k(n+p)!}{(p+k)!(p-k)!(n-p-1)!(n^2-k^2)}\,|b_k|.
```

The Koebe function $`z/(1-z)^2`$ gives equality separately in each
weight. The full 1948 conjecture concerns every analytic function of
valence at most $`p`$ at every $`n>p`$. For polynomial compositions
there are at most **finitely many** pairs of degree and index
left open by these bounds. The degree threshold is not quantified.
The extension beyond polynomial compositions remains open here.

The [large-degree proof](large-degrees.md) uses both expansions
of the determinant. A [two-variable estimate](band.md) treats
indices close to the degree. For the middle range, [splitting
the inverse flow](smoothing.md) allows repeated finite differences
to control the cancellation where the alternating terms are largest.

The [quadratic proof](quadratic.md) estimates a third difference
using the reciprocal square root of the univalent function divided by
its argument. The [cubic proof](cubic.md) exploits the slack in
that estimate. The [near-diagonal proof](diagonal.md) uses a
[comparison of consecutive inverse coefficients](deletion.md)
to work down from the highest power. It gives an additional
range growing linearly with the degree for the first column.
The [linear threshold proof](linear.md) extends the
estimate to a split of one part in an ordered composition of $`n`$.
The [inverse calculation](inverse.md) lets the argument keep the
cancellation between adjacent powers.

The [source and verification record](audit.md) explains the scope
of earlier claims and the exact arithmetic in the
[quadratic](check_quadratic.py), [linear](check_linear.py),
[deletion](check_deletion.py) and [large-degree](check_degree.py) checks.
[Open problem and research history](https://github.com/1337isnot1337/solved-conjectures/issues/1516)

**Lean status:** none. Written proofs with rational checks. No
independent review or external refereeing is claimed.

<details>
<summary>Citing this result</summary>

If you use these estimates, please credit Cinna Davis and the AI
research contributors identified in the [source record](audit.md).
Cite [Cinna Davis](https://itsdavis.com/) and the specific
[proof or check](https://github.com/1337isnot1337/solved-conjectures/tree/main/results/goodman-multivalent)
you used, along with the original problem. For author context,
[GitHub](https://github.com/1337isnot1337) and
[X](https://x.com/1337isnot1337) are available.

</details>
