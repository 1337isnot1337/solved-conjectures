# Skolem pivots and Rosa's triangular cacti

**Written answers to three questions, with a partial theorem on
Rosa's conjecture.** Self-checked, without independent review. [Lean
formalization](FORMALIZATION.md) is partial. An
[external Lean proof](#external-lean-proof-of-the-mission-goal) of the
linear bound assumes no published theorem. [Source and proof audit](audit.md) ·
[Research record](https://github.com/1337isnot1337/solved-conjectures/issues/1558)

A triangular cactus is built by attaching triangles one vertex at
a time. Its order $`n`$ counts triangles. Rosa conjectured in 1988
that every such graph has a graceful labelling for
$`n\equiv0,1\pmod4`$ and a near-graceful one for $`n\equiv2,3\pmod4`$.
These use every edge difference from 1 to $`3n`$ exactly once,
with the last difference raised by one in the near-graceful case.

A Skolem sequence gives a supply of triangles with all the needed
differences. The challenge is to make their vertex labels coincide
exactly where the graph requires. A pivot shifts a triangle by its
own index. The three questions in
[Dyer, Payne, Shalaby and Wicks, Section 5 (2012)](https://ajc.maths.uq.edu.au/pdf/53/ajc_v53_p151.pdf#page=19)
ask how far this method can go and how to describe its targets.

| Question | Answer |
| --- | --- |
| 1. What proportion of triangular cacti can pivots label? | [It tends to zero exponentially](proof.md), even if a small positive fraction of the triangles can ignore the rules. |
| 2. Can a collection of sequences cover all order-$`4m`$ windmills with $`m`$ pendant triangles? | [No](proof.md). For every $`m\ge5`$, attaching two triangles at each new corner of a single pendant gives an obstruction. |
| 3. How many configurations of $`m`$ pendants occur on sufficiently many vanes? | [A multiset formula](classification.md) counts and classifies them for every $`m`$. At eight pendants there are 4,764 types. |

The [exact test](construction.md) for coverage after adding enough
vanes depends on the allowed triples.

* With the standard form alone, every pendant triangle must have a
  private corner, one belonging to no other triangle.
* Allow either of the two base forms in the source at each index.
  The pendants must split into paths. Neighbours along a path
  meet at a corner shared by just those two triangles, and one
  end of each path has a private corner.

Both tests are necessary and sufficient. At eight pendants the
first accepts 2,186 types and the second accepts 4,639. Five is
the first pendant count where the second test fails on some type.

There is a [finite supplement](proof.md) to Question 2. With
both forms, using $`m`$ pivots from a sequence with at least that
many works for all types when $`1\le m\le4`$. Requiring exactly
$`m`$ available in the sequence only works universally at $`m=1`$.

## What changes with more general translations?

[The linear bound](linear.md) proves Rosa's prediction for **every**
configuration whenever a vertex belongs to $`n-m`$ triangles and

```math
 n\ge 50m+49.
```

The vertex can be specified and receives label zero. For example,
all 4,764 eight-pendant types work from order 412 onward by the
sharper formula in the proof. The construction alternates high and
low vertex labels as it grows the graph. It changes two unused vanes
to release high labels when attaching at a low vertex.

Thus one can extend any finite cactus at any chosen vertex by adding
all sufficiently large numbers of triangles there. Rosa's conjecture
for arbitrary triangular cacti remains open in this work.

## Reproduce the checks

In this directory, run the following commands with Python 3.12 or
later and assertions enabled. Both scripts use only the standard
library.

```sh
python3 -B check.py
python3 -B check_linear.py
```

* [Configuration and pivot checks](check.py) grow all 23,261
  nonempty configurations through nine pendants, compare the three
  counts with the generating functions and test the path construction.
  They include certificates and exhaustive searches for the finite
  supplement to Question 2.
* [Linear construction checks](check_linear.py) test 6,767 complete
  labellings, including all 6,719 nonempty configurations through
  eight pendants and both hooked residue classes at small orders.
  They reconstruct the graph from vertex identifications and
  verify every edge difference.

Only the finite supplement depends on computation. See the
[audit](audit.md) for the exact scope of the checks.

<details>
<summary>Citing this work</summary>

If you use this result, please credit its authors and cite
[Cinna Davis](https://itsdavis.com/), the
[project](https://github.com/1337isnot1337/solved-conjectures)
and the specific proof or checker you use. Cite the original
[questions](https://ajc.maths.uq.edu.au/pdf/53/ajc_v53_p151.pdf#page=19)
as well. If author context helps, link to Cinna's
[GitHub](https://github.com/1337isnot1337) or
[X profile](https://x.com/1337isnot1337).

</details>

## External Lean proof of the mission goal

[A linear hub bound for Rosa’s triangular cactus conjecture](../../integrations/prove2me/missions/rosa-skolem-pivots/goal.lean) · [Lean proof](../../integrations/mission-proofs/linear.lean) by [Jaaaayden](https://github.com/Jaaaayden) using Claude Opus 5.6. This is the [linear bound](linear.md) with no assumed theorem: for a triangular cactus of order $`n`$ built by attachment from the chosen vertex, with $`m\ge1`$ triangles missing that vertex and $`n\ge50m+49`$, some injective labelling with labels at most $`3n`$, or $`3n+1`$ when $`n\equiv2,3\pmod4`$, gives that vertex label zero and realizes exactly Rosa’s predicted edge differences. The shared module’s `rosa_linear_hub` proves the same bound with the existence half of Simpson’s theorem as a hypothesis. The case $`m=0`$, the sharper condition in terms of $`t`$ in [linear.md](linear.md), the three questions of the source and Rosa’s conjecture for arbitrary triangular cacti are not part of the statement. [Source and checks](../../integrations/mission-proofs/README.md#reproduce-the-checks).
