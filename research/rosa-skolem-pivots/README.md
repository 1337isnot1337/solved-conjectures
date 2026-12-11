# Skolem pivots and Rosa's triangular cacti

**Written answers to three questions, with a partial theorem on
Rosa's conjecture.** Self-checked, without independent review or
Lean verification. [Source and proof audit](audit.md) ·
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
[Dyer, Payne, Shalaby and Wicks, `5 (2012)](https://ajc.maths.uq.edu.au/pdf/53/ajc_v53_p151.pdf#page=19)
ask how far this method can go and how to describe its targets.

| Question | Answer |
| --- | --- |
| 1. What proportion of triangular cacti can pivots label? | [It tends to zero exponentially](proof.md), even if a small positive fraction of the triangles can ignore the rules. |
| 2. Can a collection of sequences cover all order-$`4m`$ windmills with $`m`$ pendant triangles? | [No](proof.md). For every $`m\ge6`$ a single triangle away from the hub with three sufficiently busy corners obstructs all sequences. |
| 3. How many configurations of $`m`$ pendants occur on sufficiently many vanes? | [A multiset formula](classification.md) counts and classifies them for every $`m`$. At eight pendants there are 4,764 types. |

The coverage bounds allow both base triples in the source. The
[standard first form](construction.md) has an exact test after adding
enough vanes at the hub. Every pendant triangle must have a vertex
belonging to no other triangle. Exactly 2,186 of the 4,764 types at
eight pendants pass.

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

* [Configuration and pivot checks](check.py) enumerate all 6,719
  nonempty configurations through eight pendants by growing graphs
  and compare the counts with the generating functions. They also
  check the separate construction with prescribed pivot pairs.
* [Linear construction checks](check_linear.py) test 6,767 complete
  labellings, including every configuration above and both hooked
  residue classes at small orders. They reconstruct the graph from
  vertex identifications and verify every edge difference.

The proofs are general written arguments. The scripts check examples
and numerical tables. See the [audit](audit.md) for their exact scope.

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
