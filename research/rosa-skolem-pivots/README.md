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

## Further work on Rosa

The [simultaneous attachment theorem](distributed.md) treats any
triangular cactus with $`r`$ triangles. Add new triangles at any
of its vertices, each with two fresh vertices. The predicted
labelling exists whenever one vertex receives at least
$`2\,200r`$ additions. The numbers added elsewhere are arbitrary.
The [separate checker](check_distributed.py) verifies 1,488 complete
labellings with attachments at several vertices. This further
partial theorem belongs to the research campaign on unrestricted
Rosa.

The [diameter-three theorem](diameter-three.md) proves the
prediction for **every triangular cactus of diameter at most
three**. One central triangle can carry arbitrary numbers of
new triangles at its three corners. The general construction
covers all large orders. The remaining cases use
[certificates](diameter-three.txt) with a [checker](check_diameter.py).
Larger diameters remain open in general.

## Reproduce the checks

In this directory, run the following commands with Python 3.12 or
later and assertions enabled. All four scripts use only the standard
library.

```sh
python3 -B check.py
python3 -B check_linear.py
python3 -B check_distributed.py
python3 -B check_diameter.py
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

Within the three pivot questions only the finite supplement to
Question 2 depends on computation. The [audit](audit.md) gives
details. The further diameter-three result uses its own finite
certificate covering 132,261 configurations. Adding `--direct`
to the last command expands all the examples and recomputes
every edge difference.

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
