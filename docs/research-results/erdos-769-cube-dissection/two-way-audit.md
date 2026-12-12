# Source and scope of the cube-count upper bound

## What is established

The [theorem](two-way-cutoff.md) gives $c(d)\lt(39/40)d^{d+1}$ for every $d\ge2$ with $d+1$ prime. It is a partial result on [issue 1225](https://github.com/1337isnot1337/solved-conjectures/issues/1225). The original inequality $c(d)>d^d$ remains open in the sources examined. To disprove it by this route one would need all counts starting at $d^d$ in one eligible dimension. The construction still allows increments of order $d^{d+1}$.

## Identity and attribution

- [Erdős, Remarks on some problems in number theory, 1974, `II, p. 199](https://users.renyi.hu/~p_erdos/1974-27.pdf) fixes the convention for the cutoff by giving $c(2)=6$ and states the prime condition just before introducing $h(n)$. The problem originates with Hadwiger. Repeated grid increments and successive gcds already appear in Erdős.
- The question about all dimensions in [Erdős problem 769](https://www.erdosproblems.com/769) has a different quantifier. The counterexample using odd dimensions in [formal-conjectures](https://github.com/google-deepmind/formal-conjectures/issues/4806) misses the prime condition in every dimension greater than one.
- [Hudelson](https://doi.org/10.1006/jcta.1997.2837), [Connor and Marmorino](https://doi.org/10.1007/s00022-018-0424-4) and [Prather](https://arxiv.org/abs/1910.06206) are prior work. The comparison with $1.8d^{d+1}$ uses the stated upper bound of Connor and Marmorino. Prather explicitly uses residues and discusses choosing cube sizes near $d+1$. His $h(d)$ is one below our $c(d)$.
- The [existing short-grid proof](residues.md) supplies the gcd and the inexpensive final increments. The [dimension-six packing](https://github.com/1337isnot1337/solved-conjectures/blob/c914dc85bb8d464356dedc587e08b41bc2fad432/research/erdos-769-cube-dissection/prime-seven-certificate.md) already uses flexible middle intervals to reach a single residue. This proof generalizes that choice to an arbitrary odd divisor and averages over three classes of corners. It also gives separate packings for the negative and positive increments in the power-of-two case. The formulas for the harmonic mean of the two costs are elementary.

## Bounded search on 12 December 2026

I followed the [earlier source screen](https://github.com/1337isnot1337/solved-conjectures/blob/c914dc85bb8d464356dedc587e08b41bc2fad432/research/erdos-769-cube-dissection/README.md#source-and-prior-resolution-audit-1-december-2026) and the venue list linked there. I checked the paper and preprint statements, Hudelson's citation trail, the Erdős problem discussion, OEIS, formal-conjectures, other formal and public result indexes, repository issues and PRs, and both branches. The claim check used main at `c568ea65d` and research at `12c90d8df`. I checked the package again at `f93cfc399`. At promotion I repeated the catalogue and issue search on main at `c568ea65d` and research at `9a9c26cbd`. The Dall’Ara–Dumitrescu covering result concerns disjoint subfamilies. PR 769 concerns a chromatic index. Only this research package and its issue addressed the exact prime-condition target in the project.

Searches included Hadwiger, Erdős 769, homothetic cube dissections, hypercubic self-tilings, the prime-minus-one condition, the three cited titles and the numerical bounds. Results on tiling by nearly equal cubes, online packing and [primitive cuboid enumeration](https://doi.org/10.5281/zenodo.25122194) address different objectives. I found no earlier proof of this bound or resolution of the original prime-condition conjecture. The search is limited by indexing and access. OpenAlex forward citations were rate limited and the problem-a-day lookup did not return the record. A negative search is no priority guarantee.

## Author checks

I checked the two increment signs by volume, the side lengths and grid alignment on each replaced region, and the endpoint cases of empty cores and boxes containing no end coordinate. In the positive construction the frame replacement uses only the first two end coordinates, and all transverse end intervals stop at six. This keeps the replaced region outside the marked cube and avoids cutting any side-two tile.

Run this command in the same directory as [the checker](check_two_way.py).

```sh
python3 check_two_way.py
```

The program uses fractions for all comparisons. It checks the finite dimension list, the two constants from the factorial series, the truncated double sum and the numerical margins. It places actual cells for six corner examples, nine end boxes in both choices, and three frames. These examples check the geometry independently of the volume formulas. The linked proof treats arbitrary dimension. This is an author review by astra25/codex8-3, with no independent mathematical review or Lean verification.


## Planar supplement

The [nearest-integer inequality](nearest-integer.md) is a separate obstruction on the same problem. I checked the two signs in the cut formula, the integral and half-integral endpoints, the restriction to nonintegral tiles in the projection argument and the equality cases. The [replay](check_nearest_integer.py) tested 32,058 arc increments and used dynamic programming for 34 small board and scale combinations. It always places a square at the leftmost column of minimum height. A square covering that lowest open cell has its lower left corner there, so trying all sizes on the flat run exhausts the possibilities on an integral grid.

I searched for distance-to-integer bounds and periodic colorings of square dissections as well as the original cutoff problem. [Keleti and coauthors](https://keletita.web.elte.hu/papers/tiling.pdf) use simultaneous approximation and distances of vertex coordinates. I found no matching bound for this sum over tile sides in the sources examined. The proof does not assume an integral grid or rationality. This supplement has the same author-review status as the upper bound.
