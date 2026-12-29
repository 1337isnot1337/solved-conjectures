# Source and proof checks for the double-angle construction

**11 December 2026.** This is an author check of the [written proof](README.md). This self-audit predates the [Lean proof](../../lean/Conjectures/DoubleAngleDisproof.lean). No independent review. Publication uses the [temporary review exception](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264). The checker is optional for the proof.

## Exact statement and credit

The [v6 main paper](https://doi.org/10.5281/zenodo.24345081) by Vico Bonfioli states a uniform exclusion for the double-angle row in its [third open conjecture](https://github.com/ElVec1o/erdos634_primes_and_N200/blob/3680042ed966dd9b1ad052950b1e971fb2236e95/paper/erdos634_v6_main.tex#L596-L600). Its quantifier covers **all** coprime $`u\lt v\lt2u`$. In particular it permits the side opposite $`\pi-3\alpha`$ to be the largest. The [v5 supplement](https://github.com/ElVec1o/erdos634_primes_and_N200/blob/3680042ed966dd9b1ad052950b1e971fb2236e95/paper/erdos634_v5_supplement.tex#L18-L37) fixes the target, the convention allowing reflections, the known exclusion through $`\lfloor (u-1)/(v-u)\rfloor+1`$ and a strip construction extending a tiling to the next scale. That exclusion ends at 2 in each displayed example. The strip result also gives all larger scales once our construction supplies a starting scale.

The two orientations of the grid in a single parallelogram are due to Bryce Herdt. See Michael Beeson, [*Tilings of an Isosceles Triangle*, Section 15, Figures 17–19](https://arxiv.org/abs/1206.1974). Herdt's 1,125 and 720 copies of $`(4,5,6)`$ correspond to $`g=15,12`$, with $`2v=6`$. Bonfioli's [parametrized dissection](https://github.com/ElVec1o/erdos634_primes_and_N200/blob/3680042ed966dd9b1ad052950b1e971fb2236e95/paper/erdos634_primes_and_N200.tex#L694-L812) takes $`g=v(D+\tau v)`$ for positive integers $`D,\tau`$, hence $`g>2v`$. Here the new placement of the pieces allows the two widths to have nonnegative grid decompositions already at $`g=u+v+\lceil u(v-u)/v\rceil`$ when $`b>c`$.

The numerical count alone does not identify a dissection. For example, 1,600 is a square. The shape-specific counterexamples disprove the stated conjecture without requiring any priority claim for the counts. They do not answer [Erdős 634](https://www.erdosproblems.com/634) in general.

**Prime counts and double angles.** [Bonfioli’s 22 October paper, Theorem 1](https://zenodo.org/records/23556247) excludes a prime number of congruent tiles in a non-equilateral isosceles triangle when the tile angles are $`\alpha,\pi/3-\alpha,2\pi/3`$ and $`\alpha/\pi`$ is irrational. That theorem and the later double-angle conjecture have different hypotheses. For example, our first count is $`5577=3\cdot1859`$.

## Checks on the argument

- The two legs have length $`gub`$. Their included angle is $`\pi-2\alpha`$, so the area divided by the tile area is $`(gub)^2/(ab)=bg^2`$. The tile sides are primitive since $`\gcd(u^2,v^2-u^2)=1`$.
- In the oblique basis the three vectors $`E,W,J`$ all have length one and $`W+J=(v/u)E`$. The two lengths left after taking out the similar triangles are $`zb-a^2`$ and $`bc-a^2`$. Replacing $`a^2`$ by $`c^2-ab`$ gives the grid decompositions in the proof. In particular $`z\ge c-a`$ permits a zero coefficient in the first grid. Both widths stay positive because $`b>c`$.
- To check the orders, the steps from $`A`$ along the base have lengths $`zb-a^2,b^2,c^2,bc`$. Those from $`B`$ towards $`C`$ have lengths $`bc-a^2,c^2,yb`$. Those from $`C`$ towards $`A`$ have lengths $`a(b-y),cz,bc`$. These are positive. Within each of the three groups of triangles the shared diagonals have opposite orientations. Along the remaining internal edges the two traversals agree after inserting $`P,V,Z`$ respectively. The winding number argument then works even where grid lines terminate at other edges.
- The integer identity for $`g`$ follows by subtracting $`(v-u)^2/v`$ from $`v-u`$ before taking the ceiling. For $`v=2u-1`$, dividing the floor term by $`v`$ gives limit $`1/4`$. The ratios $`v/u`$ strictly increase, hence the base angles differ. Even forgetting the angle labels gives infinitely many shapes, since a triangle has only three angles.

## Reproduction

Run `python3 -I -O -B verify.py` in this directory. [The checker](verify.py) multiplies the oblique coordinates by $`a`$, so its quadratic form evaluates $`ua^2`$ times the physical squared length. It builds all the small triangles, tests their three side lengths, and checks their vertices against all three directed sides of the target. For two boxes with overlapping interiors it requires a supporting line along a tile edge separating the two triangles. This condition suffices for disjoint interiors. Containment and equality of the determinant sums then give coverage. All tests use integer arithmetic and explicit exceptions.

| Pair | Tiles checked | Sum of unsigned determinants |
|:---|---:|---:|
| (3, 5) | 1,600 | 31,104,000 |
| (4, 7) | 5,577 | 1,319,205,888 |

## Search for an earlier resolution

The initial and prepublication searches used Bonfioli, Beeson, Laczkovich, Herdt, congruent triangle dissections, the double-angle and isosceles conditions, the scale cutoff, the source identifiers and variants of Erdős 634.

- Checked the above sources, Bonfioli's [December v8.1 update](https://doi.org/10.5281/zenodo.24991071), the [problem forum](https://www.erdosproblems.com/forum/thread/634) and proof claims, the Paliy and Harries records, and the small-scale and row summaries. The 240-tile equilateral example involves a different angle relation. The [Beeson–Roșu prime result](https://arxiv.org/abs/2607.23453) and references to a solved prime case in proof repositories do not decide the composite counts at these specified shapes.
- Checked preprints and available forward citations, DataCite deposits including Zenodo, figshare, ResearchGate and Valency, the Omega Institute tracker and problem records, Principia Math, Lee Marshall's releases and results, Mathlib, formal-conjectures and its pull requests, open-math-agents, author repositories and other public proof repositories.
- Checked Hexagon, Palomar, Justin Sun Prize submissions, OpenAI's manuscript index, Math Discoveries, the graph-theory AI catalogues, open-problems-catalog, count-ex-machina, erdosproblemaday and aixiv. Searched both project branches, related issues and pull requests, including [the tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1557). No competing result for this statement surfaced.
- This is a bounded search. OpenAlex limited citing-work requests. Some direct index, manuscript and social search endpoints were inaccessible. Neither priority nor the completeness of other authors' computations follows from this search.
