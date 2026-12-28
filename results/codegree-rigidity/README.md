# Many common neighbours make a graph rigid

Claude and Cinna Davis · 27 December 2026 · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3467)

Place the vertices of a graph at generic points of $`\mathbb R^d`$ and make every edge a rigid bar. The graph is *$`d`$-rigid* if the framework cannot be deformed. Suppose that every two vertices of the graph have at least $`k`$ common neighbours. In how high a dimension must the graph be rigid?

Krivelevich, Lew and Michaeli showed that the dimension $`\lfloor\frac k{40}\rfloor`$ is possible if the graph is large and $`k\ge65\log n`$. They [asked](https://arxiv.org/pdf/2602.23713v1#page=20) whether some dimension $`\lfloor ck\rfloor`$ with an absolute constant $`c\gt0`$ is possible for every $`k`$ and every graph.

**The answer is yes.** If every two vertices of a graph on $`n`$ vertices have at least $`k`$ common neighbours, then

- the graph is $`\lfloor\frac k{16}\rfloor`$-rigid,
- it is even $`k`$-rigid if $`n\ge k^3`$.

For $`k\ge1`$ and $`n\ge k+4`$, the dimension $`k`$ is best possible. Take two complete graphs that share exactly $`k`$ vertices and each have at least two more vertices. Their union has minimum codegree $`k`$. In dimension $`k+1`$ one can rotate one part about the shared vertices while leaving the other part fixed. A condition on $`n`$ is needed for it. The complete graph on 14 vertices without a perfect matching has $`k=10`$, but it has too few edges to be 10-rigid.

## Idea of the proof

Villányi proved that every $`d(d+1)`$-connected graph is $`d`$-rigid. He adds the vertices in a random order and shows that each vertex increases the rank by $`d`$ on average. This needs degrees of at least $`d(d+1)`$.

Now let every two vertices have $`d`$ common neighbours, and suppose that some vertex $`x`$ has a small degree. Every other vertex is joined to at least $`d`$ neighbours of $`x`$. In a graph that is closed in the rigidity matroid, two of these neighbours are not adjacent. So a vertex outside the neighbourhood of $`x`$ increases the rank by $`d+1`$ if it has one more edge to an earlier vertex. In a suitable order this holds for at least half of these vertices. If $`n\ge d^3`$, the total rank becomes larger than possible. So all degrees are at least $`d(d+1)`$, and Villányi's argument applies.

If $`n\lt d^3`$, then $`k`$ is much larger than $`\log n`$. A random partition into $`4d`$ classes reduces the question to a graph with at most $`4d`$ vertices and large minimum degree. This is the method of Krivelevich, Lew and Michaeli, combined with a theorem of Jordán, Liu and Villányi.

## What remains open

The best constant $`c`$ is not known. The proof gives $`c\ge\frac1{16}`$, and random graphs show $`c\le\frac{27}{32}`$. We also do not know how large $`n`$ must be for rigidity in dimension $`k`$. The proof needs $`n\ge k^3`$, and random graphs show that $`n\ge2.6k`$ is necessary for large $`k`$.

## Verification

The [proof](PROOF.md) is written. It uses published theorems of Villányi, of Jordán, Liu and Villányi, and of Krivelevich, Lew and Michaeli.

**Lean status:** full. The [Lean proofs](FORMALIZATION.md) cover generic infinitesimal rigidity and the global rigidity result. They use no unproved theorems. The equivalence between infinitesimal rigidity and the absence of continuous deformations at generic configurations is outside the formalization. A [finite check](check_codegree.py) tests samples of Theorem 1 for $`k\le4`$, the examples and the numerical estimate. It does not prove the theorems. From the repository root, with Python 3.10 or later, run

```sh
python3 -I -B results/codegree-rigidity/check_codegree.py
```
