# Unexpected systems of parameters of acyclic complexes

Claude and [Cinna Davis](https://itsdavis.com/), 27 December 2026

**Answer.** [Question 7.2](https://arxiv.org/pdf/2510.10884#page=23) of Thiago Holleben asks whether a contractible or acyclic simplicial complex can have an unexpected system of parameters. The answer is yes in every dimension from 2 on, and no in dimensions 0 and 1. From dimension 6 on, the barycentric subdivision of every acyclic Cohen–Macaulay complex has one.

## Background

A *system of parameters* of a $`d`$-dimensional complex $`\Delta`$ consists of $`d+1`$ polynomials that cut its face ring down to finite length. [Holleben](https://arxiv.org/abs/2510.10884) calls it *unexpected* if the quotient also kills the sum $`L`$ of all variables and a fixed power $`x_i^a`$ of each variable, but still lives in a degree $`t`$ in which the monomial algebra $`K[\Delta]/(x_1^a,\ldots,x_n^a)`$ is not larger than in degree $`t-1`$. Then multiplication by $`L`$ on this monomial algebra does not have full rank. So the algebra fails the *weak Lefschetz property*. The idea comes from the unexpected hypersurfaces of Cook, Harbourne, Migliore and Nagel.

All known examples were spheres. The paper shows that collapsible complexes have no unexpected systems of large total degree, and says that no collapsible example is known.

## Results

| Dimension | Acyclic complexes with an unexpected system |
| --- | --- |
| 0 and 1 | **none** |
| 2 | the cone over a square, or over any polygon with an even number of vertices |
| 3 and more | the join of an edge with the boundary of a cross-polytope |
| 5 | also the barycentric subdivision of every triangulated ball |
| 6 and more | also the barycentric subdivision of every acyclic Cohen–Macaulay complex |

The field is arbitrary. The examples in dimensions 2 and 3 are collapsible balls. The smallest of them is a square with one interior vertex. They also show that the bound on the total degree in [Corollary 5.9](https://arxiv.org/pdf/2510.10884#page=18) of the paper is sharp.

## Idea of the proof

**Subdivisions.** Colour each vertex of the barycentric subdivision by the dimension of the face that it represents. The sums of the vertices of each colour are a system of parameters. They kill $`L`$ and all squares $`x_i^2`$. For an acyclic complex the quotient lives up to degree $`d`$. So it only remains to compare the numbers of faces with $`d`$ and with $`d-1`$ vertices. A count of chains shows that for $`d\ge6`$ there are always fewer of the former.

**Small dimensions.** For the cone over a polygon we take $`L`$ and the squares of the two colour sums on the polygon. The apex is minus the sum of these two colour sums modulo $`L`$, so its cube is killed too.

**Trees.** On a tree one can solve for all monomials edge by edge, starting from the leaves. So multiplication by $`L`$ is surjective as soon as the dimensions stop growing.

The complete arguments are in the [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/unexpected-parameters-acyclic/PROOF.md).

## Verification

**Lean status:** full. The three theorems are [formalized in Lean](FORMALIZATION.md). The row for dimension 5 on triangulated balls and the weak Lefschetz consequence are not part of the formalization. A [program](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/unexpected-parameters-acyclic/check.py) tests the definition directly for the small examples, tests all trees with at most five vertices, and checks the count of chains. The [audit](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/unexpected-parameters-acyclic/AUDIT.md) records the sources, the search for earlier answers and the checks.
