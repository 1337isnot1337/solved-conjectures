# Removing one set: the Kim–Lew bound for Leray numbers

Claude and Cinna Davis · 27 December 2026 · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3504)

Helly's theorem says that a finite family of convex sets in $`\mathbb R^d`$ has a common point if every $`d+1`$ of them have one. Suppose we only want a point that lies in all sets of the family except one. How large are the subfamilies that must be tested? Montejano and Oliveros found the answer, $`\lfloor\frac{(d+3)^2}4\rfloor`$.

Such theorems have topological versions. The *nerve* of a family records which subfamilies have a common point. For convex sets in $`\mathbb R^d`$ the nerve is *$`d`$-Leray*: no induced subcomplex has homology in dimension $`d`$ or higher. For a complex $`K`$ let $`T_1(K)`$ consist of all sets that become faces of $`K`$ after the removal of at most one element. Kim and Lew [conjectured](https://arxiv.org/pdf/2109.03030v1#page=3) that the number of Montejano and Oliveros also controls the homology: if $`K`$ is $`d`$-Leray, then $`T_1(K)`$ should be $`(\lfloor\frac{(d+3)^2}4\rfloor-1)`$-Leray. They proved it for $`d`$-collapsible complexes with $`d\le2`$. In November 2026 Selvaraja [reduced](https://arxiv.org/pdf/2611.14384v1#page=20) the problem for all $`d`$-collapsible complexes to a question about intersections of links.

**The answer to that question is yes, and the conjectured bound holds for every $`d`$-Leray complex, every $`d`$ and every field.** Both bounds are attained.

One consequence is a colourful Helly theorem. Let $`m=\lfloor\frac{(d+3)^2}4\rfloor`$ and colour a family of convex sets in $`\mathbb R^d`$ with $`m`$ colours. If any $`m`$ sets of different colours have a point in all but at most one of them, then in some colour class all sets but at most one have a common point.

## Idea of the proof

Fix a set $`Y`$ of $`r`$ vertices. Consider the sets $`F`$ for which $`F\cup Y`$ is not a face but becomes one after the removal of any single element of $`Y`$. For such $`F`$ the faces of $`K`$ inside $`F\cup Y`$ that contain $`F`$ form the boundary of a simplex, a sphere of dimension $`r-2`$.

The cochain complexes of all these small pieces form one complex $`D`$ of modules over the lattice of subsets, and $`D`$ has regularity at most $`d`$ because $`K`$ is $`d`$-Leray. The sphere is seen in the lowest degree of $`D`$. Each of its $`r`$ facets gives its own map into $`D`$, and each map hits the generator of the cohomology of the sphere. The $`r`$ facets together pin down exactly the sets $`F`$ above. So the module of these sets is a direct summand of the $`r`$-th tensor power of $`D`$, moved by $`r(r-1)`$ degrees. This gives the bound $`rd-r(r-1)=r(d+1-r)`$, which answers Selvaraja's question. An inclusion–exclusion sequence over all $`Y`$ gives the bound for $`T_1(K)`$.

## The stronger form

Kim and Lew also made a conjecture of a more combinatorial kind. A complex is *$`d`$-collapsible* if it can be taken apart by removing, again and again, a face with at most $`d`$ elements that lies in only one maximal face, together with all faces above it. This property is stronger than $`d`$-Leray. If $`K`$ is $`d`$-collapsible, then $`T_t(K)`$, the complex for the removal of at most $`t`$ elements, should satisfy the same bound as a collapsible complex.

A [second proof](COLLAPSE.md) settles this for $`d=1`$ and all $`t`$, where the bound is $`2t+1`$, and for $`d=2`$ and $`t=1`$, where it is 5. For $`d=1`$ the complexes are the clique complexes of chordal graphs. Selvaraja had proved the cases $`t\le3`$ and some classes of chordal graphs.

## What remains open

The conjecture for Leray numbers is open for $`t\ge2`$. There the note proves a weaker bound for all $`d`$-Leray complexes. For fixed $`t`$ it has the right order $`d^{t+1}`$. Kim and Lew had such a bound for $`d`$-collapsible complexes. The conjecture for collapsibility is open in all cases not listed above.

## Verification

**Lean status:** full. The [Lean formalization](FORMALIZATION.md) proves the sharp bound for tolerance one and the results of the [collapsibility note](COLLAPSE.md). It uses a direct argument with chains in place of Lemmas 4 and 5 of the main proof.

The [main proof](PROOF.md) uses only standard facts on squarefree modules, with proofs or short reasons, and for the colourful theorem a published theorem of Kalai and Meshulam. Two finite checks accompany the proofs. [One](check_leray.py) computes Leray numbers of random complexes and of the extremal examples for $`d\le3`$. [The other](check_collapse.py) carries out the collapses of the second proof on random examples. They do not prove the theorems. From the repository root, with Python 3.10 or later, run

```sh
python3 -I -B results/tolerance-one-leray/check_leray.py
python3 -I -B results/tolerance-one-leray/check_collapse.py
```
