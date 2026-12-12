# Simultaneous minimality at orders three and four

[Issue 1713](https://github.com/1337isnot1337/solved-conjectures/issues/1713) asks whether an asymptotic basis of order three can remain minimal at order four. This is the remaining consecutive pair in the [Erdős–Nathanson question](https://www.theoryofnumbers.com/melnathanson/pdfs/nath1980-42.pdf#page=2) after the order-two theorem and the [construction starting at four](../erdos-nathanson-simultaneous-orders/README.md).

**Partial theorem, 12 December 2026.** In any such basis, the unordered pairs whose sums have more than one representation must be disjoint, even allowing doubled elements. Every nonzero difference has at most two representations. The argument below also gives a restriction for the limit inferior in [Grekos, Section 6](https://doi.org/10.5281/zenodo.8346384). The existence question remains open here.

## Statement

Let $`A`$ be a set of integers bounded below, with $`3A`$ containing every sufficiently large integer. Sums have the indicated length and allow repetitions. Put

```math
B_x=A\setminus\{x\},\qquad
M=\{x\in A:4B_x\text{ misses arbitrarily large integers}\}.
```

The question is whether $`M=A`$ is possible. This is equivalent to $`N(3)\ge5`$ in Grekos's notation, since elements whose deletion leaves no basis at all already belong to $`M`$. The [upper bound on the limit superior](../grekos-typical-order/upper.md) gives $`N(3)\le I(3)\le S(3)\le5`$. An [infinite family of successful deletions](../grekos-typical-order/lower.md) leaves the minimum and the limit inferior undecided.

Call $`y\in A`$ a partner of $`x\in A`$ if $`x+y`$ has a second unordered representation by elements of $`A`$. This symmetric relation allows $`x=y`$. An alternative pair is disjoint from the original one by cancellation.

**Theorem.** If all but finitely many elements of $`A`$ belong to $`M`$, every $`x\in M`$ has at most one partner in all of $`A`$.

### Reflection at a missing sum

Suppose $`x\in M`$ and $`y\ne x`$ is a partner. For every sufficiently large $`n\notin4B_x`$ we have

```math
n-2x-y\in A.
```

Indeed, write $`n-y`$ as a sum of three elements of $`A`$. It contains $`x`$ since otherwise adjoining $`y`$ would cover $`n`$ in $`4B_x`$. If it contained just one copy, we could replace $`x+y`$ by an alternative pair and obtain the same contradiction. For large $`n`$ it cannot contain three copies. In particular, **no** representation of $`2x+y`$ by three elements of $`B_x`$ exists. Such a representation, together with $`n-2x-y\ne x`$, would cover $`n`$.

If $`x`$ is also its own partner, replacing $`2x`$ in $`2x+y`$ contradicts the last conclusion. Thus a loop at $`x\in M`$ excludes all other partners.

### Triangles and arrays

There is no triangle of three distinct pairwise partners $`x,y,z\in M`$. Take one omission $`n`$ for $`x`$ large enough to apply the reflection to both $`y`$ and $`z`$, and put $`D=n-2x`$. The new elements $`Y=D-y`$ and $`Z=D-z`$ are distinct and larger than the three old ones. Now

```math
y+Y=z+Z,\qquad 2y+Y=y+z+Z.
```

The first equality makes $`Y`$ a partner of $`y`$. In the second equality replace $`y+z`$ by its alternative pair. This puts $`2y+Y`$ in $`3B_y`$, contrary to the reflection statement at $`y`$. This use of the statement may require a new omission much larger than $`n`$.

Suppose now that $`A\setminus M`$ is finite. Fix $`x\in M`$ and finitely many distinct partners $`y_j\ne x`$. Choose as many successive omissions $`n_i`$ for $`x`$ as needed, all sufficiently large and far enough apart that the array

```math
w_{ij}=n_i-2x-y_j
```

has distinct entries. Reflection puts every entry in $`A`$, and we can make all of them larger than every exception to membership in $`M`$. Any two entries in different rows and different columns are partners, by the rectangle identity

```math
w_{ij}+w_{k\ell}=w_{i\ell}+w_{kj}.
```

If there are three columns, take three rows. The diagonal is a forbidden triangle. So **every** element of $`M`$ has at most two distinct partners other than itself. If there are two columns, take four rows. The first entry of the first column has the last three entries of the second column as partners, violating the bound just proved. This proves the theorem.

### Consequences

* Suppose $`a_i-b_i=d\ne0`$ for three distinct ordered pairs. For $`i\ne j`$, the equality $`a_i+b_j=a_j+b_i`$ gives genuinely different unordered pairs. Indeed, equality of the multisets would require either $`a_i=a_j`$ or $`a_i=b_i`$. Thus each endpoint has two distinct partners. When $`M`$ is cofinite in $`A`$, all six endpoints must be outside $`M`$. For $`M=A`$ this proves the claimed difference bound.
* Consequently even cofiniteness of $`M`$ implies $`|A\cap[1,X]|=O(\sqrt X)`$. For pairs in $`M\cap[1,X]`$ there are at most two occurrences of each positive difference. There are only finitely many other elements to add back. In particular a construction with a positive-density subset, or with arbitrarily long arithmetic progressions, cannot work.
* If $`M=A`$, among any $`k`$ elements at most $`k`$ unordered pairs, counting loops, can have a nonunique sum in the whole basis. This controls incidence, not the maximum number of representations of a single sum.

The proof is a written argument by OpenAI Codex for Cinna Davis. It uses the replacement idea in the [five-term upper bound](../grekos-typical-order/upper.md). Here four-term omissions force reflected elements instead of immediately ruling out a repeated pair. No independent review or formal verification has been performed.

## A finite construction

The [hyperbola construction](hyperbola.md) gives finite groups with a Sidon basis of order three in which one deletion raises the order to five and every other deletion raises it to four. Its exceptional point and one omitted group element do not supply an iteration over the integers.

The [cyclic construction](cyclic.md) replaces the plane by a cyclic Jacobian and controls the ordinary representatives of its triples. At arbitrarily large moduli $`M`$ this gives a Sidon set in $`[0,M)`$ whose ordinary triple sums cover every integer from $`M^{7/8}(\log M)^3`$ to $`M`$, while deleting zero loses $`M`$ from the four-term sums. An infinite extension must still preserve earlier elements and make omissions at all marks.

## Preserving any fixed prefix modulo a growing modulus

The [projective extension theorem](extension.md) lets us retain an arbitrary prescribed finite Sidon set, including its chosen mark, in a cyclic Sidon three-basis. It uses [two cubic equations](labels.md) and an [orientation of an augmented polarity graph](triangles.md). Every four-term representation of four times the mark by terms avoiding it must already come from the prescribed set. The size is of order $`M^{3/8}`$ in a group of order $`M`$. This is a coverage and omission theorem. The [near-maximum size extension question](https://github.com/1337isnot1337/solved-conjectures/issues/1122) is separate.

The argument combines familiar ingredients. [Cilleruelo](https://matematicas.uam.es/~franciscojavier.cilleruelo/Papers/Sidonbases-PLMS-revisado.pdf) proves existence of Sidon three-bases for every sufficiently large cyclic group. [Tait and Timmons](https://doi.org/10.1002/jgt.21890) relate Bose–Chowla sum graphs to orthogonal polarity graphs. Here the projective labels are assigned by a random permutation, the oriented differences form the basis and an odd parity rule protects an arbitrary fixed prefix. On 12 December 2026 I checked for overlap with these papers, the [integer basis construction](https://arxiv.org/abs/2303.09659), the earlier source screen for issue 1713, the current branch and issue records, and searches on polarity, prescribed sets and cyclic Sidon bases in DataCite, Hexagon, Palomar and the project and formal-library indices. I found no previous extension with these properties. The search is bounded and further Semantic Scholar citation requests were rate limited.

The [arc estimate](arcs.md) controls the lifts before imposing graph incidence. For every nonshort target with prescribed lift $`sM`$ from $`q^{-1/10}M`$ to $`(1+q^{-1/10})M`$, at least a constant times $`s^2q^2`$ ordered solutions give exactly that sum of three positive differences. The key is a pair of independent inertia tests on each generic ordered-root curve. This leaves the selection of graph edges and orientations subject to the prefix constraints.

This is a written partial result with self-checks only. It does not combine the ordinary interval bound of the earlier cyclic model with the new prefix property. Lifts of a modular triple may sum to the desired integer plus one or two moduli. There is no claim here of an infinite basis or of a resolution of issue 1713.
