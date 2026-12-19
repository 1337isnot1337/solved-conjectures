# Two cycle overlaps compete for the same extensions

The [one-root inequalities](JOINT.md) have a joint version. Here two different ten-vertex types each admit an integer packing when tested separately against the same eleven-vertex counts. Together they require a weighted capacity of **123** where only **121** is available. This separates one proposed integer vector for [#1352](https://github.com/1337isnot1337/solved-conjectures/issues/1352). The vector also fails tests elsewhere. This argument **does not settle the existence of a 99-graph**.

## An inequality for arbitrary induced counts

Write $X_G$ for the number of vertex subsets inducing $G$, counted once per subset. Consider ten-vertex types $R$ with 18 edges and eleven-vertex types $H$ with 21 edges. For either type call a vertex outside it a triple contact if it has exactly three neighbors in it. Put

```math
m_R(H)=\#\{i:\deg_H(i)=3,\ H-i\simeq R\},\qquad
M_R=\sum_H m_R(H) X_H.
```

Then $M_R$ counts triple contacts over all copies of $R$. Deleting the distinguished vertex gives a bijection. As a separate normalization check, fix a labelling of $R$. The number of three-element masks giving $H$ times its automorphism order equals $m_R(H)$ times the automorphism order of $R$. Both count the choices of a deleted vertex and an isomorphism from $R$ onto the remainder.

The [degree bound](JOINT.md) allows at most two contacts at any copy of $R$. When there are two they are nonadjacent, and their union with the copy is a twelve-set $U$ with 24 edges. There are at least $M_R-X_R$ copies with two contacts. Indeed the excess is the number with two minus the number with none.

An $H$ has **at most one** triple contact. Otherwise its eleven vertices have degree sum at least $42+6=48$ in the thirteen-set formed with two contacts. Their contribution to the exterior polynomial's degree sum is at least $7\cdot8+4\cdot15=116$ by convexity. The contacts contribute at least six more, exceeding the bound 120.

For a twelve-vertex type $U$ with 24 edges, let $a_R(U)$ count the unordered pairs of nonadjacent degree-three vertices whose deletion gives $R$. Let $b_H(U)$ count the degree-three vertices whose deletion gives $H$. For each of these types let $z_U$ count its induced copies. Retain only the types with positive $a_R$ for some chosen root. Then

```math
\sum_U a_R(U)z_U\ge M_R-X_R,\qquad
\sum_U b_H(U)z_U\le X_H .
```

The first inequality retains every double contact at each chosen root. For the second, two distinct counted deletions giving the very same eleven-set would extend it in two different ways. This is impossible by the preceding bound.

## The certificate

Take the two graphs $A,B$ from the first two lines of [the data](cross.txt), indices 48227 and 48261 in the [order-eleven catalogue](https://github.com/1337isnot1337/solved-conjectures/pull/1963). Each contains an induced pentagon and an induced hexagon sharing an induced four-vertex path. The [checker](check_cross.py) tries every pair of distinct triples on each ten-set. A repeated triple would exceed the two-common-neighbor limit. It enforces the internal common-neighbor limits, the exterior polynomial on the twelve-set and on every eleven-vertex deletion. There are 45 surviving isomorphism types. These are necessary tests only.

The nonnegative prices $w_H$ in the third column of the data satisfy, on all 45 types,

```math
a_A(U)+2a_B(U)\le \sum_H w_H b_H(U).
```

Thus $M_A-X_A+2(M_B-X_B)\le\sum_H w_H X_H$ for every graph in question. The [expanded row](cross.cuts) gives index and coefficient pairs for the right side minus the left side. On the [test vector](JOINT.md) the inputs are

| Root | Copies | Triple contacts | Minimum double contacts |
| --- | ---: | ---: | ---: |
| 48227 | 50 | 81 | 31 |
| 48261 | 54 | 100 | 46 |

The left side is $31+2\cdot46=123$ while the price sum is 121. Even fractional packings cannot satisfy the two lower bounds together. In contrast, the second block of the data supplies two separate integer packings. Each meets its chosen lower bound exactly and respects all 43 child capacities. This comparison concerns only these packing inequalities. It does not assert feasibility of the separate roots under every other constraint.

## Replay and scope

Run `python3 check_cross.py` from this directory, optionally with the decimal vector specified in [the one-root note](JOINT.md) as its sole argument. Use normal Python with assertions enabled. In the first data block each line contains an index, count, price and the adjacency row masks in vertex order, with bit zero representing vertex zero. In the second each contains the chosen root index, packing multiplicity and twelve adjacency masks. The replay uses only the Python standard library, compares graph types by enumerating isomorphisms and checks the integer inequalities and both packings without a solver. The small certificate is self-contained apart from the [shared graph routines](check_joint.py). The optional vector check binds all 45 input counts to the full file by hash.

These inequalities leave open how the counts can vary. In particular one would need an obstruction that persists when the eleven-vertex counts change and when the lower-order counts, including the number of prisms, change. See the [source notes](SOURCES.md) for attribution and related work. This is an author check with no independent proof review or Lean verification.
