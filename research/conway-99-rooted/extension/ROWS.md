# Detecting a shortest marking from signed rows

**12 December 2026.** Fix a triangle and a six-cycle as below. After the contact counts are checked, a single scalar on at most 27 signed coordinates detects the $178/9$ marking in a graph. It also suffices to force that marking in the [89-row completion theorem](https://github.com/1337isnot1337/solved-conjectures/blob/0f5fc83396118211383ef558044f360716ef914c/research/conway-99-seven-code/LIFT.md). For every allowed pair of third-fibre counts, the [counterexamples below](#failure-of-separate-row-extension) show a gap between the individual row tests and simultaneous completion. These results decide neither minimum nor graph existence.

## A scalar on the other side of the fibres

Suppose first that a Conway graph exists. Use its adjacency $A$ and the signed convention $`\Sigma=I+2A-J`$. Each signed row has one zero, fourteen plus signs and sum $-70$. Take

* a triangle $`T=\{a,b,p\}`$, the union $F$ of the first two fibres and the third fibre $G$ at $p$,
* an induced six-cycle $`W=C\cup R`$ outside the closed triangle neighbourhood, with alternating parts $C,R$,
* exactly one contact with $W$ for each point of $F$.

For now impose no matching of signs on $F$. Put $`w=1_C-1_R`$, let $f$ be $Aw$ on $F$ and zero elsewhere, and put $`d=Aw+2w-f`$. Thus $d$ vanishes on $`T\cup W\cup F`$. All three vectors are centred, since each vertex of $W$ sees two points in each fibre and $W$ is alternating. Also $`\lVert Aw\rVert^2=12\cdot6+12=84`$, so $`\lVert d\rVert^2=84-24-24=36`$.

Let $m$ count the edges inside $F$ whose two signs agree. Then

```math
d^\mathsf T\Sigma d=-36+8m .
```

In particular this value is at least $-36$ and congruent to $-36$ modulo 16. Equality holds exactly when these data give the two [switched shortest markings](README.md#how-to-encode-both-markings).

Indeed $F$ is a union of cycles, with twelve vertices of each sign. The number of positive-positive edges equals the number of negative-negative edges, so $m$ is even. Set $`x=f-2w=Aw-d`$. Then $`x^\mathsf T x=48`$ and

```math
x^\mathsf T A x
=(4m-48)-4\cdot24-4\cdot12
=4m-192.
```

On the other hand $`A^2w=12w-Aw`$, $`A^3w=13Aw-12w`$ and $`d^\mathsf T Aw=36`$. Hence

```math
x^\mathsf T A x=-228+72+d^\mathsf T A d .
```

This proves the scalar identity. At $m=0$ we have $`x^\mathsf T(A+4I)x=0`$, so $`Ax=-4x`$ by the spectrum. With $`D_i=3e_i-Ae_i`$, the fields

```math
b_\pm=(D_a+D_b\pm x)/2
```

satisfy $`(A+4I)b_\pm=-2\mathbf1`$. They are $+1$ on $a,b$, $-1$ on $p$, $-1$ on one half of $F$, $`\mp w`$ on $W$ and zero elsewhere. Both have squared norm 21. This realizes the lower bound in the [first translate](../SHORT.md) and gives the switch. Conversely the [shortest profile](../SHORT.md#the-rigid-configuration) makes $f$ alternate on every circuit.

This also gives a test when the minimum is $196/9$. Every configuration under the three bullets must then have $m\ge2$. The vector $`y=(A+4I)x/2`$ is integral because $x$ modulo two is $1_F$ and every vertex sees an even number in $F$. It satisfies $`Ay=3y`$ and $`y^\mathsf T y=7m`$. At $m=2$ this forces a [positive-eigenspace label of squared norm 14](https://github.com/1337isnot1337/solved-conjectures/blob/49b85027129e19d900ddb71be013161f1d91ba9d/research/conway-99-positive-glue/ROOTS.md#the-support-of-one-label). On $F$ its only nonzero entries are the two ends of each agreeing edge, with their signs. Indeed $`2y|_F=(A[F]+2I)f|_F`$. No configuration under the three bullets is asserted to occur at this larger minimum.

## What to impose on the rows

Take the equality case. Write $`u=1_W-1_T`$ and $`q=Au-2u`$. The [third-fibre equations](THIRD.md#the-two-fields) give five linear tests on **every** signed row, with no restriction on which admissible incidence columns are used.

```math
\begin{aligned}
\Sigma u&=5u+2q-3\mathbf1, &
\Sigma q&=12u-5q-24\mathbf1,
\\ \Sigma w&=-3w+2f+2d, &
\Sigma d&=6f+12w-d,
\\ \Sigma f&=-3f+8w+4d .
\end{aligned}
```

Let $Y$ be the 66 sites outside $`T\cup W\cup F`$. On $Y$ write $c,r$ for the contact counts with $C,R$ and $`g=1_G`$. Thus $`q=c+r-g`$, $`d=c-r`$. By the [column rules](README.md#constraints-on-all-66-columns), each count is at most two, and when one equals two the other equals $g$. Let $h,n$ be the counts in $G$ with zero and three contacts respectively. By [the octad elimination](OCTAD.md) and [triple bound](THIRD.md#the-binary-and-triple-bounds),

```math
3\le h\le7,\qquad \max(0,2h-12)\le n\le\lfloor h/2\rfloor .
```

In $G$ there are $h-2n$ double and $12-2h+n$ single contacts. Among the 54 sites of $`Y\setminus G`$ the counts of one, two and zero contacts are respectively $2h+2n$, $18-h-n$ and $36-h-n$, by the multiplicities of $q$.

There are exactly three sites with $c=2$ and three with $r=2$, since each same-part pair of cycle vertices has one other common neighbour. Exactly $n$ of these six lie in $G$. Consequently $d$ has $6-n$ entries of magnitude two and $12+4n$ units, for a total support of **$`18+3n`$**.

An equivalent signed existence test for this branch follows.

1. Seek 89 normalized rows, indexed by their distinct zero positions. Require fourteen positives per row, reciprocal signs on indexed pairs and dot product 49 on distinct rows. These are the adjacency hypotheses of the [completion argument](https://github.com/1337isnot1337/solved-conjectures/blob/0f5fc83396118211383ef558044f360716ef914c/research/conway-99-seven-code/LIFT.md#a-real-symmetric-completion).
2. Include the nine rows of $T,W$. Require the three initial bullets, the column rules on $c,r,g$ and the above contact counts. These rows determine $F,G,d$.
3. Include the rows at every position of $d$'s support and require $`d^\mathsf T\Sigma d=-36`$. Fill to 89 on any remaining positions, still requiring all the pairwise tests in step 1.

Necessity holds since at most 36 row indices are prescribed before filling to 89. For sufficiency, the completion gives a graph with those normalized rows unchanged. Thus it preserves the input to the scalar test, including every entry used in the quadratic form. It has minimum $178/9$. This argument needs no rows in $F$ for the scalar test and makes no inference from the unrelated [binary incidence rank 89](https://github.com/1337isnot1337/solved-conjectures/blob/4480a4d4a64d9e7940429b6200fd5cc80c02d958/results/conway-99-transport/binary-incidence/README.md).

## Projecting to 21 fixed rows

Take the rows on $`T\cup W\cup G`$. Each of the 60 vertices outside the closed triangle neighbourhood sees two members of $G$. Matched pairs in $G$ already have their sole witness $p$. Each other pair shares $p$ and exactly one more neighbour, necessarily outside the closed triangle neighbourhood, since any point of $F$ sees just one member of $G$. Thus those 60 vertices correspond bijectively to edges of the complete graph on $G$ minus its matching. Remove the six edges used by $W$ to index the other 54 vertices. This accounts for all placements.

Let $K$ consist of these 21 positions and all vertices among the 54 with at least one contact in $W$. Its order is $`s=39+h+n`$. Put $`H=A[K]`$ and $`\rho=12I+2J-H-H^2`$. Once $H$ is given, the unknown sites are the 24 in $F$ and the $36-h-n$ remaining edges on $G$. For each $`i\in G,j\in W`$, exactly $`\rho_{ij}`$ sites of $F$ have the pair of contacts $i,j$. The other unknown sites miss $W$. Each $i$ has two such contacts in $F$, one in each of the first two fibres, while each $j$ has four, two per fibre. To assign the fibres, make each $i$ an edge between its two cycle labels, allowing a loop. Orient the resulting four-regular multigraph on $W$ with two outgoing and two incoming incidences at every point. This is always possible by Euler circuits. The tail and head stand for the contacts in the first and second fibres. In testing further rows all admissible orientations must be allowed.

There is a rank cost for the largest cores. The matrix $`3I-H+J/9`$ is positive semidefinite of rank at most 44. It kills the restriction of $`(A+4I)e_p`$ and of $`q+6u`$, since these vectors are supported on $K$ and killed by the full matrix. They are independent by the entries on $W$. Its kernel therefore has dimension at least $`\max(2,h+n-5)`$. Intersecting with the sum-zero hyperplane gives supported 3-eigenvectors, by positive semidefiniteness of the full matrix. In particular $`h+n>7`$ forces at least $`h+n-7`$ extra independent directions beyond the one from the two displayed relations.

## Failure of separate row extension

**For each of the fourteen pairs $`(h,n)`$ above**, the [data](https://github.com/1337isnot1337/solved-conjectures/blob/2a072e9972af/research/conway-99-rooted/extension/signed-cases.txt) specify 21 fixed signed rows and a common symmetric adjacency $H$ on $K$ with the following properties.

* The 21 rows are pairwise compatible. Every remaining position separately admits a row with one zero, fourteen positives, sum $-70$, reciprocal signs and product 49 against all 21 fixed rows. On $K$ it also respects the prescribed $H$.
* All 99 individual rows obey the five projected equations. The scalar is $-36$ and all entries of $`\rho`$ are nonnegative.
* Even the rows indexed by $K$ cannot all be made pairwise compatible while retaining $H$, regardless of the choice of their other entries.

For the last claim the stored vector $z$ gives $`z^\mathsf T(27I+J-9H)z<0`$. Indeed, if the rows on $K$ were simultaneously compatible with exterior block $B$, their products and row sums would imply $`BB^\mathsf T=\rho`$ and $`B\mathbf1=14\mathbf1-H\mathbf1`$. With $`M=3I-H+J/9`$ these imply

```math
7M=M^2+(J/9-B)(J/9-B)^\mathsf T ,
```

contradicting the negative value. The supplied individual rows need not be reciprocal or have the correct products with one another outside the specified tests.

Run `python3 -I check_rows.py` here with assertions enabled. The [checker](check_rows.py) uses only integer arithmetic. In each record the first line gives $h,n$ followed by the $s$ entries of $z$. The 99 hexadecimal integers thereafter are positive-position masks in row order, low bit first. The vertex order is $a,b,p$, then $C,R,G$, the other points of $K$, the 24 members of $F$, and the remaining sites. The absolute values of the negative forms range from 2 to 146. A SAT search and separate row searches suggested the examples. Verifying them requires no solver.

These are counterexamples to sufficiency of the separate tests, with the core prescribed. They exclude no value of $h,n$ and no path orbit. The open task is to obtain or obstruct a **simultaneous** family across all placements, and the minimum $196/9$ is still possible. [Source checks](SOURCES.md#combining-the-signed-rows-and-the-third-fibre) and computations are author checks only, without independent review or Lean.
