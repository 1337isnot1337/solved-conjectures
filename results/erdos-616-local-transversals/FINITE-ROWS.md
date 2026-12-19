# A finite obstruction for three intersecting rows

This lemma supplies the geometric step in the
[explicit upper bound](PROOF.md) for [Erdős 616](https://www.erdosproblems.com/616).
It uses only splits of the original three rows. The
[earlier limiting argument](https://github.com/1337isnot1337/solved-conjectures/blob/ec74dbb02363778531f9c5e754e4df889b323fe9/research/erdos-hajnal-tuza-local-transversals/COVER.md) used splits of newly constructed
rows and a maximum over all triangles. Keeping the three starting rows
fixed avoids repeatedly taking square roots of the error.

## Lemma

Measure sets in multiples of $`1/t`$ by dividing cardinality by $t$.
A unit has measure one. Write $+$ for disjoint union and use
$`\rho(U,V)=|U\setminus V|`$ for equal-size sets.

Let $X,Y,Z$ be disjoint units. Suppose a family of sets called rows
contains $X+Y,X+Z,Y+Z$, and any two rows meet in measure at least
$`1-\eta`$, where $`\eta\ge0`$. Suppose every split $P+Q$ of any
one of those three starting rows into units admits a unit $L$ disjoint
from it such that $P+L,Q+L$ are rows.

In any such split of $X+Y$, if $`|P\cap Y|\le1/3`$, **every** such $L$
satisfies
```math
 |L\setminus Z|\le1001\eta+1/t.
```
The conclusion is symmetric in the three starting units.

## Creating two rows with the same prescribed exterior

Write $`P=(X\setminus U)+V`$, with $`U\subseteq X,V\subseteq Y`$
of measure $a\le1/3$. Let
$`L=(Z\setminus N_0)+D_0`$, where $D_0$ is outside $X+Y+Z$ and
$`|N_0|=|D_0|=d`$. Comparing $P+L$ with $Y+Z$ gives $d\le a+\eta$.
Put $`b=\min(a,d)`$ and fix a $b$-set $`N\subseteq N_0`$.
We can assume $b>0$.

For $b$-sets $I,J,N$ in $X,Y,Z$ respectively and a $b$-set
$`D\subseteq D_0`$ to be fixed shortly, consider
```math
\begin{aligned}
 T_X &= I+(Y\setminus J)+(Z\setminus N)+D,
 \\ T_Y &= (X\setminus I)+J+(Z\setminus N)+D,
 \\ T_Z &= (X\setminus I)+(Y\setminus J)+N+D.
\end{aligned}
```
Say a set is supported within $c$ if its distance from a row of measure
two is at most $c$. If any one of the three sets is supported within
$c$, all three are supported within $c+\eta$. Indeed compare $T_X$
with the row $`(X\setminus I)+J+L_Z`$ supplied by a split of $X+Y$.
Their intersection is entirely in $`(Z\setminus N)+D`$, so $L_Z$ covers
all but $c+\eta$ of that unit. This gives the claim for $T_Y$ and the
other cases follow by permuting coordinates. We use throughout that
replacing a row by a set supported within $c$ loses at most $c$ in
any intersection.

Choose $`I\subseteq X\setminus U`$ of measure $b$. Split $X+Z$ at
$`(X\setminus I)+N`$ and call the completing unit $L_Y$. Comparing the
row through this part with $P+L$ gives
```math
 1-a-b+|V\cap L_Y|+|D_0\cap L_Y|\ge1-\eta.
```
Thus $`|D_0\cap L_Y|\ge b-\eta`$. Choose a $b$-subset $D$ of
$D_0$ maximizing $`|D\cap L_Y|`$ and keep it fixed from here on.
Then $`|D\setminus L_Y|\le\eta`$. Also $`|L_Y\setminus Y|\le b+\eta`$ by comparison with $Y+Z$.
Choose $J$ so $`Y\setminus J`$ has the greatest possible overlap with
$L_Y$. Then
```math
 \rho((Y\setminus J)+D,L_Y)
 =|D\setminus L_Y|+\max(0,|L_Y\setminus Y|-b)\le2\eta.
```
The split therefore supports $T_Z$ within $2\eta$, and all three sets
within $3\eta$.

## Changing the coordinates

Suppose all three sets for $`(I,J,N)`$ are supported within $c$.
Prescribe **any** $b$-set $I'$ in $X$ disjoint from $I$. Split $X+Z$
at $`(X\setminus I')+N`$. Compare the row through that part with $T_Y$.
The same calculation gives
```math
 1-2b+|J\cap L_Y|+|D\cap L_Y|\ge1-c-\eta,
 \qquad |L_Y\setminus Y|\le b+\eta .
```
Consequently there is a $J'$ with $T_Z$ for $`(I',J',N)`$ supported
within $c+2\eta$, hence all three within $c+3\eta$. This changes one
coordinate as prescribed, keeps a second coordinate fixed, and lets
the third be determined. All permutations work.

Choose $N'$ disjoint from $N$ in one such step. With either $N$ or $N'$
fixed, one can prescribe any $I$, or instead any $J$, in at most two
further steps. Indeed a $b$-set disjoint from both the initial and
desired coordinate exists since $3b\le1$. Thus all triples used below
can be taken with all three sets supported within $12\eta$.

For two such triples put $x,y,z$ equal to the respective coordinate
distances. Comparing $T_X$ for the first with $T_Y$ for the second gives
```math
 1-25\eta\le x+y+(1-b-z)+b.
```
So $`z\le x+y+g`$, with $g=25\eta$, and the two other inequalities hold
as well. For each $I$ choose a triple $`(I,J,N)`$, then one of the form
$`(h(I),J,N')`$. The same $D$ is used throughout. Comparing the two
gives $`|I\cap h(I)|\le g`$, since $z=b,y=0$. Comparing the first
triples for any two inputs, and then the second triples, gives
```math
 |\rho(h(I),h(I'))-\rho(I,I')|\le2g.
```

## Four inputs suffice

Let $`q=\lfloor bt/2\rfloor/t`$. If $q\le20g$ we already have
$`b\le40g+1/t`$. Otherwise fix $I$, put $J=h(I)$ (now a subset of
$X$), take a $q$-set $T$ in $I$ and a $q$-set $W$ outside $I\cup J$
in $X$. This is possible because $3b\le1$. Put
$`V=(I\setminus T)+W`$, $`S=h(V)\cap J`$. Then
$`\bigl||S|-(b-q)\bigr|\le2g`$.

Choose $q$-sets $A,B$ in $`J\setminus I`$ with
$`|A\cap S|\le3g`$ and $`|B\cap S|\ge q-3g`$. Indeed at most $g$ of
$J$ lies in $I$, and both $S$ and its complement in $J$ have size at
least $q-2g$. For $C=A,B$ put $`K_C=(I\setminus T)+C`$.
The two properties of $h$ give
```math
 |h(K_C)\cap C|\le g,\qquad
 |(J\setminus C)\setminus h(K_C)|\le3g,
```
the latter since $`|h(K_C)\cap J|\ge b-q-2g`$. Inside $J$, the
difference $`h(K_B)\setminus h(K_A)`$ contains all but at most $4g$
of $`A\setminus B`$. Its entire measure is at most
$`|A\setminus B|+2g`$, so at most $6g$ of it lies outside $J$.

Within $J$, the overlap of $h(V)$ with $h(K_A)$ exceeds that with
$h(K_B)$ by at least
$`|B\cap S|-|A\cap S|-4g\ge q-10g`$. Outside $J$ the reverse difference
is at most $6g$. This gives an overall difference at least $q-16g$.
But $V$ is at distance $q$ from both $K_A$ and $K_B$, so the difference
is at most $4g$, impossible. We conclude
$`d\le b+\eta\le40g+1/t+\eta=1001\eta+1/t`$.

The one-point term can occur even when all pair intersections are
at least a full unit. Take three disjoint triples and an extra point.
Label the elements of each triple by residues modulo three. For every
choice of three labels summing to zero, use their singletons as the
three coordinates above, and the extra point as $D$. Take all three
resulting rows and the original three pairs of triples. The
[small check](check.py) verifies the pair and split
properties for these 30 rows. This example concerns the lemma alone.
