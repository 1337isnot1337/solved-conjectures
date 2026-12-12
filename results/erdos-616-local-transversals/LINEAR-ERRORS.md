# Propagating the local transversal estimates with linear error

**Partial theorem for [Erdős 616](https://www.erdosproblems.com/616).**
Suppose $`r\ge3`$ and each nonempty subfamily of an $`r`$-uniform family
$`\mathcal F`$ spanning at most $`3r-3`$ vertices has a common point.
For every positive integer $`t`$,

```math
 \tau(\mathcal F)\gt t\quad\Longrightarrow\quad
 r+2\gt (5+10^{-8})t.
```

In particular $`\tau(\mathcal F)\le\lceil (r+2)/(5+10^{-8})\rceil`$.
The [earlier explicit bound](PROOF.md) has $`10^{-28}`$ in
place of $`10^{-8}`$. The construction threshold $`3r\ge16t`$ is
still beyond this argument. [Scope and checks](LINEAR-AUDIT.md) ·
[Issue 1019](https://github.com/1337isnot1337/solved-conjectures/issues/1019)

The main change is how to pass from a list of edges to a statement
about every other edge. We use a pair of representatives of a set of
size $`2t`$. Complementary exclusions then give a comparison with
any other such set. Both comparisons have **linear error**, even if
the outside parts of the representatives have large total size.
The [split lemma](SPLIT-SYMMETRY.md) uses a symmetry across the three
choices of coordinate. The final four edges use only half-size
exchanges and the original local condition.

## 1. A bound on one edge inside a union

Suppose $`\tau\gt t`$ and $`r+2\le(5+10^{-8})t`$. A finite
subfamily suffices. Start with one edge. For each point chosen on
it take an edge missing that point. Continue branching on the
points of each new edge, taking a new edge disjoint from the whole
sequence after each choice up to length $`t`$. Any transversal of
size at most $`t`$ would have to yield a branch of that length and
then supply one further point, which is impossible. Use cardinalities
divided by $`t`$ as measures. A unit has measure one and a plus sign
between sets denotes disjoint union. Any set of measure at most one
is avoided by an edge. Write

```math
 z=(r+2)/t-5.
```

The [minimum-pair argument](PROOF.md#normalization) uses only
$`2r\le11t+1`$ for the preliminary reduction. Thus every three
edges intersect and the smallest pair intersection has measure
$`1+s`$, with $`1/t\le s\le z/3`$. We have $`3/t\le z\le10^{-8}`$.
For four edges with empty intersection, the sum of their measures
less the measure of the union is at most $`5+z`$.

If $`A,B,C`$ have triple intersection of measure at most one, then

```math
 |A\cap(B\cup C)|\le2+z-2s.                                  \tag{1}
```

Indeed choose $`D`$ missing a unit of $`B\cap C`$ containing the triple
intersection. If $`p=|B\cap C|`$, the contribution of $`D`$ to the
excess incidences, on adding it after $`B,C,A`$, is at least
$`2(1+s)-(p-1)`$. The contribution of $`C`$ was $`p`$, which proves (1).

## 2. Representatives and complementary exclusions

A row $`S`$ has measure two. Suppose it comes with a distribution on
edges $`E`$ with the following bounds, where $`E'`$ is an independent
copy. There is no independence assumption within an edge.

```math
 \mathbb E|S\setminus E|\le b_S,\qquad
 \mathbb E|(E\cap E')\setminus S|\le c_S .
```

Put $`h_S=z+2b_S+c_S`$. **Every edge** $`H`$ satisfies

```math
 |S\cap H|\ge1-h_S.                                         \tag{2}
```

To see this, first fix $`E,E'`$. If $`|E\cap E'\cap H|\gt1`$, the
intersection with $`S`$ has measure at least
$`1-|(E\cap E')\setminus S|`$. Otherwise (1) gives
$`|E\cap E'\setminus H|\le 1+z`$, since $`|E\cap H|\ge1`$.
It follows that $`|S\cap H|\ge1-z-|S\setminus E|-|S\setminus E'|`$.
Use the sum of the two error bounds and average.

Here is a comparison with another row $`T`$ satisfying (2) with
error $`h_T`$. Suppose $`\sqrt{6c_S}\le1/50`$. Then

```math
 1-|S\cap T|\le
 3h_T+4h_S+2z+\frac{2b_S}{0.98}+\frac{c_S}{0.98^2}.           \tag{3}
```

We can assume $`d=1-|S\cap T|\gt0`$. Split $`S=P+Q`$ into units with
$`S\cap T\subseteq P`$. Choose $`F,F'`$ missing $`P,Q`$ respectively.
In particular $`F\cap F'`$ is disjoint from $`S`$. The probability that
$`|E\cap F\cap F'|\gt1`$ is at most $`\sqrt{6c_S}`$ by Cauchy–Schwarz.
Indeed $`|F\cap F'|\le r/t\lt6`$ and the sum of squares of the point
probabilities of $`E`$ outside $`S`$, divided by $`t`$, is at most $`c_S`$.

Condition on the complementary event. By (1) and (2),

```math
 |(E\setminus S)\cap F|
 \le |E\cap(F\cup F')|-|E\cap S\cap(F\cup F')|
 \le z+2h_S+|S\setminus E| .
```

Here $`F,F'`$ meet $`S`$ in disjoint parts of measure at least $`1-h_S`$
each. Since $`F`$ misses $`S\cap T`$, the set
$`W=T\setminus(S\cup F)`$ has measure at most $`d+h_T`$. By (2) for $`T`$,

```math
 |E\cap W|\ge d-h_T-z-2h_S-|S\setminus E|.
```

Two independent draws under the conditioning must therefore meet in
$`W`$ in expected measure at least
$`d-3h_T-2z-4h_S-2b_S/0.98`$. This is at most $`c_S/0.98^2`$, giving (3).
The square root was used only to keep a fixed fraction of the choices.

## 3. Three lists

For a triple $`A_1,A_2,A_3`$ put $`U=\bigcup_i A_i`$, let $`q`$ be the
measure of the common intersection and write

```math
 |A_j\cap A_k|=1+a_i,\qquad x_i=a_i-s,\qquad
 w=z+q-\sum_i a_i ,
```

where $`i,j,k`$ are distinct. Throughout this section $`q,a_i\le10^{-4}`$.
Form the three disjoint sets

```math
 G_i=((A_j\cap A_k)\setminus A_i)+(A_i\setminus(A_j\cup A_k)).
```

For the pair $`A_j,A_k`$ take $`n_i=\lfloor(1+a_i-q)/a_i\rfloor`$
disjoint sets of measure $`a_i`$ in $`G_i\cap A_j\cap A_k`$. For each
choose an edge missing the rest of $`A_j\cap A_k`$. Write $`D_i`$ for
a uniform choice from this list, using independent choices across lists.

The triple with $`D_i`$ has empty common intersection. Its first three
edges account for $`3+\sum a_i-q`$ excess incidences. In particular

```math
 |D_i\cap U|\le2+w,\qquad
 |D_i\cap G_i|\le w+2x_i .
```

For the second inequality, the part of $`D_i`$ in $`A_j\cup A_k`$ has
measure at least $`2+2s-a_i`$, and at most $`a_i`$ of it belongs to $`G_i`$.

Write $`d_i=\mathbb E|D_i\cap G_i|`$. Let $`v_i`$ be the expected
overlap of two independent draws of $`D_i`$ outside $`U`$. Then

```math
 v_i\le z-4s+a_i+\frac{(3+z-2s+a_i)a_i}{1-q}
 \le z-4s+4.01a_i\le1.01z+4.01x_i.                       \tag{4}
```

For different list indices use $`A_j,A_k`$ and the two draws. They
have empty intersection. The pair and the parts of the draws inside
its union contribute at least $`1+a_i+2(2+2s-a_i)`$. For equal indices
the exterior has measure at most $`3+z-2s+a_i`$, and
$`n_i\ge(1-q)/a_i`$. This proves (4), using $`z-4s+a_i\ge0`$.

For distinct $`i,j`$ set

```math
 \beta_{ij}=d_i+d_j+(v_i+v_j)/2.
```

The expected overlap outside $`U`$ between their draws is at most
$`\sqrt{v_i v_j}`$. Inside $`U`$ they avoid the triple intersection.
Their overlap outside $`G_k`$ there costs at most $`d_i+d_j`$ in
expectation. Thus

```math
 \mathbb E|D_i\cap D_j\cap G_k|\ge1-\beta_{ij}.              \tag{5}
```

## 4. The starting triangle

Choose $`A_1,A_2`$ a minimum pair and $`A_3`$ avoiding a unit of their
intersection. Thus $`q\le s`$. By (1) applied to $`A_3`$,
$`a_1+a_2\le z+q-2s`$, so $`\sum a_i\le z`$ and $`0\le w\le z-\sum x_i`$.
The list construction applies.

On $`G_k`$ let $`f_i,f_j`$ be the inclusion probabilities for $`D_i,D_j`$
and set $`f=(f_i+f_j)/2`$. Integrals are sums divided by $`t`$. By (5),

```math
 \int_{G_k} f^2\ge1-\beta_{ij},\qquad
 \int_{G_k} f_i\le1+w-d_i+\beta_{ik}.
```

For the second bound deduct the parts in $`G_i,G_j`$ from $`2+w`$,
using (5) for the latter. Choose a unit $`X_k`$ in $`G_k`$ on the
largest values of $`f`$. There is room since the part of $`A_k`$ private
to it within the triple has measure at least $`r/t-2-2z`$.
The integral over $`X_k`$ is at least
$`\int_{G_k} f^2-(\int_{G_k}f-1)_+`$, by reducing the weights $`f`$
to total at most one and then using the top unit. It follows that

```math
 2-2\int_{X_k} f
 \le 2\beta_{ij}+2w-d_i-d_j+\beta_{ik}+\beta_{jk}.           \tag{6}
```

The correction after $`2\beta_{ij}`$ is nonnegative since
$`\beta_{ik}\ge d_i`$ and $`\beta_{jk}\ge d_j`$.

Use $`D_i`$ as representatives for $`R_i=X_j+X_k`$. Summing (6) for
$`X_j,X_k`$ bounds their expected missing measure by

```math
 4\sum_\ell d_\ell+4w+3\sum_\ell v_\ell
 \le16w+20.03\sum_\ell x_\ell+9.09z\le30z .
```

Indeed the two left sides in (6) count the two deficits of $`D_i`$
along with nonnegative deficits of the other draws. The coefficients
on $`v_i,v_j,v_k`$ after expansion are $`3,2.5,2.5`$ respectively.
The expected amount of $`D_i`$ in $`U\setminus R_i`$ is at most $`w+30z`$.
Adding $`v_i`$ bounds the overlap outside $`R_i`$ of two draws.
In the notation of Section 2 we may therefore take

```math
 b_{R_i}=30z,\qquad c_{R_i}=37z,\qquad h_{R_i}=98z.           \tag{7}
```

## 5. Completing any split

Put $`u=230z`$. Split any starting row $`R`$ into units $`P,Q`$.
Choose edges $`H,H'`$ missing $`P,Q`$ respectively. As in Section 2, a
representative of $`R`$ has probability at most $`\sqrt{6\cdot37z}\lt1/50`$
of meeting $`H\cap H'`$ in more than a unit. By (7) there is therefore
a representative $`A`$ with

```math
 |A\cap H\cap H'|\le1,\qquad |R\setminus A|\le31z .
```

Set $`g_Q=|Q\setminus(A\cap H)|`$ and $`g_P=|P\setminus(A\cap H')|`$.
By (2) and (7) each is at most $`129z`$ and their sum at most $`227z`$.
Use $`A,H,H'`$ as a new triple. The common part, of measure $`q`$, is
outside $`R`$. Applying (1) to $`A`$ gives
$`q\le z+g_Q+g_P`$ and also $`|A\cap H|,|A\cap H'|\le1+z+g_Q+g_P`$.
For instance $`A\cap H`$ is disjoint from the part $`P\cap A\cap H'`$.
Applying (1) to $`H`$ gives $`|H\cap H'|\le1+z+g_Q`$.
Consequently

```math
 q,\ a_i,\ a_j\le u,\qquad a_k\le130z ,
```

where $`i,j,k`$ now label $`H',H,A`$ in that order.
Fix a unit $`L`$ in $`H\cap H'`$. It is disjoint from $`R`$.

We claim $`P+L`$ has representatives $`D_i`$ from the new triple, with

```math
 b_{P+L}=12u,\qquad c_{P+L}=18u,\qquad h_{P+L}\le43u.         \tag{8}
```

The other row $`Q+L`$ follows symmetrically with the same $`L`$.
First $`|D_i\cap Q|\le a_i+g_Q\le2u`$. By (2) for $`R`$,

```math
 p=|P\setminus D_i|\le98z+a_i+g_Q\le2u.                     \tag{9}
```

We have $`w+a_i\le z+g_P`$, since $`q+1-g_P\le1+a_j`$.
The portion of $`D_i`$ in $`A`$ has measure at most $`1+w+a_i`$
by deducting the part of $`D_i\cap H`$ outside $`A`$. Of that portion
at least $`1-p-g_P`$ lies in $`P\cap H'`$. So the part private to $`A`$
within this triple costs at most $`p+259z`$.

By (4) and the bounds on $`d_i,d_j`$,

```math
 \beta_{ij}\le3z+2q+2.01(a_i+a_j)\le6.1u .
```

In (5) the set $`G_k`$ consists of the private part of $`A`$ and the
part of $`H\cap H'`$ outside $`A`$. Hence
$`\mathbb E|L\setminus D_i|\le\beta_{ij}+\mathbb E p+259z+130z`$.
Adding the missing measure from $`P`$ gives at most
$`4u+6.1u+389z\le12u`$ as claimed. The mean overlap outside $`P+L`$
is at most $`w+12u+v_i\le18u`$, by (4) and $`w\le z+u`$.
This proves (8).

## 6. Applying the split lemma

Take the three starting rows and the two rows from each split of
a starting row just constructed. For every one of them $`b\le12u`$,
$`c\le18u`$ and $`h\le43u`$. In particular $`\sqrt{6c}\le1/50`$.
By (3) their pairwise intersections have measure at least
$`1-\eta`$ with $`\eta=350u`$.

Rename $`X_1,X_2,X_3`$ as $`X,Y,Z`$, put $`K=X+Y+Z`$ and take
$`a=2\lfloor t/8\rfloor/t`$. Thus $`1/4-2/t\le a\le1/4`$ and
$`a\gt170\eta`$. By the [split lemma](SPLIT-SYMMETRY.md), every
split using an $`a`$-set exchanged between two starting units has its
completion within measure $`6\eta`$ in each direction of the third unit.

Call a unit $`T`$ in $`K`$ a hole if it consists of $`1-a`$ in one of
$`X,Y,Z`$ and $`a`$ in a second, or is one of $`X,Y,Z`$ itself. Every edge
meets $`K\setminus T`$ in at least $`1-\gamma`$, where

```math
 \gamma=43u+6\eta .
```

Indeed apply (2) to the row consisting of the part complementary
to $`T`$ in the split together with the completing unit.

## 7. Four edges

Let $`W`$ have measure $`a`$ in $`X`$. Put $`Q_1=X\setminus W`$ and take
$`Q_2,Q_3`$ of measure $`1-a`$ in $`Y,Z`$ respectively. Write $`Q_4`$ for
the remainder of $`Y+Z`$, of measure $`2a`$. Use holes $`T_j=W+Q_j`$
for $`j=1,2,3`$.

Choose $`E_1`$ missing $`X`$. By (2) and (7) it contains all but $`196z`$
of $`Y+Z`$. For $`j=2,3`$ draw $`E_j`$ independently from (8) for the
row $`S_j`$ corresponding to $`K\setminus T_j`$. Here $`Q`$ in (9) is
$`T_j`$, so $`|E_j\cap T_j|\le2u`$. Put

```math
 B_0=\sum_{j=1}^3 |(K\setminus T_j)\setminus E_j|,\qquad
 B_1=|(E_2\cap E_3)\setminus K|.
```

The expected value of $`B_0`$ is at most $`196z+24u+12\eta`$.
For $`B_1`$, points in $`S_2\cup S_3`$ cost at most $`12\eta`$ outside
$`K`$. The remaining expected overlap is at most $`18u`$ by Cauchy–Schwarz
applied to the point probabilities outside the respective rows. Choose
the draws so that

```math
 B_0+3B_1\le79u+48\eta.                                     \tag{10}
```

The triple intersection of $`E_1,E_2,E_3`$ lies in $`Q_4`$ except for
at most $`4u+B_1`$. As $`3a+4u+(79u+48\eta)/3\lt1`$, choose $`F`$ avoiding
the entire triple intersection and $`W+Q_4`$.

Write $`y_i=|F\cap Q_i|`$ for $`i=1,2,3`$. The three holes give
$`y_i+y_j\ge1-\gamma`$ for distinct $`i,j`$. Since each $`y_j\le1-a`$,
each $`y_i\ge a-\gamma`$. For each $`i`$ use a new hole consisting of
$`Q_i`$ and an $`a`$-set from a different $`Q_j`$ containing at least
$`a-\gamma`$ of $`F`$. Comparing with its complement in $`K`$ gives
$`\sum_{\ell\ne i} y_\ell\ge1+a-2\gamma`$. Thus
$`|F\cap K|\ge3(1+a)/2-3\gamma`$.

In $`K`$ the union of these four edges has measure at most $`3-a+4u`$
since only $`E_2,E_3`$ can meet $`W`$. The excess incidences in $`K`$
alone have measure at least

```math
 6-B_0+3(1+a)/2-3\gamma-(3-a+4u)
 \ge 4.5+2.5a-3\gamma-83u-48\eta\gt5+z .
```

The last inequality uses $`a\ge1/4-2/t`$, $`1/t\le z/3`$,
$`u=230z`$, $`\eta=350u`$ and $`z\le10^{-8}`$.
This contradicts the four-edge bound and proves the theorem.
