# Cap witnesses at every induced square

This is a restriction on all squares in a hypothetical Conway graph. Use the [square notation](README.md). We also use [mxym's definition of a marked corner](https://github.com/mxym/math/blob/08aa76b1bf8930a5745eb02af9cf49525ec1d5f9/research/conway-99/unpublished-neighbor-sieve/four-cell-choice.md). The [six-profile result](https://github.com/mxym/math/blob/08aa76b1bf8930a5745eb02af9cf49525ec1d5f9/research/conway-99/unpublished-neighbor-sieve/square-profiles.md) gives a choice of square with at most one mark. The [last section of the same note](https://github.com/mxym/math/blob/08aa76b1bf8930a5745eb02af9cf49525ec1d5f9/research/conway-99/unpublished-neighbor-sieve/square-profiles.md#a-square-cannot-have-a-marked-two-step-path-at-every-corner) already rules out four marks at any square. We use this fact and give a short check with the counting formula needed below. The forest and edge estimates need no choice of square.

Let $`h`$ count edges between opposite caps. Among the forty ordinary boundary sites let $`U`$ consist of those seeing exactly one cap and $`L`$ of those seeing exactly two. Write $`\ell=|L|`$ and let $`E`$ count the edges spanned by $`U\cup L`$.

**Theorem.** There are at most three marked corners. The graph on $`U\cup L`$ is a forest. Its edge count satisfies all the following bounds.

| Opposite cap edges | Marked corners | Upper bound on edges |
| ---: | --- | ---: |
| 0 | 0 | 6 |
| 0 | 1 | 4 |
| 0 | 2 adjacent | 2 |
| 0 | 2 opposite | 3 |
| 0 | 3 | 1 |
| 1 | 0 | 2 |
| 2 | 0 | 0 |

Moreover, with $`c=(F-6I)\mathbf1`$, the 51 exterior vertices give the exact count

```math
c^\mathsf T F c=224+8h+4\ell+2E .
```

In particular this number is at most 240, with equality exactly for two opposite cap edges. At a square chosen by the six-profile result it is at most 236. Neither this condition nor the forest is sufficient to construct a graph.

## The witnesses

Consecutive caps cannot be adjacent since each already forms a triangle with its two incident corners. An ordinary site cannot see a cap incident to its own corner for the same reason. It therefore sees at most two caps. For a cap and either nonincident corner there must be two common neighbors. One is on the square. The second is the opposite cap if adjacent, and otherwise is an ordinary site in that corner's fiber. Each unpaired cap thus has two ordinary witnesses, one in each of the two other fibers. A paired cap has none. This gives

```math
|U|=8-4h-2\ell .
```

The two caps of a double witness share a corner opposite its fiber. This is precisely a mark at that corner. For each such pair there can be only one double witness since the corner is already a common neighbor. In particular $`h\ell=0`$ since the unpaired caps, if any, are opposite when $`h=1`$.

An ordinary site has one ordinary mate at its own corner. It requires one, two and one further common neighbors respectively with the next, opposite and previous corners, after counting its own corner. Each adjacent cap supplies two of these four incidences. A double witness therefore has no other ordinary neighbor besides its mate. It uses both available cap incidences in its fiber, so that mate sees no cap. This proves that $`L`$ is isolated in the graph under consideration. An ordinary site seeing $`j`$ caps has $`8+j`$ exterior neighbors, by subtracting one corner, one mate, its $`j`$ caps and $`4-2j`$ further ordinary neighbors from fourteen. An unpaired cap has ten exterior neighbors, a paired one eleven.

There is no triangle in $`U`$. Two sites in the same fiber could only form a triangle through their own corner. If two sites in adjacent fibers are adjacent, they must share a cap. Indeed for fibers at $`i,i+1`$, indexed cyclically, the site at $`i`$ already sees its own corner and this second site among the neighbors of corner $`i+1`$. Its one cap cannot meet either $`i`$ or $`i+1`$, and the same applies to the other site. This forces the cap opposite the side $`i,i+1`$, again fixing the triangle through that edge. Any three distinct fibers contain an adjacent pair.

## A count on selected witnesses

For an induced graph $`K`$ with $`r`$ vertices, $`e`$ edges and internal degrees $`d_i`$, put $`b_x=|N(x)\cap K|`$ at sites outside it. Use the [exterior count also recorded by worker c9911](https://github.com/1337isnot1337/solved-conjectures/blob/efa00087ed9ab724ffe0a8a8c6fbf8f6898db2e6/research/conway-99-induced-flags/README.md#exterior-count)

```math
\sigma(K)=\sum_{x\notin K}\frac{(b_x-1)(b_x-2)}2
 =99+r^2-16r+e-\sum_{i\in K}\binom{d_i}2 \ge 0 .
```

Indeed the sum of $`b_x`$ is $`14r-2e`$ and the sum of their binomial pairs is $`r(r-1)-e-\sum_i\binom{d_i}2`$. This also verifies the earlier four-mark obstruction directly. The four corners, four caps and four double witnesses would have 24 edges and four vertices of each degree 3, 4 and 5. The displayed quantity would be $`-1`$.

Choose any $`Y\subseteq U`$. Let $`s=|Y|`$, let $`a`$ be the number of edges in $`Y`$ and put $`p=\sum_{y\in Y}\binom{d_Y(y)}2`$. Let $`b`$ count pairs of sites of $`Y`$ in the same fiber and $`t`$ pairs seeing the same cap. Take $`K`$ on the four corners, four caps and $`Y`$. Then $`r=8+s`$ and $`e=12+h+2s+a`$. The contributions to the degree binomials from the three sets are

```math
24+4s+b,\qquad 4+2s+4h+t,\qquad s+4a+p .
```

For the second term, a paired cap has degree three with no contacts in $`Y`$. The last term uses the degrees $`2+d_Y(y)`$. Each omitted double witness sees its own corner and two caps, contributing one to the outside sum. Therefore

```math
\ell\le \sigma(K)=19+s^2-5s-3h-3a-b-t-p .
```

When $`s=8`$, the 51 exterior vertices alone contribute at least ten. They have a total of $`4\cdot10+8\cdot9=112`$ contacts with $`K`$. Use $`(j-1)(j-2)/2\ge j-2`$ for integer $`j`$.

### No cycles

A shortest cycle in $`U`$ would be chordless. Taking its vertices for $`Y`$ gives $`p=a=s`$. Each fiber and cap can account for at most two witnesses, so both $`b,t`$ are at least $`\max(0,s-4)`$. At lengths four through eight, the resulting upper bounds on $`\sigma`$ are respectively $`-1,-3,-3,-1,3`$. At eight this contradicts the lower bound ten. We have already excluded triangles.

### Edges

Use $`Y=U`$.

* For $`h=\ell=0`$ we have $`s=8`$, $`b=t=4`$. Seven edges would give $`p\ge6`$, since $`\binom d2\ge d-1`$. Hence $`\sigma\le 8`$, impossible.
* For $`h=1`$ we have $`s=4`$, $`b=0`$, $`t=2`$. Three edges would give $`p\ge2`$ and $`\sigma\le-1`$. For $`h=2`$ there are no ordinary witnesses.
* For two marks we have $`s=4`$, $`b=2`$. If the marks are adjacent then $`t=1`$. Three edges would give $`p\ge2`$ and $`\sigma\le1`$, less than two. For opposite marks the forest bound suffices. For three marks there are just two single witnesses.
* For one mark we have $`s=6`$, $`b=3`$ and $`t=2`$. If $`a\ge5`$ then $`p\ge 2a-6`$. The inequality $`1\le20-3a-p`$ forces $`a=5`$, $`p=4`$ and $`\sigma=1`$. Thus $`d_Y`$ is one or two everywhere, with two leaves. No outside point other than the omitted double witness has more than two contacts with $`K`$.

Take a leaf $`y`$ in the last case. It has degree three in $`K`$. Its three neighbors there are a corner, a cap and another single witness, of internal degrees at most six, four and four respectively. Count the common neighbors of $`y`$ with all the other 13 sites of $`K`$, retaining only common neighbors outside $`K`$. The total is

```math
2\cdot 13-\sum_{u\in N_K(y)}d_u \ge 12.
```

But the leaf has eleven outside neighbors. None is the double witness, and each sees at most one site of $`K`$ besides the leaf. This contradiction finishes the edge bounds.

## Reading the forest edge count from the 51 vertices

Only the edge count is asserted to be determined here. The same calculation works for any valency $`k`$ with common-neighbor parameters one and two. Let $`f`$ indicate the four caps on the boundary, $`D`$ be the boundary adjacency, $`B`$ the contact matrix from the boundary to the exterior and $`V`$ the corner incidence. Then

```math
c=B^\mathsf T f=(F-(k-8)I)\mathbf1,\qquad
\mathbf1^\mathsf T c=4(k-4)+2h,\qquad
c^\mathsf T c=4k-2\ell.
```

The first formula counts two contacts per corner, with each adjacent cap counted twice. The second uses the cap degrees. The third follows from the first moment and $`\sum_z\binom{c_z}{2}=8-h-\ell`$, since adjacent-side caps share their corner and possibly a double witness, while opposite caps have no common site inside the boundary. Compare the [earlier exterior identities](https://github.com/mxym/math/blob/08aa76b1bf8930a5745eb02af9cf49525ec1d5f9/research/conway-99/unpublished-neighbor-sieve/square-exterior.md).

Put $`g=Df`$ on the entire boundary, including the caps. It is one on paired caps and on $`U`$, two on $`L`$, zero elsewhere. In particular

```math
\mathbf1^\mathsf T g=8-2h,\qquad
g^\mathsf T g=8-2h+2\ell,\qquad
g^\mathsf T f=2h,\qquad
g^\mathsf T Dg=2h+2E .
```

Use the cross and boundary blocks of the graph equation, together with $`VV^\mathsf T f=2(\mathbf1+f)`$. This gives

```math
B^\mathsf T g=8\mathbf1-c-Fc,\qquad
Bc=6\mathbf1+(k-4)f-g-Dg .
```

Evaluate $`g^\mathsf T Bc`$ with each formula and substitute the scalar counts. The result is

```math
c^\mathsf T F c=28(k-6)+2(18-k)h+4\ell+2E .
```

At $`k=14`$ this is the claimed identity. Both $`h`$ and $`\ell`$ are determined by the first two moments of $`c`$.

### Keeping four separate contact columns

Suppose $`h=\ell=0`$. Write $`P`$ for the four-by-four corner-cap incidence, $`C`$ for the exterior-by-cap incidence, $`B_o`$ for the ordinary rows of $`B`$, $`D_o`$ for the ordinary adjacency and $`Z`$ for the ordinary-by-cap incidence. The four columns of $`Z`$ now indicate disjoint pairs. They give the following refinement.

```math
C^\mathsf T F C=(2k-12)J-(k-6)I+Z^\mathsf T D_o Z.
```

Indeed $`X=B_o^\mathsf T Z=2J-C-FC`$ and $`C^\mathsf T C=(k-4)I+2J-P^\mathsf T P`$. Since the ordinary corner incidence $`V_o`$ satisfies $`V_o^\mathsf T Z=J-P`$, the ordinary-to-cap block of the graph equation gives

```math
X^\mathsf T C
 = 4J-Z^\mathsf T Z-Z^\mathsf T D_o Z-(J-P)^\mathsf T P
 = 2J-2I+P^\mathsf T P-Z^\mathsf T D_o Z .
```

Substituting the expression for $`X`$ proves the formula. At valency fourteen the diagonal entries are eight or ten. After subtracting $`16J-8I`$, the diagonal counts twice the edges within each pair and each off-diagonal counts edges between two pairs. Thus a proposed contact labeling on the exterior must admit a partition of a forest with the stated edge budget. This extra information alone does not recover the remaining ordinary contacts.

### Checks and limits

The arguments above are analytic. [The control program](controls.py) checks both moment formulas using actual contacts on graphs with valencies 4 and 22. It does not apply the valency-14 inequalities to these other parameters. In particular the 12-site exclusion uses the order 99. No hypothesis on automorphisms, the Seidel rank, or the shortest vectors of either lattice is needed.
