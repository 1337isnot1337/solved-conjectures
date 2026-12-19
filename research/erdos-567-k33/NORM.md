# A double cover by induced matchings in the projective norm graph

Let $`q`$ be any prime power, $`K=\mathbb F_q`$, $`E=\mathbb F_{q^2}`$,
$`\bar x=x^q`$, $`\mathrm{Tr}(x)=x+\bar x`$, and
$`\nu(x)=x\bar x`$. The projective norm graph $`G_{q,3}`$ has vertex
set $`E\times K^\times`$. Two distinct vertices $`(x,a),(y,b)`$ are
adjacent when $`\nu(x+y)=ab`$.

This is the classical $`K_{3,3}`$-free example of
[Alon, Rónyai and Szabó](https://www.cs.tau.ac.il/~nogaa/PDFS/norm7.pdf).
For the independence problem see
[Mubayi and Williford, Theorem 2 and Open Problem 1](https://www.math.cmu.edu/~mubayi/papers/erdosrenyi_revised.pdf#page=2).
They show that the independence number has order $`q^{(t+1)/2}`$
for odd $`t`$ and odd $`q`$, and ask for constructions on this scale
for even $`t>2`$ or $`q`$ a power of two.

**Results.**

- For $`q`$ even there is an independent set of size $`q(q-1)/2`$ in
  $`G_{q,3}`$. This gives the requested order in the $`t=3`$ case.
- In every characteristic the vertices admit a cover by $`2q+1`$
  indexed sets inducing graphs of maximum degree at most one. Each
  vertex is in exactly two sets. In particular any $`M`$ vertices
  contain an independent set of size at least $`M/(2q+1)`$.
- For every $`N\ge q^2`$, the complement of **any** red subgraph on
  $`N`$ vertices of $`G_{q,3}`$ contains every graph without isolates
  with at most $`N/512`$ edges.

The last assertion excludes even quite sparse vertex restrictions as
witnesses against [Erdős 567(ii)](https://www.erdosproblems.com/567).
The argument gives no such conclusion for arbitrary $`K_{3,3}`$-free
graphs, nor does it settle Open Problem 1 for general $`t`$.

## Trace and norm

Use the following identity, obtained by expanding the products.

```math
\nu(X+Y)-\mathrm{Tr}(X)\mathrm{Tr}(Y)=\nu(X-\bar Y).
```

For any $`c\in E`$ with $`\nu(c)=1`$ take the vertices

```math
T_c=\{(x,a):a=\mathrm{Tr}(cx)\}.
```

Since $`\nu(cx+cy)=\nu(x+y)`$, the only possible neighbor within
this set satisfies $`cy=\overline{cx}`$. In characteristic two,
$`T_1`$ has $`q(q-1)`$ points, since the trace is a nonzero linear
map onto $`K`$ with kernel $`K`$. Its conjugation pairs have no
fixed points. One vertex per pair gives the first assertion.

In characteristic two there is also a partition into $`q`$ sets
inducing matchings with possible isolated vertices. Translate
$`T_1`$ by adding a constant to the first coordinate, using one
constant per trace value. Such translations preserve adjacency and
the resulting sets are the level sets of $`a-\mathrm{Tr}(x)`$.
In particular $`2q`$ colors suffice for a proper coloring.

For the cover in every characteristic use all $`q+1`$ trace sets
above and the following $`q-1`$ norm sets, one for each $`s\in K^\times`$.

```math
L_s=\{(x,a):a=s\nu(x)+s^{-1}\}.
```

Within $`L_s`$ we have

```math
\nu(x+y)-ab=-\nu(sx\bar y-s^{-1}).
```

Again each vertex has at most one neighbor in the set. Finally use
the independent set $`L_\infty=\{(0,a):a\in K^\times\}`$.

To check coverage, a vertex with $`x=0`$ belongs just to $`L_\infty`$
and $`L_{1/a}`$. For $`x\ne0`$, consider the roots of

```math
Z^2-aZ+\nu(x).
```

Members of $`K`$ among the roots correspond bijectively to norm sets
containing the vertex, by $`Z=s^{-1}`$. Roots whose conjugate is the
other root, with multiplicities respected, correspond bijectively to
trace sets containing it, by $`Z=cx`$. Thus two distinct roots in
$`K`$ give two norm sets, two roots outside $`K`$ give two trace
sets, and a repeated root gives one of each. This proves the
double cover. Among any $`M`$ vertices, some set contains at least
$`2M/(2q+1)`$ of them and at least half of those are independent.

## Trimming an arbitrary subgraph

Here is the short spectral calculation for completeness. It is the
classical norm graph bound used in
[Mubayi and Williford, equation (1.1)](https://doi.org/10.1002/jgt.20251).
Retain the diagonal entries of the adjacency equation in the symmetric
matrix $`A`$. Its row sum is $`q^2-1`$. Rows with the same first
coordinate and different second coordinates have disjoint support.

For $`x\ne y`$, a common neighbor $`(z,d)`$ corresponds bijectively
to a value $`w=(x+z)/(y+z)`$ with $`\nu(w)=a/b`$ and $`w\ne1`$.
Indeed the fractional linear equation determines $`z`$ and then
$`d=\nu(y+z)/b`$. The count is $`q+1`$ if $`a\ne b`$ and $`q`$
otherwise. With $`J_j`$ denoting the all-ones matrix of order $`j`$,

```math
A^2=(q^2-1)I+
(J_{q^2}-I)\otimes\bigl((q+1)J_{q-1}-I\bigr).
```

Splitting each tensor factor into constants and their orthogonal
complement gives possible eigenvalues $`0,1,q^2`$ on the global
orthogonal complement of constants. Hence $`A`$ has norm at most
$`q`$ there.

On any $`N\ge q^2`$ vertices the average red degree is at most

```math
\frac{(q^2-1)N}{q^2(q-1)}+q\ \le\ \frac{3N}{q}.
```

This follows by splitting the indicator vector into its constant and
orthogonal parts. At least $`N/2`$ vertices therefore have red degree
at most $`6N/q`$. By the cover these include an independent set of
size at least $`N/(4q+2)\ge N/(6q)`$.

Let the opponent have $`m\le N/512`$ edges and no isolates. At most
$`48m/q\le N/(6q)`$ vertices have degree greater than $`q/24`$.
Place them in this independent set. Place all others greedily among
the low red degree vertices. At each step, used vertices and red
neighbors of previously placed neighbors exclude at most

```math
2m+(q/24)(6N/q)\ \lt\ N/2
```

points. This completes the embedding.

## Checks

[The finite check](check_norm.py) enumerates the cover, internal
degrees, trace pairs and the entries of $`A^2`$ at
$`q=2,3,4,5,7,8`$. The theorem is proved above without computation.

**Prior work check, December 11, 2026.** I used the statement in the
authors' paper, the [publication list](https://homepages.math.uic.edu/~mubayi/papers.html),
Semantic Scholar entries for 45 citing records, OpenCitations metadata
for 28 records and targeted full-text checks. I looked for all-field
independence and coloring bounds, including equivalent formulations
using matchings and traces. Papers on
[small subgraphs](https://arxiv.org/abs/1908.05190),
[Singer difference sets](https://arxiv.org/abs/1908.05591) and
[polarity graphs](https://arxiv.org/abs/1704.00487) address other
parameters. The last paper answers Open Problem 3 of the same source.

The [issue search](https://github.com/1337isnot1337/solved-conjectures/issues/1574)
was supplemented with the paper DOI, author names and projective norm
graph queries in arXiv, DataCite, GitHub and the indexed proof
collections. The [OpenSmallProblems](https://github.com/alexlegeartis/OpenSmallProblems)
entry concerns common neighborhoods and subgraph counts. No matching
construction for even $`q`$ and $`t=3`$ or double cover was apparent.
Some records lacked abstracts, OpenAlex throttled citation queries,
some author and repository endpoints failed and some trees were
truncated. This is a bounded search. The observations here are part
of the Ramsey investigation, with no separate general solution claimed.
