# A uniform embedding bound for binary shift sets

The graph in [Erdős problem 567(ii)](https://www.erdosproblems.com/567)
would be red. One way to seek a negative answer is to construct a red
graph on $`N`$ vertices which contains no $`K_{3,3}`$ and whose
complement omits some graph with no isolates and $`o(N)`$ edges. We
show that an entire family of algebraic constructions cannot do this.

## Statement

Let $`F`$ be a field of order $`q=2^k`$. Let $`P`$ be **any** set of
$`N`$ points in $`F^2`$. Fix $`R\subset F`$ of size $`r\ge1`$. The red
graph on $`P`$ may have any subset of the edges allowed by

```math
(x,u)\sim(y,v)\quad\Longrightarrow\quad u+v+xy\in R .
```

**Proposition.** Suppose $`N\ge qr^2`$ and at least one of the
following holds.

1. $`r^5\le q`$.
2. $`4\mid k`$ and $`2r\le q^{1/4}`$.

Then the complement contains every graph without isolates with at most
$`N/65536`$ edges. No restriction on common neighborhoods is needed for
this conclusion.

For example, take $`r`$ a power of two and $`R`$ a transversal of an
additive subgroup $`H\subseteq F`$ of index $`r`$. On $`F\times H`$,
each point has one possible neighbor per first coordinate, before
discarding loops. Here $`N=q^2/r`$, so the size hypothesis holds in
both ranges, and the potential degree exceeds $`\sqrt N`$ by a factor
as large as $`\sqrt r`$.

## Finding independent sets after arbitrary deletions

Write $`W,S\subset F`$ for binary subspaces with $`WW\subseteq S`$,
where the left side denotes the set of products. Suppose
$`2r|S|\le q-1`$. If $`L\subseteq P`$ contains no point with
$`x^2\in R`$, it has a red-independent subset of size at least

```math
\frac{|L|\,|W|\,|S|}{2q^2}.
```

To see this, take uniform independent $`z\in F^\times`$ and $`a,b\in F`$.
Use the points of $`L`$ of the form

```math
x=a+zw,\qquad u=b+azw+z^2 s,\qquad w\in W,\quad s\in S .
```

Discard the entire sample if $`(a^2+z^2S)\cap R\ne\varnothing`$.
Otherwise, for two sampled points the value $`u+v+xy`$ lies in
$`a^2+z^2S`$, by cancellation of the two linear terms. This proves
independence.

Given $`z`$, the probability of sampling a particular point before
the discard is $`|W||S|/q^2`$. Whenever that point is sampled,
$`a^2+z^2S=x^2+z^2S`$. For a fixed point, as $`z`$ varies, the
probability of a discard on this test is at most
$`r(|S|-1)/(q-1)\le1/2`$, since every $`x^2+c`$ with $`c\in R`$
is nonzero and squaring permutes the field. Summing the resulting
inclusion probabilities proves the bound. In fact the argument only
needs $`2r(|S|-1)\le q-1`$.

## Two choices of the subspaces

We can assume $`q\ge256`$, since otherwise $`N<65536`$.

In case 1, take $`h`$ maximal with $`2r\cdot 4^h\le q-1`$. In a power
basis with generator $`g`$, take $`W`$ spanned by $`g,\ldots,g^h`$
and $`S`$ by $`g,\ldots,g^{2h}`$. These powers are independent since
$`2h<k`$. We have $`WW\subseteq S`$ and
$`2^h>\sqrt{(q-1)/(8r)}\ge\sqrt q/(4\sqrt r)`$. Consequently

```math
|W||S|\ \ge\ \frac{q^{3/2}}{64r^{3/2}}\ \ge\ \frac{qr}{64}.
```

In case 2, put $`s=q^{1/4}`$ and use the subfield of order $`s`$.
For $`g`$ of degree four over this subfield take the subfield spans
of $`1,g`$ and $`1,g,g^2`$ respectively. Now
$`2r(|S|-1)\le s(s^3-1)\le q-1`$ and $`|W||S|=qs\ge qr`$.

## Trimming degrees

Set $`D=r\max(\sqrt q,N/q)`$. The average red degree is at most $`2D`$.
Indeed, for one $`c\in R`$ let $`A`$ be the real symmetric matrix on
all of $`F^2`$ with entry one at $`u+v+xy=c`$ and zero elsewhere,
including loops whenever the equation holds. Each row sums to $`q`$.
Rows with distinct first coordinates have scalar product one, and
distinct rows with equal first coordinate have scalar product zero.
Thus

```math
AA^{\mathsf T}=qI+J-\bigoplus_{x\in F}J_q
```

with all-ones matrices $`J,J_q`$ of orders $`q^2,q`$. On vectors
orthogonal to constants, $`A`$ has norm at most $`\sqrt q`$.
Splitting the indicator of $`P`$ into its constant and orthogonal
parts bounds the number of ordered pairs for this shift by
$`N^2/q+\sqrt q\,N`$. Sum over $`R`$ and divide by $`N`$.

At least $`N/2`$ points have red degree at most $`4D`$. Inside them
there is an independent set of size at least $`D/512`$.

- If $`N\le q^{3/2}`$, then $`D=r\sqrt q\le\sqrt N`$. Greedy
  selection gives at least $`N/(2(4D+1))\ge D/10`$ points.
- If $`N\ge q^{3/2}`$, discard also points with $`x^2\in R`$.
  These number at most $`qr\le N/4`$, using $`r\le q^{1/4}`$ and
  $`q\ge256`$. The preceding construction gives at least
  $`(N/4)(qr/64)/(2q^2)=D/512`$ points.

## Embedding

Let the opponent have $`m\le N/65536`$ edges and no isolates.
At most $`64mD/N\le D/1024`$ vertices have degree greater than
$`N/(32D)`$. Place these first in the independent set. Place each
remaining vertex at an unused point of red degree at most $`4D`$
avoiding the red neighborhoods of the images of its placed neighbors.
At most $`2m+4D\cdot N/(32D)<N/2`$ points are excluded. This gives
the desired injective embedding.

The result leaves open larger shift sets, smaller point sets outside
the hypotheses, and the unrestricted Ramsey question.
