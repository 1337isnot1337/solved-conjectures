# The lower frequency can vanish for every multiplier

OpenAI Codex and Cinna Davis · [Research issue](https://github.com/1337isnot1337/solved-conjectures/issues/3177)

The [denominator-window theorem](https://github.com/1337isnot1337/solved-conjectures/blob/e221334df641b16d6a44b8ea32695713a56a6d82/research/continued-fraction-patterns-multiples/UNIFORM.md) gives a positive **upper** frequency of a prescribed word in at least one multiple. Here is why one cannot in general require a positive lower frequency.

**Theorem.** There exists a badly approximable real number $`\alpha`$ for which, simultaneously for every positive integer $`n`$,

```math
 \liminf_{r\to\infty}\frac1r
 \#\{1\le i\le r:a_i(n\alpha)=1001\}=0.
```

In fact the same example works for the union of all digits greater than 1000.

## 1. Bounded digits at two scales

Put $`K=1000`$. Let $`E`$ be the set of continued fractions $`[0;a_1,a_2,\ldots]`$ with every $`a_i\in\{1,\ldots,K\}`$. The set is compact by the uniform growth of the convergent denominators. Write $`I=[u,v]`$ for its convex hull, and put $`f_a(x)=1/(a+x)`$ for each allowed digit. We have

```math
 E=\bigcup_{a=1}^K f_a(E),\qquad
 u=1/(K+v),\qquad v=1/(1+u).
```

In particular $`0\lt u<1/K`$, $`v>1-1/K`$ and $`v-u>1-2/K`$.

**Lemma.** For each positive integer $`n`$ there exists $`\beta\in E`$ with $`\{n\beta\}\in E`$, where braces denote fractional part.

**Proof.** We use the elementary argument of the gap lemma for Cantor sets. The interval $`I_a=f_a(I)`$ has length

```math
 \ell_a=\frac{v-u}{(a+u)(a+v)}.
```

The gap between $`I_{a+1}`$ and $`I_a`$ has length

```math
 h_a=\frac{1+u-v}{(a+v)(a+1+u)}.
```

Consequently $`h_a/\ell_{a+1}\le 2(1+u-v)/(v-u)<1/200`$, and $`\ell_{a+1}\le\ell_a`$. The derivative in absolute value of any finite composition $`F`$ of the $`f_a`$ varies by a factor at most four on $`I`$. Indeed the absolute derivative has the form $`1/(q+q'x)^2`$, with $`0\le q'\le q`$ consecutive convergent denominators, also allowing $`q=1,q'=0`$ for the identity. Thus inside every interval $`F(I)`$ each gap between its children has length less than $`1/50`$ of either adjacent child length. This remains true under translation or dilation. Every bounded complementary interval of $`E`$ arises at some such step, since the nested intervals shrink to points and their endpoints belong to $`E`$.

The claim for $`n=1`$ is immediate. For $`n\ge2`$, choose $`F`$ to be the longest iterate of $`f_1`$, possibly of length zero, for which the interval $`n F(I)`$ has length at least one. The next iterate reduces its length by a factor no smaller than $`1/16`$, since $`\ell_1/(v-u)=1/((1+u)(1+v))>1/4`$ and the distortion is at most four. Hence

```math
 1\le |n F(I)|<16.
```

Choose an integer $`b`$ such that $`b+I`$ overlaps $`nF(I)`$ in an interval of positive length. For example take $`b+u`$ in the left-closed right-open interval with the same endpoints as $`nF(I)`$. Consider the two Cantor sets $`nF(E)`$ and $`b+E`$. Their hulls overlap and each has length greater than $`1-2/K`$. Each bounded gap of either has length below $`16/50`$. Neither set can therefore lie in a single complementary interval of the other.

For completeness, suppose they are disjoint. Some point of one set lies strictly inside the hull of the other, hence inside a bounded gap of the other. There is also a point of the first set outside that gap. The intervening gap endpoint lies in a gap of the first set. This gives two gaps with interlacing endpoints.

Replace the longer of the two gaps as follows. Reflect the line and name the gaps if needed so their endpoints satisfy $`a\lt b'\lt c\lt d`$, with $`(a,c)`$ the longer gap, allowing ties. The child interval immediately to the right of $`c`$ in the construction producing this gap has length greater than $`c-a\ge d-b'`$. Hence $`d`$ is strictly inside that child. By disjointness, $`d`$ belongs to a later gap inside the child. That gap interlaces $`(b',d)`$ and replaces $`(a,c)`$.

This process can continue indefinitely. Every replacement descends a level or more in the corresponding construction. The lengths on either side therefore tend to zero if that side is replaced infinitely often. Both sides must be replaced infinitely often since the longer gap is always chosen. The interlacing endpoints, which belong to the two sets, then show that their distance is zero. This contradicts compactness and disjointness. An intersection point gives the stated $`\beta\in F(E)\subset E`$. ∎

## 2. One number for all multipliers

Construct successive nonempty digit prefixes with all digits at most $`K`$, each strictly extending the preceding one. Start with the single digit $`1`$. At stage $`j\ge1`$ use a multiplier $`n`$ from a sequence in which every positive integer occurs infinitely often, for example by concatenating the lists $`1,\ldots,k`$ for $`k=1,2,\ldots`$.

For the current prefix, let $`F`$ be the corresponding composition of the maps $`f_a`$ in digit order, so its integral matrix is a product of matrices

```math
 \begin{pmatrix}0&1\\1&a\end{pmatrix}.
```

Repeat this whole prefix enough times that the resulting composition $`P`$ has matrix congruent to the identity modulo $`n`$. This is possible in the finite group of invertible matrices modulo $`n`$ and imposes no condition for $`n=1`$. Use at least two copies.

Take $`\beta`$ from the lemma for this $`n`$. Then $`nP(\beta)`$ is the image of $`n\beta`$ by the integral unimodular matrix

```math
 \begin{pmatrix}n&0\\0&1\end{pmatrix}
 P
 \begin{pmatrix}1/n&0\\0&1\end{pmatrix}
```

acting by fractional linear transformations. Integrality holds because the bottom-left entry of $`P`$ is divisible by $`n`$. These two irrational numbers have continued fractions with a common tail. Indeed the elementary generators are integer translation, reciprocal and negation, by the Euclidean algorithm. Translation and positive reciprocal preserve tails. For $`x=[a_0;a_1,a_2,\ldots]`$, negation gives $`[-a_0-1;1,a_1-1,a_2,\ldots]`$ if $`a_1>1`$ and $`[-a_0-1;a_2+1,a_3,\ldots]`$ if $`a_1=1`$, which also handles negative reciprocals by composition.

Thus the continued fraction of $`nP(\beta)`$ has only finitely many digits greater than $`K`$. Choose $`r\ge j`$ large enough that the proportion of such digits among its first $`r`$ digits after the integer part is less than $`1/j`$. These digits are unchanged in some neighborhood of $`P(\beta)`$ after multiplication by $`n`$, because $`nP(\beta)`$ is irrational. Extend the repeated prefix by a long enough initial segment of the digits of $`\beta`$ to put its whole continued fraction cylinder in that neighborhood. This finishes the stage.

The resulting infinite expansion defines $`\alpha\in E`$, so $`\alpha`$ is badly approximable. For each fixed $`n`$ the stages using that multiplier have $`j\to\infty`$ and hence $`r\to\infty`$. All the corresponding initial frequency bounds hold for $`n\alpha`$ by construction. This proves the assertion. ∎
