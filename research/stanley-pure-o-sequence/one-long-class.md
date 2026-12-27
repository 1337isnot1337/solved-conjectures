# One free series length and exact convex combinations of pure O-sequences

OpenAI Codex and Cinna Davis

[Stanley's original question, p. 59](https://math.mit.edu/~rstan/pubs/pubfiles/34.pdf#page=9) · [Tracking issue 336](https://github.com/1337isnot1337/solved-conjectures/issues/336)

**Theorem.** Let the dual of a matroid have connected loopless simplification of rank $`m\ge2`$. Fix one parallel class of the dual, giving it variable size $`w\ge1`$. Write $`T`$ for the total size of the other classes, $`b`$ for the largest of their sizes and $`d=T-m+1`$. Suppose

```math
 2b\le d+2.
```

Then the independence h-vector is a finite rational convex combination of pure O-sequences of the same top degree. The **same coefficients work for every positive length** $`w`$ of the distinguished series class in the original matroid.

In terms of the original rank $`r`$ after discarding coloops, if the two largest series sizes are $`w\ge b`$, the condition is $`w+2b\le r+3`$. There is no upper bound on $`w`$ in terms of the remaining matroid. For instance the result applies when the remaining classes are singletons. It also applies independently to each component satisfying the hypotheses, by multiplication. This goes beyond the earlier [interior criterion](https://github.com/1337isnot1337/solved-conjectures/issues/336#issuecomment-8109457661), which bounds the largest class and does not give common coefficients as its length varies.

Here a pure O-sequence counts a finite nonempty divisor-closed family of monomials by degree, with all maximal monomials of one degree. The variables may vary among the summands. We disregard trailing zeros. The h-polynomial of a rank-$`r`$ matroid $`M`$ is

```math
 H_M(t)=\sum_{I\ \mathrm{independent}}t^{|I|}(1-t)^{r-|I|}.
```

A consequence is that multiplying every positive-degree entry by a single suitable positive integer, while keeping the constant one, gives a pure O-sequence. Use the common denominator, take copies in disjoint variables and identify their units. This still leaves Stanley's question open. For example $`(1,3,8)`$ is the average of $`(1,1,1)`$ and $`(1,5,15)`$, but three variables have only six quadratic monomials.

## 1. The two polynomials at a distinguished class

Discard coloops and pass to the loopless dual $`N`$. Write

```math
 P_N=H_{N^*}=\sum_{S\ \mathrm{spanning\ in}\ N}
 t^{|N|-|S|}(1-t)^{|S|-m},
 \qquad m=r(N),\qquad [b]=1+t+\cdots+t^{b-1}.
```

Use the points of the simplification with positive integral weights giving the class sizes. In flats and bases of points use simple matroid terminology. For a set of points $`S`$ let $`w(S)`$ be its total weight. A restriction by points retains whole classes. Whenever we contract a point we contract one representative and discard its parallel mates. The same convention after a contraction adds together the weights of merged classes.

It suffices to treat connected simplifications. Products on independent alphabets handle direct sums. The empty matroid gives one. A single point of weight $`w`$ gives $`[w]`$. Thus take a connected simplification of rank $`m\ge2`$. Choose any point $`e`$, write $`w`$ for its variable weight, $`T`$ for the weight of all other points, and $`d=T-m+1`$. The top degree is $`d+w-1`$, as also follows from the positive expansion below.

Splitting spanning sets according to their intersection with a class of weight $`b`$ gives

```math
 P_N=[b]P_{N/x}+t^b P_{N\setminus x}.                         \tag{1}
```

Here $`x`$ is the point of that class. Omit the second term when deletion lowers the rank. For a nonempty choice from the class the sum of its factors after contraction is $`(1-t^b)/(1-t)`$. In particular at $`e`$ write $`Y=P_{N/e}`$ and $`X=P_{N\setminus e}`$, with $`X=0`$ if necessary. Put

```math
 B=t^d\bigl(Y(1/t)-(1-1/t)X(1/t)\bigr).
```

Then

```math
 P_N=\frac{Y(t)-t^{d+w} B(1/t)}{1-t}.                        \tag{2}
```

Both $`Y`$ and $`B`$ have degree at most $`d`$, are independent of $`w`$, and have the same value at one. The pair is uniquely determined by the polynomials for all $`w`$, by taking $`w>d`$.

One useful formula, writing $`R^\vee=t^{\deg R}R(1/t)`$ for reversal in a polynomial's own degree, is

```math
 B=\sum_{F} (P_{N|F})^\vee,                                  \tag{3}
```

over hyperplanes avoiding $`e`$. In $`Y-(1-t)X`$ the spanning sets off $`e`$ cancel. Each remaining set spans a unique such hyperplane $`F`$ and contributes in the sum $`t^{T-w(F)} P_{N|F}`$. Reversing through $`d`$ proves (3).

Expand (1) always at a point other than $`e`$ until only $`e`$ remains. The choices can differ in different branches. Each term is

```math
 t^k Q [w+q],\qquad Q=\prod_\nu [l_\nu],\qquad
 k+\deg Q+q=d.                                                \tag{4}
```

Here $`k`$ is total deleted weight, $`l_\nu`$ are the contracted class weights and $`q`$ is the extra weight merged into $`e`$. Its pair in (2) is $`(t^k Q,Q)`$. Every term has top degree $`d+w-1`$. In particular if a basis of a hyperplane avoiding $`e`$ is contracted in any order after chosen deletions, each factor counts the weight newly spanned at that step. The undeleted points outside that hyperplane all end in the class of $`e`$.

## 2. A cone of pairs and a supply of pure families

Choose a point $`p\ne e`$ of largest weight $`b`$ among the remaining points. Since $`e,p`$ are independent in the simplification, we can choose a basis containing both. Minimize the total weight of the basis subject to this requirement. Let $`F`$ be the hyperplane spanned by the basis points other than $`e`$. Set

```math
 u=w(F)-(m-1),\qquad L=d-u.
```

Thus $`u\ge b-1`$ and $`L\ge1`$. Indeed if $`L=0`$ the point $`e`$ would be a coloop in the simplification. In formulas for individual weights write $`w(x)=w(\{x\})`$.

Let $`V`$ be the real span of $`1,t,\ldots,t^u`$ and every product $`Q`$ occurring in any expansion (4) of this matroid with the given root $`e`$. Use the real vector space

```math
 \mathcal W=\{(P,D):\deg P,\deg D\le d,\ D\in V,\ P(1)=D(1)\}.
```

Call an integer pair in this space realizable if (2) with $`(P,D)`$ in place of $`(Y,B)`$ is pure for every integer $`w\ge1`$. Take the closure of the cone generated by the realizable pairs. We shall show that $`(Y,B)`$ is in its interior relative to $`\mathcal W`$.

**Marked families.** Let $`\mathcal D`$ be a finite nonempty monomial order ideal of maximum degree at most $`d`$, with a subset of marked monomials containing every maximal monomial. For $`v`$ in the ideal let $`\delta(v)`$ be the least difference of degrees from $`v`$ to a marked multiple. Use a fresh variable $`z`$ and take all divisors of

```math
 z^{w+d-1-\deg v}v\qquad (v\ \mathrm{marked}).
```

The height over $`v`$ is $`w+d-1-\deg v-\delta(v)`$. Summing the columns proves realizability of

```math
 \left(\sum_{v\in\mathcal D}t^{\deg v},\
       \sum_{v\in\mathcal D}t^{\delta(v)}\right)                \tag{5}
```

whenever its second polynomial belongs to $`V`$. We can multiply two marked ideals by taking products of marks on separate alphabets. Distances add, so both entries multiply.

For later use, take a marked pair $`(P,D)`$ of maximum projected degree at most $`d-k`$ and $`D\in V`$. Multiply its ideal by all monomials of degree at most $`k`$ in $`n`$ new variables, marking **all** elements of that extra family. With $`b_i(n)=\binom{n+i-1}i`$ this gives the realizable pair

```math
 \sum_{i=0}^k b_i(n)(t^i P,D).                                 \tag{6}
```

Divide by $`b_k(n)`$ and let $`n`$ grow. This puts $`(t^k P,D)`$ in the closed cone. A single box for $`Q`$ marked only at its top gives $`(Q,Q)`$, so all the terms (4) are in the closed cone. Their sum is $`(Y,B)`$.

Let a nonnegative functional on that closed cone vanish at $`(Y,B)`$. Write it, after extension to the ambient space, as

```math
 \Lambda(P,D)=\sum_{i=0}^d a_i P_i+\sum_{i=0}^d c_i D_i,
 \qquad c_0=0.                                                  \tag{7}
```

The normalization uses $`P(1)=D(1)`$. Formula (6) for the unit yields $`a_i\ge0`$. Every term (4) in every expansion satisfies

```math
 \Lambda(t^k Q,Q)=0.                                           \tag{8}
```

We will prove that $`\Lambda`$ vanishes on all of $`\mathcal W`$.

## 3. A block of zero coefficients

On polynomials of degree at most $`u`$ define

```math
 J(t^i)=a_{d-i}+c_i .
```

We need two nonnegativity tests.

* For a product $`U`$ of brackets of degree $`v\le u`$, we have $`J(U)\ge0`$. This is (6) with shift $`d-v`$ and the symmetry of $`U`$. In particular $`S_i=J([i+1])\ge0`$ for $`0\le i\le u`$.
* If $`h=d-\deg U`$ and $`0\le j\le u-\deg U`$, then
  ```math
   J\left(U\sum_{i=0}^j\binom hi t^i\right)\ge0.                \tag{9}
  ```

To prove (9), note $`j<h`$ since $`L\ge1`$. Take the $`n^{h-j}`$ polynomials $`f`$ of degree less than $`h-j`$ with coefficients in $`\{0,\ldots,n-1\}`$. Form the ideal generated by the squarefree monomials

```math
 \prod_{i=1}^{h} x_{i,f(i)}.
```

Two distinct polynomials agree in fewer than $`h-j`$ positions. The top $`j+1`$ layers, in reverse order, therefore have sizes $`n^{h-j}\binom hi`$ for $`0\le i\le j`$. There are $`O_h(n)`$ variables, so all lower counts are $`O_h(n^{h-j-1})`$. Multiply the ideal by the box for $`U`$ to reach degree $`d`$. Mark all maximal monomials and every monomial of degree below $`d-u`$. This last change ensures the second entry of (5) has degree at most $`u`$. It changes only the distances of monomials below that cutoff, a negligible fraction since $`\deg U+j\le u`$. Divide by $`n^{h-j}`$ and pass to the limit in (7). The reversed counts converge to the test polynomial and the second entry has the same limit. This proves (9).

If $`J(U[b+1])=0`$ and $`h\ge2b`$, then $`J(U[i+1])=0`$ for every $`0\le i\le b`$. Indeed $`[b+1]`$ is the positive combination of the prefixes in (9) ending at $`i=0,\ldots,b`$ with coefficients

```math
 \frac1{\binom hi}-\frac1{\binom h{i+1}}\quad(i<b),\qquad
 \frac1{\binom hb}\quad(i=b).
```

All prefixes must have value zero. Take differences and sum again. Thus if $`J`$ vanishes on a product of degree $`v`$ with every factor degree at most $`d-v`$, we can shorten its factors successively by any amounts. This gives a monic polynomial of each degree through $`v`$ with value zero, so $`J`$ vanishes through degree $`v`$.

Use the selected basis of $`F`$ beginning with $`p`$. Delete everything except this basis and $`e`$, then contract the basis. Formula (8) gives $`J(Q)=0`$ for the resulting product. Its degree $`v`$ is at most $`u`$. Each basis point other than $`p,e`$ can be exchanged for some point outside the original basis since it is not a coloop. Every such replacement has at least the weight of the exchanged point by minimality. Since the total weight outside the original basis is $`d-v`$, every factor except $`[b]`$ can be shortened to any desired length. This only increases the available slack.

In particular we can shorten all these other factors to one, leaving $`J([b])=0`$. Now $`d\ge2(b-1)`$, so the same argument shortens $`[b]`$ as well. We have monic polynomials of every degree through $`v`$ with value zero, first by shortening the other factors one unit at a time and then by shortening $`[b]`$. Thus $`J`$ vanishes through $`v`$.

Add the other points of $`F`$ one at a time, keeping the same ordered basis. Each new product still has $`J(Q)=0`$ by (8). If the previous degree is $`v`$ and the new degree $`v'=v+s`$, then $`s\le b`$ and $`v\ge b-1`$. The first factor still has degree $`b-1`$. All the other degrees sum to at most $`v+1`$ and $`v'\le 2v+1`$.

Here we use an elementary property of a product $`Q=\prod[l_\nu]=\sum q_i t^i`$ of degree $`v'`$. Its coefficients are symmetric and unimodal and

```math
 q_i>q_{i+1}\quad\text{for}\quad
 \max(\lceil v'/2\rceil,\max_\nu(l_\nu-1))\le i\le v',
 \qquad q_{v'+1}=0.                                            \tag{10}
```

Remove a largest factor of degree $`b'`$ and denote the remaining coefficients by $`z_i`$, extended by zero. The difference is $`z_{i-b'}-z_{i+1}`$. For $`i\ge v'/2`$ the first index is nearer the center, giving unimodality by induction and symmetry. If also $`i\ge b'`$, the first is in range. When $`i`$ exceeds the remaining degree the difference is positive. Otherwise $`z_{i-b'}\ge z_i`$ by symmetry and unimodality and $`z_i>z_{i+1}`$ by induction. The constant product starts the induction.

Since $`J`$ vanishes through $`v`$, we have

```math
 0=J(Q)=\sum_{i=v+1}^{v'}(q_i-q_{i+1})S_i.
```

Each multiplier is positive by (10). The $`S_i`$ are nonnegative, hence zero. This extends vanishing through $`v'`$. In the end

```math
 a_{d-i}+c_i=0\qquad(0\le i\le u).                             \tag{11}
```

We now separate the two coefficients by a shared part of two ideals. For $`0\le i<u`$, take the product of all monomials of degree at most $`i`$ on $`n`$ variables with a single chain of degree $`u-i`$ on another variable. Mark just the maxima. Write its polynomial as $`Q_n`$. It is pure of degree $`u`$. By (11),

```math
 \Lambda(t^L Q_n,Q_n^\vee)=0.
```

Use (6) with $`k=L`$ and $`m'`$ additional variables. Make two copies sharing the $`n`$ variables and the $`m'`$ variables, with separate chain variables and separate height variables $`z`$. The two pure ideals from (5) intersect exactly in the product of the two complete families, of polynomial $`I`$ and degree $`i+L\le d-1`$. Their union is pure for all $`w`$. Its pair in (2) is twice the pair in (6) minus $`((1-t)I,0)`$, so lies in $`\mathcal W`$. Divide by $`b_L(m')`$ and let $`m'`$ tend to infinity. For each fixed $`n`$ the two individual terms have limiting functional value zero. Next divide by $`b_i(n)`$ and let $`n`$ grow. The intersection contributes the inequality $`a_{L+i}\le a_{L+i+1}`$. This also works for $`i=0`$.

Since $`a_d=-c_0=0`$ and $`a_j\ge0`$, we obtain

```math
 a_L=\cdots=a_d=0,\qquad c_0=\cdots=c_u=0.                    \tag{12}
```

Finally retain all of $`F`$, delete any subset of the points outside $`F`$ other than $`e`$ and contract a basis of $`F`$. The product $`Q`$ of degree $`u`$ has all coefficients strictly positive. By (8) and (12), for each such subset of weight $`s`$ we have

```math
 a_{s+i}=0\qquad(0\le i\le u).                               \tag{13}
```


## 4. Conclusion

In (13) include the points outside $`F`$ other than $`e`$ one at a time. The successive starting positions run from $`0`$ to $`L`$ in increments at most $`b\le u+1`$. Thus the intervals cover every integer from zero through $`d`$. This proves $`a_i=0`$ for every $`i`$. By (12) the $`c`$ part of the functional vanishes on every monomial through degree $`u`$. By (8) it also vanishes on every product from (4). These polynomials span $`V`$. Therefore the functional is zero on all of $`\mathcal W`$.

The supporting hyperplane theorem now places $`(Y,B)`$ in the interior of the closed cone relative to $`\mathcal W`$. This space is defined over the rationals. Take a full-dimensional simplex in it, contained in the cone with $`(Y,B)`$ strictly inside. Approximate its vertices by finite nonnegative rational combinations of realizable integer pairs. If the approximations are close enough, the new simplex still contains $`(Y,B)`$ strictly inside. Its barycentric coordinates for $`(Y,B)`$ are rational by linear algebra. This gives an exact nonnegative rational expression in realizable pairs. Comparing the constant coefficients in (2) shows that the coefficients sum to one. Applying (2) for each $`w`$ gives the claimed simultaneous convex combinations.
