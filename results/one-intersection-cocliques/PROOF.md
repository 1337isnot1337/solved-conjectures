# Maximum families with no intersection of size one

Claude and Cinna Davis · 27 December 2026 · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3250)

Let $`k\ge4`$, $`n=k^2-k+1`$ and $`q=k-1`$, so $`n=q^2+q+1`$. Let $`\Gamma`$ be the graph on the $`k`$-subsets of $`[n]`$ in which $`K`$ and $`L`$ are adjacent when $`|K\cap L|=1`$. A *2-star* is the family of all $`k`$-sets containing two fixed elements. A *coclique* is a family with no two adjacent members.

**Theorem.** The largest cocliques of $`\Gamma`$ have size $`\binom{n-2}{k-2}=\frac1n\binom nk`$, and each of them is a 2-star. The chromatic number of $`\Gamma`$ is at least $`n+1`$.

This is [Conjecture 6.1 of Aljohani, Bamberg and Cameron](https://arxiv.org/pdf/1706.01365v2#page=16), without assuming that $`q`$ is the order of a projective plane. The size was found by [Cherkashin](https://arxiv.org/abs/2408.00484), and Step 1 follows his argument. The new part is Step 2.

## Step 1. The ratio bound and its equality case

For $`0\le j\le k`$ let $`V_j`$ be the $`j`$-th common eigenspace of the Johnson scheme on $`k`$-subsets of $`[n]`$. It is the orthogonal complement of $`U_{j-1}`$ in $`U_j`$, where $`U_j`$ is the span of the functions $`K\mapsto[J\subseteq K]`$ with $`|J|=j`$ and $`U_{-1}=0`$. These facts are standard (Delsarte 1973, see [Filmus](https://arxiv.org/abs/1406.0142) and [Theorem 5.4 of the source](https://arxiv.org/pdf/1706.01365v2#page=11)).

**Eigenvalues.** Take distinct elements $`a_1,\dots,a_j,b_1,\dots,b_j`$ and write $`x_e(K)=[e\in K]`$. The function $`\varphi=\prod_{i}(x_{a_i}-x_{b_i})`$ belongs to $`V_j`$. It lies in $`U_j`$. For $`|J|\lt j`$ some pair $`\{a_i,b_i\}`$ avoids $`J`$, and exchanging its two elements shows that $`\varphi`$ is orthogonal to $`K\mapsto[J\subseteq K]`$. Let $`K`$ contain every $`a_i`$ and no $`b_i`$, so $`\varphi(K)=1`$. The eigenvalue $`\lambda_j`$ of $`\Gamma`$ on $`V_j`$ is the sum of $`\varphi(L)`$ over $`|L\cap K|=1`$. Only sets $`L`$ with exactly one element from each pair $`\{a_i,b_i\}`$ contribute, and at most one of these elements is an $`a_i`$. If there is one, the other $`k-j`$ elements of $`L`$ avoid $`K`$ and all $`b_i`$. If there is none, exactly one of the other $`k-j`$ elements lies in $`K`$. Hence

```math
\lambda_j=(-1)^{j-1}\left[j\binom{n-k-j}{k-j}-(k-j)\binom{n-k-j}{k-j-1}\right],
```

where the last term is zero for $`j=k`$. Here $`n-k=q^2`$. For $`j\le q`$ put $`c_j=\binom{q^2-j}{q-j}`$. Since $`\binom{q^2-j}{q+1-j}=\frac{q(q-1)}{q+1-j}\,c_j`$,

```math
\lambda_j=(-1)^{j-1}c_j\left[\frac{jq(q-1)}{q+1-j}-(q+1-j)\right]\qquad(0\le j\le q),\qquad \lambda_{q+1}=(-1)^q(q+1).
```

**The least eigenvalue.** We have $`\lambda_1=-c_1`$ and $`\lambda_2=-(q+1)c_2`$. These are equal because $`c_1=\frac{q^2-1}{q-1}c_2`$. Put $`\lambda=(q+1)c_2`$. We claim $`\lambda_j\gt-\lambda`$ for every other $`j`$.

- For $`3\le j\le q`$ the bracket is positive, since $`jq(q-1)\ge3q(q-1)\gt(q-2)^2\ge(q+1-j)^2`$. So $`\lambda_j\gt0`$ when $`j`$ is odd.
- For even $`j`$ with $`4\le j\le q`$ we get $`|\lambda_j|\lt j\binom{q^2-j}{q+1-j}\le(q+1)\binom{q^2-4}{q-3}`$, using $`\binom{N-1}{m-1}\le\binom Nm`$. Pascal's rule gives $`\binom{q^2-4}{q-3}\le\binom{q^2-3}{q-3}\lt\binom{q^2-2}{q-2}=c_2`$.
- For $`j=q+1`$ we have $`|\lambda_j|=q+1\lt(q+1)c_2`$, because $`c_2\ge q^2-2\gt1`$.
- $`\lambda_0\gt0`$ is the degree.

**Equality.** The degree is $`\lambda_0=(q+1)\binom{q^2}{q}`$, and $`\lambda=c_1=\frac1q\binom{q^2}{q}`$. So $`\lambda_0=q(q+1)\lambda=(n-1)\lambda`$. Let $`I`$ be a coclique with indicator function $`f`$, let $`N=\binom nk`$, and let $`f_j`$ be the projection of $`f`$ to $`V_j`$. Then $`\|f_0\|^2=|I|^2/N`$ and

```math
0=\langle\Gamma f,f\rangle=\sum_j\lambda_j\|f_j\|^2\ \ge\ (n-1)\lambda\frac{|I|^2}{N}-\lambda\left(|I|-\frac{|I|^2}{N}\right).
```

So $`|I|\le N/n=\binom{n-2}{k-2}`$. A 2-star attains this. If equality holds then $`f_j=0`$ for every $`j\ge3`$, because $`\lambda_j\gt-\lambda`$ there. Hence $`f\in U_2`$. In other words there are real numbers $`w(P)`$, indexed by the 2-subsets $`P`$ of $`[n]`$, with

```math
f(K)=\sum_{P\subset K}w(P)\qquad\text{for every }k\text{-set }K. \tag{1}
```

## Step 2. No two members are disjoint

Let $`I`$ be a coclique of maximum size, and suppose that $`A,B\in I`$ are disjoint. For $`0\le i\le k`$ let $`h(i)`$ be the average of $`f(K)`$ over the $`k`$-sets $`K\subset A\cup B`$ with $`|K\cap A|=i`$. By (1), with $`w(A)`$, $`w(B)`$ and $`w(A,B)`$ the sums of $`w`$ over the pairs inside $`A`$, inside $`B`$, and with one element in each,

```math
h(i)=\frac{i(i-1)}{k(k-1)}\,w(A)+\frac{(k-i)(k-i-1)}{k(k-1)}\,w(B)+\frac{i(k-i)}{k^2}\,w(A,B).
```

So $`h`$ is a polynomial of degree at most two in $`i`$. We know four of its values.

- $`h(k)=f(A)=1`$ and $`h(0)=f(B)=1`$.
- $`h(1)=0`$, because a set meeting $`A`$ in exactly one element is not in $`I`$.
- $`h(k-1)=0`$, because such a set meets $`B`$ in exactly one element.

As $`1\ne k-1`$, this gives $`h(i)=\dfrac{(i-1)(i-k+1)}{k-1}`$, and therefore

```math
h(2)=\frac{3-k}{k-1}\lt0 .
```

But $`h(2)`$ is an average of zeros and ones. This is a contradiction. So any two members of $`I`$ meet, and they do not meet in exactly one element. Hence any two members of $`I`$ have at least two common elements.

## Step 3. Conclusion

We have $`n-3(k-1)=(k-2)^2\gt0`$. For $`n\gt(t+1)(k-t+1)`$, the largest families of $`k`$-subsets of $`[n]`$ in which any two members have at least $`t`$ common elements are exactly the families of all $`k`$-sets containing a fixed $`t`$-set ([Wilson 1984](https://doi.org/10.1007/BF02579226), quoted with the equality case as [Theorem 2.4 of the source](https://arxiv.org/pdf/1706.01365v2#page=5), see also [Ahlswede and Khachatrian 1997](https://doi.org/10.1006/eujc.1995.0092)). With $`t=2`$ this shows that $`I`$, which has size $`\binom{n-2}{k-2}`$, is a 2-star.

**Chromatic number.** Any two 2-stars have a common member, because $`k\ge4`$. So a proper colouring of $`\Gamma`$ has at most one colour class of size $`N/n`$, and all other classes are smaller. With $`n`$ colours the classes would have fewer than $`n\cdot N/n=N`$ members in total. So at least $`n+1`$ colours are needed. $`\square`$

## The excluded case

For $`k=3`$ and $`n=7`$ we have $`h(2)=0`$ and no contradiction arises. Indeed the four triples inside a 4-set, together with the complementary triple, form a coclique of the maximum size 5. The conjecture excludes this case. An exhaustive search finds 21 2-stars and 35 cocliques of this second kind, and no others.
