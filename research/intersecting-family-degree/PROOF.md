# The $`(k+2)`$-nd largest degree of an intersecting family

For a family $`\mathcal F\subseteq\binom{[n]}k`$, list the numbers of members containing the individual points in decreasing order, with ties, as $`d_1,\ldots,d_n`$. Call $`\mathcal F`$ intersecting if any two members meet.

**Theorem.** There is an absolute integer $`M`$ such that for every $`k\ge2`$, every $`n\ge 2k+M`$ and every intersecting $`\mathcal F\subseteq\binom{[n]}k`$ we have
```math
 d_{k+2}\le\binom{n-2}{k-2}.
```

This answers the existence question in [Huang and Rao, Question 5.1](https://arxiv.org/pdf/2602.01692v3#page=12). The proof gives no claim that $`M=3`$ suffices. A full star attains the bound. If the convention $`\binom{n-2}{-1}=0`$ is used, the statement also holds for $`k=1`$ since at most one singleton can belong to the family.

Suppose there is a sequence of counterexamples with $`m=n-2k\to\infty`$. [Frankl and Wang, Theorem 1.9](https://arxiv.org/pdf/2511.15508v1#page=3), with intersection parameter one, rules out $`n\ge3k^2`$, so $`k\to\infty`$. By [Huang and Rao, Theorem 1.4](https://arxiv.org/pdf/2602.01692v3#page=2) we may assume
```math
 2k\lt n\le12k.
```
All asymptotic statements below refer to this sequence.

## 1. Deleting points outside the largest degrees

Take a set $`T`$ of $`k+2`$ points of largest degrees. Write $`a=k/n`$, $`b=n-|T|`$, and take a uniform random $`k`$-set $`K`$ in $`[n]`$. Put
```math
 f=\mathbf1_{\{K\in\mathcal F\}},\qquad
 X=|K\cap T|,\qquad \mu=\mathbb E X=a|T|,\qquad
 \delta=a-\mathbb E f\ge0,
```
where we used the Erdős–Ko–Rado theorem. Summing the degrees in $`T`$ gives
```math
 \mathbb E[f(X-\mu)]\gt\mu\left(\frac{k-1}{n-1}-a+\delta\right)
 =\mu\left(\delta-\frac{1-a}{n-1}\right). \tag{1}
```

Delete a uniformly random $`s`$-set outside $`T`$, with $`s=242`$ fixed. Conditional on $`K`$, the chance of surviving is
```math
 q(X)=\frac{\binom{b-k+X}{s}}{\binom bs}.
```
For every deletion the remaining family is intersecting and $`n-s\ge 2k`$ eventually. The Erdős–Ko–Rado theorem on the remaining points, averaged over the deletion, gives
```math
 \mathbb E[f q(X)]\le \frac{k}{n-s}\,\mathbb E q(X). \tag{2}
```
For real $`y\ge0`$, the polynomial $`q(y)`$ is increasing and convex for large indices, since $`b-k=m-2\ge s`$ and all linear factors in its numerator are positive. Also
```math
 q(\mu)=(1-a)^s+O(k^{-1}),\qquad
 \mathbb E q(X)=\frac{\binom{n-k}{s}}{\binom ns}=(1-a)^s+O(k^{-1}).
```
These estimates follow by multiplying the fixed number of factors, using $`b-k+\mu=b(1-a)`$. In particular $`q(\mu)`$ is bounded below by a positive absolute constant. Logarithmic differentiation gives
```math
 \frac{\mu q'(\mu)}{q(\mu)}
 =\sum_{i=0}^{s-1}\frac{\mu}{b(1-a)-i}
 \ge s\frac{\mu}{b(1-a)}
 \ge s\left(\frac a{1-a}\right)^2\ge2 .
```
The same sum is bounded above by a constant. Apply the tangent line at $`\mu`$ to the left side of (2) and use (1). We obtain
```math
 q(\mu)(a-\delta)+\mu q'(\mu)\delta-O(k^{-1})
 \le a q(\mu)+O(k^{-1}).
```
Hence $`\delta=O(k^{-1})`$.

The relative deficit from a full star is $`\alpha=\delta/a=O(k^{-1})=o(m/n)`$. Apply [Das and Tran, Theorem 1.2](https://arxiv.org/pdf/1412.7885#page=3) with $`\ell=1`$ and $`\beta=0`$. Indeed $`n\gt2k`$, there are no disjoint pairs and $`2\alpha\le m/((20C)^2n)`$ eventually for their fixed constant $`C`$. The symmetric difference from some full star is at most $`C\alpha(n/m)\binom{n-1}{k-1}=o(\binom{n-1}{k-1})`$. We can choose its center $`z`$ to have maximum degree, as that minimizes the symmetric difference. Take $`z\in T`$.

## 2. Exceptions and the star members they exclude

On the $`N=n-1=2k+m-1`$ points $`V=[n]\setminus\{z\}`$ put
```math
 A=T\setminus\{z\},\qquad B=V\setminus A,\qquad
 |A|=k+1,\quad |B|=k+m-2.
```
Let $`\mathcal G`$ consist of the members of $`\mathcal F`$ avoiding $`z`$, and let $`\mathcal H`$ consist of all $`(k-1)`$-sets in $`V`$ disjoint from some member of $`\mathcal G`$. Each $`L\in\mathcal H`$ means $`L\cup\{z\}`$ is absent from $`\mathcal F`$. For a family $`\mathcal C`$ in $`V`$ write $`d_{\mathcal C}(j)`$ for its degree at $`j`$ and $`D(\mathcal C)=\sum_{j\in A}d_{\mathcal C}(j)`$. Comparing each degree with that in the full star gives
```math
 d_{\mathcal G}(j)\gt d_{\mathcal H}(j)\quad(j\in A),\qquad
 0\lt g:=|\mathcal G|=o\left(\binom Nk\right). \tag{3}
```
Here $`\binom{N}{k-1}\le\binom Nk`$.

We use this consequence of the [Lovász form of Kruskal–Katona](https://arxiv.org/pdf/1009.2375v2#page=1). If a family of $`w`$-sets has cardinality at most $`\binom{x}{w}`$ for real $`x\ge w`$, then the number of $`u`$-sets in its lower shadow, $`0\le u\lt w`$, is at least its cardinality times
```math
 \frac{\binom xu}{\binom xw}
 =\prod_{i=0}^{w-u-1}\frac{u+1+i}{x-w+1+i}. \tag{4}
```
Indeed for a nonempty family apply the theorem repeatedly at the real top parameter giving its actual size, and note that this ratio decreases with the parameter. For the empty family the bound is immediate.

## 3. The exceptions have almost full exponential size

Write $`w=k+m-2`$ and $`g=\binom{w+t-1}w`$ for $`t\ge1`$. Since $`g\le\binom Nk=\binom N{w+1}`$, we have $`t\le k+2`$ for large indices by $`\binom N{w+1}\le\binom Nw`$. For each $`j\in A`$, take complements in $`V\setminus\{j\}`$ of the members of $`\mathcal G`$ missing $`j`$. The resulting $`w`$-sets have a lower shadow at level $`k-2`$ in the link of $`j`$ in $`\mathcal H`$. By (3) and (4),
```math
 d_{\mathcal G}(j)\gt R(g-d_{\mathcal G}(j)),\qquad
 R=\prod_{i=0}^{m-1}\frac{k-1+i}{t+i}.
```
Let $`d=k+1-D(\mathcal G)/g`$ be the mean number of omitted points of $`A`$. Summing gives
```math
 1\le d\lt \frac{k+1}{1+R}. \tag{5}
```

We first show $`d=\Omega(k)`$. For a uniform random member of $`\mathcal G`$, the omitted points of $`A`$ and the selected points of $`B`$ have respective mean counts $`d`$ and $`d-1`$. By subadditivity of entropy on their individual indicators and concavity of binary entropy $`H`$ (natural logarithms),
```math
 \log g\le (k+1)H\left(\frac d{k+1}\right)
   + w H\left(\frac{d-1}w\right)=O(\sqrt{kd}).
```
Here $`H(p)=O(\sqrt p)`$ on $`[0,1]`$ and $`w\le11k`$. On the other hand, $`\binom{w+\lfloor t-1\rfloor}{w}\ge2^{\lfloor t-1\rfloor}`$, since $`w\ge\lfloor t-1\rfloor`$ eventually. Thus $`t=O(\sqrt{kd})`$.

If $`d=o(k)`$ on a subsequence, then $`t=o(k)`$. All factors of $`R`$ exceed one there, and the first four give
```math
 R\ge \left(\frac{k-1}{t+3}\right)^4=\Omega\left(\frac{k^2}{d^2}\right).
```
This contradicts $`R\lt(k+1)/d`$ from (5). Hence $`d=\Omega(k)`$ and $`R=O(1)`$. It follows that $`t=k+o(k)`$. Indeed if $`t\le(1-\epsilon)k`$ for fixed $`0\lt\epsilon\lt1`$, every factor of $`R`$ is at least $`1+\epsilon/24`$ eventually, and $`m\to\infty`$.

Consequently
```math
 g=\exp(-o(k))\binom Nk . \tag{6}
```
To see this, the top parameter $`w+t-1`$ is $`N-o(k)`$. Decreasing the integer top parameter in $`\binom Nw`$ by $`o(k)`$ steps costs only a bounded factor per step, as $`N\le12k`$ and $`N-w=k+1`$. Round the real parameter down for a lower bound and use $`\binom Nw\ge\binom Nk`$.

A uniform $`k`$-set or $`(k-1)`$-set in $`V`$ contains on average at least $`k/13`$ points of $`A`$ for large $`k`$. The hypergeometric lower-tail bound shows that fewer than $`k/30`$ points occur with probability $`\exp(-\Omega(k))`$. By (6) the total number of these atypical sets on both levels is $`o(g)`$. Hence
```math
 D(\mathcal G)\ge kg/31,\qquad |\mathcal H|=O(g). \tag{7}
```
For the second assertion use $`D(\mathcal H)\lt D(\mathcal G)\le kg`$.

## 4. Counting omitted points in a larger layer

Let $`\mathcal U`$ be all $`(k+m-1)`$-sets in $`V`$ containing a member of $`\mathcal G`$. Every $`(k-1)`$-subset of the $`k`$-set $`V\setminus U`$ for $`U\in\mathcal U`$ belongs to $`\mathcal H`$. Counting these incidences gives
```math
 k|\mathcal U|\le(k+m)|\mathcal H|,\qquad |\mathcal U|=O(g).
```
Now count only the incidences in which we delete a point of $`B`$ from $`V\setminus U`$. For a given $`U`$, there are $`|B\setminus U|=|A\cap U|-1`$ choices. For given $`L\in\mathcal H`$, there are at most $`|B\setminus L|=|A\cap L|+m-1`$ possibilities to add such a point. Therefore
```math
 D(\mathcal U)-|\mathcal U|
 \le D(\mathcal H)+(m-1)|\mathcal H|,
 \qquad D(\mathcal U)-D(\mathcal G)\le O(mg). \tag{8}
```

The increase in incidences must actually be larger. Fix an arbitrary positive integer $`q`$. For each $`j\in A`$ take complements in $`V`$ of the members of $`\mathcal G`$ containing $`j`$. They are $`(k+m-1)`$-sets on $`V\setminus\{j\}`$. Their number is at most
```math
 g\le \binom{N-1-q}{k+m-1}
```
eventually by (3), since $`\binom N{k+m-1}=\binom Nk`$ and lowering the top parameter by $`q+1`$ costs only a fixed factor. Every $`k`$-set in their lower shadow has complement in $`V`$ belonging to $`\mathcal U`$ and containing $`j`$. Thus (4) gives
```math
 d_{\mathcal U}(j)
 \ge d_{\mathcal G}(j)\prod_{i=0}^{m-2}\frac{k+1+i}{k-q+i}
 \ge d_{\mathcal G}(j)\left(1+\frac{(q+1)(m-1)}{12k}\right).
```
Summing over $`j\in A`$ and applying (7) yields
```math
 D(\mathcal U)-D(\mathcal G)\ge\frac{(q+1)(m-1)}{372}g .
```
This contradicts (8), whose implicit constant is independent of $`q`$. There can be no sequence of counterexamples with $`n-2k\to\infty`$, proving the theorem. ∎
