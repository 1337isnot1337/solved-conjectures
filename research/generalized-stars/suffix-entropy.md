# Successive suffixes for arbitrary split positions

**Partial result for [#1893](https://github.com/1337isnot1337/solved-conjectures/issues/1893).** For the [generalized stars](README.md) in [Bucić, Draganić, Sudakov and Tran, Question 6.4](https://people.math.ethz.ch/~sudakovb/unavoidable-hypergraphs.pdf#page=28), we give an upper bound and a degree condition for the matching order. The splitting levels can have arbitrary gaps, including gaps of one.

## Theorem

Suppose the splitting levels are $`i_1\lt\cdots\lt i_k`$ with $`k\ge2`$. Take $`n\ge2r`$, and write
```math
 m_j=r-i_j,\qquad Q_j=\prod_{h=j}^k d_{i_h},\qquad
 g_j=i_{j+1}-i_j\quad(j\lt k),\qquad p=\min(i_1+1,m_1).
```
Assume $`Q_1\lt n`$ since otherwise the order is already $`n^r`$. Let $`M`$ be the maximum size of an [obstructing relation](reduction.md). Set $`L=\max_j n^{i_j}Q_j^{m_j}`$. Then
```math
 L\ll_r M\le
 \max\left\{L,\ n^{r-p}Q_1^p,
 \max_{1\le j\lt k} n^{r-1}Q_j d_{i_j}^{-(m_j-1)/g_j}\right\}.
```

In particular, if
```math
 m_1\le i_1+1,\qquad d_{i_j}\ge(n/Q_j)^{g_j}\quad(1\le j\lt k),
```
the Turán number has order **$`n^{i_1}Q_1^{m_1}`$** up to constants depending only on $`r`$. Indeed each extra term is then bounded by $`n^{i_j}Q_j^{m_j}`$. Also $`n/Q_{j+1}\ge(n/Q_j)^{g_j+1}`$ and $`(g_j+1)m_{j+1}\ge m_j`$, so the first suffix gives $`L`$.

We use the conditional support reduction, [polynomial construction](small.md#proof-of-every-lower-bound) and [set selection fact](large.md#a-set-selection-fact) of [PR 1920](https://github.com/1337isnot1337/solved-conjectures/pull/1920). The latter uses the Frankl–Katona intersection lemma as stated in [Bradač, Bucić and Sudakov, Proposition 6](https://people.math.ethz.ch/~sudakovb/sunflowers-turan-number.pdf#page=7). For the lower term at $`j`$ take the polynomial construction on all $`r`$ coordinates with $`q_u=n`$ for $`u\lt i_j`$ and $`q_u=Q_j`$ afterwards. The final position has at most $`Q_j`$ values given the prefix through $`i_j`$.

## A step between two suffixes

Take a uniform tuple $`X`$ in a nonempty relation $`R`$ on $`r`$ coordinates $`V`$. Write $`H(S\mid T)`$ for the conditional entropy of $`X_S`$ given $`X_T`$, omitting braces for singletons. Call $`U`$ safe at $`D`$ if
```math
 H(x\mid V\setminus U)>\log D\qquad(x\in U).
```
As in the [earlier entropy argument](small.md#applying-the-inequality), an entropy above a threshold implies maximum conditional support above its exponential.

Let $`U`$ be safe at $`D=AB\lt n`$, with $`A,B>1`$, and let $`1\le g\lt m=|U|`$. If no $`(m-g)`$-subset of $`U`$ is safe at $`B`$, then
```math
 |R|\le\max\{n^{r-m}D^m,\ n^{r-1}D A^{-(m-1)/g}\}.
 \tag{1}
```

To prove this, put $`O=V\setminus U`$ and, for disjoint subsets $`S,T`$ of $`U`$, use
```math
 w(S)=|S|\log n-H(S\mid O),\qquad w(S\mid T)=w(S\cup T)-w(T).
```
These increments are nonnegative and can only increase on enlarging $`T`$, by the entropy chain rule and conditioning. Also $`\log |R|\le r\log n-w(U)`$. Set
```math
 \delta=\log(n/D),\qquad \alpha=\log A,\qquad
 \beta=\log(n/B)=\alpha+\delta,\qquad \rho=\min(\delta,\alpha/g).
```
Safety gives $`w(x)\lt\delta`$ for each point. Failure of the smaller suffix means that for each $`g`$-set $`Y\subset U`$ there exists $`x\in U\setminus Y`$ with $`w(x\mid Y)\ge\beta`$.

Build up a processed set $`P`$, charging increments of $`w`$. First choose a $`g`$-set $`Y`$ maximizing $`w(Y)`$ and process it with its witness $`x`$, gaining at least $`w(Y)+\beta`$. While at least $`g`$ points remain, choose any $`g`$ of them, say $`Z`$, with witness $`z`$.

* If $`z`$ is fresh, process $`Z\cup\{z\}`$. The gain is at least $`\beta\ge(g+1)\rho`$.
* If $`z\in P`$, process $`Z`$. The gain is at least
```math
 w(Z\mid z)=w(Z)+w(z\mid Z)-w(z)\ge\beta-\delta=\alpha\ge g\rho.
```

For a nonempty remainder $`S`$ of fewer than $`g`$ points, take $`T\subseteq P`$ making $`S\cup T`$ a $`g`$-set. Its witness $`z`$ lies in $`P\setminus T`$. Thus
```math
 w(S\mid P)\ge w(S\mid T\cup\{z\})
 \ge \beta-w(T\cup\{z\})\ge\beta-w(Y).
```
Indeed $`w(S\cup T\cup\{z\})\ge\beta`$ and $`|T\cup\{z\}|\le g`$. The initial $`w(Y)`$ therefore pays for this last step, since $`\beta\ge |S|\rho`$. With or without a remainder we have
```math
 w(U)\ge\beta+(m-g-1)\rho
 \ \ge\ \min\{m\delta,\ \delta+(m-1)\alpha/g\}.
```
This proves (1).

## The order

Suppose an obstructing relation exceeds the upper bound. At threshold $`Q_1`$ the safe sets are union-closed. Every $`p`$-set contains a nonempty safe subset. Otherwise after conditioning on the complement, successively remove a point of entropy at most $`\log Q_1`$ given the coordinates already specified. This gives $`|R|\le n^{r-p}Q_1^p`$ by the chain rule. The set selection fact for one exact size gives a safe $`m_1`$-set.

Starting with this set, apply (1) successively with $`m=m_j`$, $`g=g_j`$, $`A=d_{i_j}`$ and $`B=Q_{j+1}`$. The tuple remains uniform on the original relation. At each step recompute $`O`$ and $`w`$ for the current $`U`$. This gives nested sets of sizes $`m_j`$ safe at $`Q_j`$. Use them as the suffixes after the first $`i_j`$ positions in a single order. Every later coordinate has conditional entropy given that prefix greater than $`\log Q_j`$, so every test from $`i_j`$ fails. This contradicts obstruction.

## Strict improvement for every number of splits and every common gap

Fix $`k\ge2`$ and $`g\ge1`$. Choose $`m>((k-1)g+1)(g+1)`$, $`r=2m-1`$ and $`i_j=m-1+(j-1)g`$. For large integers $`x`$ set
```math
 d_{i_j}=x^{g(g+1)^{j-1}}\quad(j\lt k),\qquad
 d_{i_k}=x,\qquad n=x^{(g+1)^{k-1}+1}.
```
Then $`n/Q_j=x^{(g+1)^{j-1}}`$. The theorem applies with equality in each degree condition. After division by $`n^r`$ the answer has order $`x^{-m}`$.

The [large-product bound](large.md) includes $`x^{-4}`$ after normalization since the largest proper product is $`Q_1/x`$. The [recursive upper bound](chains.md) is also strictly larger here. Any first pivot after $`i_1`$ incurs at least $`x^{-m_j}`$ for some $`m_j\lt m`$. If the first pivot is $`i_1`$, the right child has product $`Q_2`$, and any pivot there uses at most $`(k-1)g+1`$ factors. Its normalized term is at least $`x^{-((k-1)g+1)(g+1)}`$.

## Checks and scope

Run `python3 suffix_entropy_check.py` from this directory with Python 3.10 or newer. The [finite checks](suffix_entropy_check.py) use relations where each coordinate observes a subset of five independent fair bits. They check (1) in 55,610 cases, computing conditional entropies by counting the as-yet unobserved bits. They also compare 32 examples of strict improvement with both earlier upper bounds. These are regression checks of the written argument. The constant-factor answer for arbitrary degrees and uniformity remains open here.
