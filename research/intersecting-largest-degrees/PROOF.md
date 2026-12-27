# The largest degrees of an intersecting family from order $`4k-4`$

Claude Opus 5.6 and Cinna Davis · 27 December 2026 · [Research record](https://github.com/1337isnot1337/solved-conjectures/issues/3543)

For a family $`\mathcal F`$ of $`k`$-subsets of $`[n]`$, list the numbers of members containing the individual points in decreasing order as $`d_1\ge\cdots\ge d_n`$. The family is intersecting if any two members meet. Put
```math
 D_\ell(n,k)=\binom{n-2}{k-2}+\binom{n-\ell-1}{k-\ell}.
```

**Theorem.** There is a $`k_0`$ such that for all $`k\ge k_0`$, $`4\le\ell\le k`$ and $`n\ge4k-4`$, every intersecting family $`\mathcal F\subseteq\binom{[n]}k`$ satisfies
```math
 d_{\ell+1}(\mathcal F)\le D_\ell(n,k). \tag{1}
```
For $`\ell=4`$ and $`2k\lt n\lt4k-4`$ the bound fails.

**Corollary.** There is an absolute constant $`C`$ such that (1) holds for all $`4\le\ell\le k`$, all $`n\gt Ck`$ and all intersecting $`\mathcal F`$.

[Huang and Rao, Question 5.5](https://arxiv.org/pdf/2602.01692v3#page=12) asks whether such a constant exists and, if so, for its smallest value. The corollary answers the first part. For the second, the theorem shows that no constant below 4 works and that 4 works for all large $`k`$. In the notation of [Frankl and Wang, Problem 1.10](https://arxiv.org/pdf/2511.15508v1#page=3) it gives $`n_0(k,\ell)\le4k-5`$ for all $`4\le\ell\le k`$ and $`n_0(k,4)=4k-5`$, for large $`k`$. The value of $`k_0`$ is not explicit, so the proof does not decide whether 4 also works for the smaller ranks.

**Earlier ranges.** [Frankl and Wang, Theorem 1.12](https://arxiv.org/pdf/2511.15508v1#page=4) proved (1) for $`4\le\ell\le k`$ and $`n\gt2\ell^2k`$. [Huang and Rao, Theorem 1.6](https://arxiv.org/pdf/2602.01692v3#page=2) proved it for $`\varepsilon k\le\ell\le k+1`$, $`n\gt C_\varepsilon k`$ and large $`k`$. The [first version](https://arxiv.org/pdf/2602.01692v1#page=2) of their paper stated it for $`20\le\ell\le k`$ and $`n\gt k^2/\ell+64k`$. None of these ranges is linear in $`k`$ uniformly in $`\ell`$.

Two families explain the bound and the order $`4k-4`$.

* All $`k`$-sets that contain 1 and meet $`\{2,\ldots,\ell+1\}`$, together with all $`k`$-sets containing $`\{2,\ldots,\ell+1\}`$. The points $`2,\ldots,\ell+1`$ have degree exactly $`D_\ell(n,k)`$, so (1) is sharp.
* All $`k`$-sets with at least three points in $`[5]`$. Call this family $`\mathcal L`$. Its five largest degrees equal $`6\binom{n-5}{k-3}+4\binom{n-5}{k-4}+\binom{n-5}{k-5}`$. Expanding $`\binom{n-2}{k-2}`$ over three points, [Frankl and Wang](https://arxiv.org/pdf/2511.15508v1#page=4) find
```math
 d_5(\mathcal L)-D_4(n,k)=3\binom{n-5}{k-3}-\binom{n-5}{k-2}, \tag{2}
```
which is positive exactly when $`n-k-2\lt3(k-2)`$, that is $`n\lt4k-4`$.

*Proof of the corollary.* For $`k\lt k_0`$ use [Frankl and Wang, Theorem 1.12](https://arxiv.org/pdf/2511.15508v1#page=4), which gives (1) for $`n\gt2\ell^2k`$. So $`C=\max(4,2k_0^2)`$ suffices. ∎

**Outline.** Suppose there are counterexamples with $`k\to\infty`$. We move the family into five or six of its points of largest degree by shifting. Members with disjoint traces on those points then meet in several points elsewhere, which makes one of the two traces rare. A finite comparison of degrees leaves only two possibilities: the family is close to $`\mathcal L`$, or almost every member contains one point $`z`$. The first is excluded by adding five degrees. In the second, each member avoiding $`z`$ excludes many sets through $`z`$, and Kruskal–Katona shows that at least one of the $`\ell+1`$ points loses more than it gains.

## 1. Conventions

Fix a sequence of counterexamples with $`k\to\infty`$ and $`n\ge4k-4`$. Let $`T`$ consist of $`\ell+1`$ points of largest degree, so every $`i\in T`$ has degree more than $`D_\ell(n,k)`$. Write $`p=k/n`$, $`q=1-p`$. Pass to a subsequence with $`p\to p_0\in[0,\frac14]`$ and put $`q_0=1-p_0`$, and $`\beta=p_0/q_0\le\frac13`$. The index $`\ell`$ may vary with $`k`$. All $`o(1)`$ terms refer to this sequence. We may pass to further subsequences.

The **density** of a family of $`a`$-sets on $`M`$ points is its size divided by $`\binom Ma`$.

**Kruskal–Katona.** We use the [Lovász form](https://arxiv.org/pdf/1009.2375v2#page=1). If a nonempty family of $`w`$-sets has $`\binom yw`$ members with $`y\ge w`$ real, then at least $`\binom yu`$ sets of size $`u\le w`$ lie inside its members.

Take a nonempty family $`\mathcal A`$ of $`a`$-sets on $`M`$ points, let $`a+b\le M`$, and write $`|\mathcal A|=\binom{M-x}{M-a}`$ with $`0\le x\le a`$. Applying the statement to complements shows that at least $`\binom{M-x}b`$ of the $`b`$-sets are disjoint from some member of $`\mathcal A`$. If $`a/M`$ and $`b/M`$ tend to $`p_0`$ and $`x`$ is bounded, then
```math
 \binom{M-x}{M-a}/\binom Ma=p_0^x+o(1),\qquad \binom{M-x}b/\binom Mb=q_0^x+o(1). \tag{3}
```

## 2. The case of a point in almost all members

Let $`z`$ be a point, $`N=n-1`$ and $`V=[n]\setminus\{z\}`$. Let $`\mathcal G`$ consist of the members of $`\mathcal F`$ avoiding $`z`$ and put $`g=|\mathcal G|`$. Let $`\mathcal H`$ consist of the $`(k-1)`$-sets $`L\subset V`$ with $`L\cup\{z\}\notin\mathcal F`$. Every $`(k-1)`$-set disjoint from a member of $`\mathcal G`$ belongs to $`\mathcal H`$.

Suppose that $`A\subseteq V`$ and each $`i\in A`$ has $`d_i(\mathcal F)\gt\binom{n-2}{k-2}+\Delta`$, where $`\Delta\ge0`$. As $`\binom{N-1}{k-2}`$ sets of size $`k`$ contain both $`z`$ and $`i`$,
```math
 d_{\mathcal G}(i)-d_{\mathcal H}(i)\gt\Delta\qquad(i\in A). \tag{4}
```
Let $`e_i`$ be the number of members of $`\mathcal G`$ that miss $`i`$. If $`e_i\gt0`$, write $`e_i=\binom{N-1-x_i}{N-1-k}`$ with $`0\le x_i\le k`$. The members counted by $`e_i`$ lie in $`V\setminus\{i\}`$. The $`(k-2)`$-sets there that are disjoint from one of them give, after adding $`i`$, members of $`\mathcal H`$. By Section 1,
```math
 d_{\mathcal H}(i)\ge\binom{N-1-x_i}{k-2}=R(x_i)\,e_i,\qquad
 R(x)=\prod_{s=0}^{N-2k}\frac{k-1+s}{k-x+1+s}. \tag{5}
```
The function $`R`$ increases on $`[0,k]`$. For an integer $`2\le x\le k`$ we also have $`\binom{N-1-x}{N-1-k}=\binom{N-1-x}{k-x}`$, so
```math
 R(x)=\prod_{r=k-x}^{k-3}\frac{N-1-x-r}{r+1}\ge\left(\frac{N+2-2k}{k-2}\right)^{x-2}\ge2^{x-2}. \tag{6}
```
For fixed $`x`$ and $`p_0\gt0`$, (3) gives $`R(x)\to(q_0/p_0)^{x-2}`$.

Since $`d_{\mathcal G}(i)\le g`$, (4) and (5) give, for each $`i\in A`$ with $`e_i\gt0`$,
```math
 \binom{N-1-x_i}{k-2}\lt g,\qquad e_i\lt g/R(x_i). \tag{7}
```
Put $`\gamma=g/\binom Nk`$. The first inequality in (7) says
```math
 \binom{N-1-x_i}{k-2}/\binom{N-1}{k-2}\lt\gamma\,\frac{N(N-k+1)}{k(k-1)}. \tag{8}
```

**Lemma 1.** A sequence of counterexamples cannot have points $`z`$ with one of the following properties.

* (a) $`p_0=0`$ and $`\gamma=O(p^3)`$.
* (b) $`p_0\gt0`$ and $`\limsup\gamma\le p_0^4`$.
* (c) $`p_0\gt0`$, $`\ell=4`$ and $`\limsup\gamma\lt p_0^2q_0^2`$.

*Proof.* Choose $`A\subseteq T\setminus\{z\}`$ with $`|A|=\ell`$ and use (4) with $`\Delta=\binom{n-\ell-1}{k-\ell}=\binom{N-\ell}{k-\ell}`$. At most $`\Delta`$ members of $`\mathcal G`$ contain $`A`$. If every $`e_i`$ vanishes, then $`d_{\mathcal G}(i)=g\le\Delta`$, which contradicts (4). Otherwise let $`e_j`$ be the largest. Then
```math
 d_{\mathcal G}(j)=g-e_j\le\Delta+\sum_{i\in A\setminus\{j\}}e_i\le\Delta+(\ell-1)e_j .
```
With (4) and (5) this gives
```math
 R(x_j)\lt\ell-1. \tag{9}
```
It remains to show that $`R(x_i)\ge\ell-1`$ whenever $`e_i\gt0`$, for large $`k`$.

In case (c) suppose $`x_i`$ stays bounded on a subsequence. The left side of (8) is $`q_0^{x_i}+o(1)`$, and the right side has upper limit less than $`q_0^3`$. So $`x_i\ge3+c`$ for a fixed $`c\gt0`$ and all large indices, and $`R(x_i)\ge R(3+c)\to(q_0/p_0)^{1+c}\ge3^{1+c}`$. This contradicts (9).

In case (a) the right side of (8) is $`O(p)`$. For bounded $`x`$ the left side tends to one, so $`x_i\to\infty`$ uniformly in $`i`$. In case (b) the right side of (8) has upper limit at most $`p_0^2q_0`$, so every limit point of the $`x_i`$ is at least
```math
 1+\frac{2\log(1/p_0)}{\log(1/q_0)}\ge1+\frac{2\log4}{\log(4/3)}\gt10 .
```
Hence $`R(x_i)\ge1001`$ for large $`k`$ in both cases: use (6) in the first and $`R(10)\to(q_0/p_0)^8\ge3^8`$ in the second. This contradicts (9) if $`\ell\le1001`$.

Let $`\ell\gt1001`$. By (7) the members of $`\mathcal G`$ omit on average fewer than $`\ell/1001`$ points of $`A`$. So at least $`g/2`$ members contain at least $`\ell-s`$ points of $`A`$, where $`s=\lfloor\ell/500\rfloor`$. As $`k/N\le0.26`$ for large $`k`$,
```math
 g\le2\binom\ell s\binom{N-\ell+s}{k-\ell+s}
 \le2(500e)^{\ell/500}\left(\frac kN\right)^{\ell-s}\binom Nk,
```
and the right side of (8) is at most
```math
 2.1\,(500e)^{\ell/500}\left(\frac kN\right)^{0.998\ell-2}\le40\cdot0.27^{\,\ell}.
```
Suppose $`x_i\lt X:=3+\log_2\ell`$. Then $`\lceil X\rceil=O(\log k)`$, and the left side of (8) is at least
```math
 \prod_{t=1}^{\lceil X\rceil}\left(1-\frac{k-2}{N-t}\right)\ge0.7^{\,X+1}\ge0.24\,\ell^{-0.52}.
```
This is false for $`\ell\gt1001`$. So $`x_i\ge X`$, and (6) with the monotonicity of $`R`$ gives $`R(x_i)\ge2^{\lfloor x_i\rfloor-2}\ge\ell`$, contradicting (9). ∎

## 3. Shifting into a few points

Let $`T'\subseteq T`$ have $`m`$ points, where $`m`$ is 5 or 6. For $`u\notin T'`$ and $`j\in T'`$ replace $`F\in\mathcal F`$ by $`(F\setminus\{u\})\cup\{j\}`$ whenever $`u\in F`$, $`j\notin F`$ and the new set is not in $`\mathcal F`$. This keeps the size of the family and the intersection property, and no degree in $`T'`$ decreases ([Huang and Rao, Section 2](https://arxiv.org/pdf/2602.01692v3#page=3)). Repeat for all such pairs until nothing changes. The process stops, because each effective step raises the sum of the degrees in $`T'`$. Let $`\mathcal F'`$ be the result. Then $`|\mathcal F'|=|\mathcal F|`$, all degrees in $`T'`$ still exceed $`D_\ell(n,k)`$, and
```math
 F\in\mathcal F',\ u\in F\setminus T',\ j\in T'\setminus F\ \Longrightarrow\ (F\setminus\{u\})\cup\{j\}\in\mathcal F'. \tag{10}
```

For $`X\subseteq T'`$ let $`\mathcal F'(X)`$ consist of the sets $`F\setminus X`$ with $`F\in\mathcal F'`$ and $`F\cap T'=X`$. These are $`(k-|X|)`$-sets on $`n-m`$ points. Let $`\alpha_X`$ be the density of $`\mathcal F'(X)`$.

**Lemma 2.** Let $`X,Y\subseteq T'`$.

1. If $`X\subseteq Y`$, then $`\alpha_X\le\alpha_Y`$.
2. If $`X\cap Y=\emptyset`$, any member of $`\mathcal F'(X)`$ and any member of $`\mathcal F'(Y)`$ have at least $`r=m+1-|X|-|Y|`$ common points.

*Proof.* By (10), $`\mathcal F'(X\cup\{j\})`$ contains all sets obtained by deleting one point from a member of $`\mathcal F'(X)`$. The density of this shadow is at least $`\alpha_X`$, by counting inclusions. For the second part take $`F,F'\in\mathcal F'`$ with traces $`X`$ and $`Y`$. If they had at most $`m-|X|-|Y|`$ common points, we could use (10) to replace these points in $`F`$ by distinct points of $`T'\setminus(X\cup Y)`$. The result would be a member of $`\mathcal F'`$ disjoint from $`F'`$. ∎

**Lemma 3.** Let $`\mathcal A`$ and $`\mathcal B`$ be families of $`a`$-sets and $`b`$-sets on $`[M]`$ such that $`|A\cap B|\ge r`$ for all $`A\in\mathcal A`$, $`B\in\mathcal B`$, with $`r\ge1`$ fixed, $`M\to\infty`$ and $`a/M,b/M\to p_0`$. Let $`\alpha,\alpha'`$ be their densities.

1. If $`p_0\gt0`$, then $`\alpha\alpha'\le\beta^{2r}+o(1)`$.
2. If $`p_0=0`$ and $`a,b\le p'M`$ with $`p'\to0`$, then $`\alpha\alpha'=O(p'^{\,2r})`$.
3. If $`p_0\gt0`$ and $`\alpha\to p_0^x`$ with $`x\ge0`$, then $`\alpha'\le1-q_0^x+o(1)`$. Also $`\min(\alpha,\alpha')\le p_0+o(1)`$.

*Proof.* Part 3 follows from (3). For its last statement, if $`\alpha\gt p_0+c`$ then the corresponding $`x`$ is less than one by a fixed amount, and $`1-q_0^x\lt p_0`$.

For parts 1 and 2 apply the usual shifts that replace a point by a smaller one, simultaneously to both families. They keep the sizes and the condition $`|A\cap B|\ge r`$. So we may assume that both families are closed under such replacements.

*Claim (Frankl, The shifting technique in extremal set theory, 1987).* For all $`A\in\mathcal A`$ and $`B\in\mathcal B`$ there is an $`i`$ with $`|A\cap[i]|+|B\cap[i]|\ge i+r`$.

Suppose the claim fails for a pair $`(A,B)`$, and choose such a pair with $`|A\cap B|`$ as small as possible. Let $`j`$ be the $`r`$th smallest point of $`A\cap B`$. Then $`|(A\cup B)\cap[j]|+r\lt j+r`$, so some $`i\lt j`$ lies outside $`A\cup B`$. Put $`A'=(A\setminus\{j\})\cup\{i\}\in\mathcal A`$. For $`i\le s\lt j`$ the set $`A\cup B`$ misses $`i`$ and $`A\cap B`$ has fewer than $`r`$ points in $`[s]`$. Hence $`|A'\cap[s]|+|B\cap[s]|\le1+(s-1)+(r-1)`$. For other $`s`$ the sum is the same as for $`A`$. So the claim fails for $`(A',B)`$, and $`|A'\cap B|=|A\cap B|-1`$, a contradiction.

Let $`\lambda(A)=\max_{0\le i\le M}(2|A\cap[i]|-i)\ge0`$, and let $`u`$ and $`v`$ be the smallest values of $`\lambda`$ on $`\mathcal A`$ and $`\mathcal B`$. For sets attaining them, $`|A\cap[i]|+|B\cap[i]|\le i+(u+v)/2`$ for every $`i`$. The claim gives $`u+v\ge2r`$. So $`\alpha\alpha'`$ is at most the product of the probabilities that $`\lambda\ge u`$ for a random $`a`$-set and $`\lambda\ge v`$ for a random $`b`$-set. We may lower $`u,v`$ to nonnegative integers with sum $`2r`$.

If $`p_0\gt0`$, the event $`\lambda\ge u`$ says that a walk with steps $`+1`$ for points of the set and $`-1`$ for other points reaches $`u`$. For a random $`a`$-set the first $`L`$ steps converge in law to independent steps with probability $`p_0`$ of $`+1`$. By Hoeffding's inequality for sampling without replacement, the probability that the walk is nonnegative at some time after $`L`$ is at most $`\sum_{i\gt L}e^{-ci}`$ with $`c\gt0`$ fixed. So the probability of reaching $`u`$ tends to $`\beta^u`$, the value for the walk with independent steps.

If $`p_0=0`$, the union bound gives for $`u\ge1`$
```math
 \Pr(\lambda\ge u)\le\sum_{i\ge u}\binom i{\lceil(i+u)/2\rceil}p'^{\,\lceil(i+u)/2\rceil}
 \le p'^{\,u}\sum_{t\ge0}2^{u+t}p'^{\,t/2}=O(p'^{\,u}).
```
This proves the lemma. ∎

**Limits.** For $`p_0\gt0`$ pass to a subsequence on which every $`\alpha_X`$ converges, and denote the limit by $`\alpha_X`$ as well. Put
```math
 w_j=p_0^{\,j-1}q_0^{\,m-j}\quad(1\le j\le m),\qquad
 \delta_i=\sum_{i\in X\subseteq T'}w_{|X|}\,\alpha_X .
```
As $`\binom{n-m}{k-j}/\binom{n-1}{k-1}\to w_j`$, the degree of $`i\in T'`$ in $`\mathcal F'`$ divided by $`\binom{n-1}{k-1}`$ tends to $`\delta_i`$. Hence $`\delta_i\ge p_0`$ for all $`i\in T'`$. If $`\ell=4`$, then $`\delta_i\ge p_0+p_0^3q_0`$.

We drop the index 0 of $`p_0,q_0`$ in Sections 4 and 5. For disjoint $`X,Y`$ Lemma 3 gives
```math
 \alpha_X\alpha_Y\le\beta^{2(m+1-|X|-|Y|)},\qquad \min(\alpha_X,\alpha_Y)\le p,\qquad
 \alpha_X=p^x\ \Rightarrow\ \alpha_Y\le1-q^x. \tag{11}
```
The last statement includes $`x=\infty`$ for $`\alpha_X=0`$. We write $`X^c=T'\setminus X`$. We say that a set **has weight** $`j`$ for $`W\subseteq T'`$ if it contains $`j`$ points of $`W`$. Then $`\sum_{i\in W}\delta_i`$ is the sum of $`|X\cap W|\,w_{|X|}\alpha_X`$ over $`X`$, and we group each $`X`$ with $`X^c`$. The following comparison is used repeatedly. For $`\alpha_X=p^x`$, $`|X|=j\lt m/2`$ and weights $`a,b`$ with $`b\gt0`$,
```math
 a\,w_j\alpha_X+b\,w_{m-j}\alpha_{X^c}\le b\,w_{m-j}\quad\text{whenever}\quad a\,\beta^x\le b\,\beta^{\,m-2j}, \tag{12}
```
because $`w_j/w_{m-j}=\beta^{-(m-2j)}`$ and $`p^x=\beta^xq^x`$.

Numerical values below are at $`p=\frac14`$. They bound the expressions for all $`0\lt p\le\frac14`$, since each term $`p^aq^b`$ that occurs with $`a\ge1`$ is increasing for $`p\le a/(a+b)`$. The two exceptions $`pq^4`$ and $`pq^5`$ are at most $`0.082`$ and $`0.067`$.

## 4. Five points

Let $`\ell=4`$ and $`p_0\gt0`$. Take $`T'=T`$, so $`m=5`$. We may replace $`\mathcal F`$ by $`\mathcal F'`$, which is a counterexample too. Here $`w_1=q^4`$, $`w_2=pq^3`$, $`w_3=p^2q^2`$, $`w_4=p^3q`$, $`w_5=p^4`$. Let
```math
 \delta_{\mathcal L}=6w_3+4w_4+w_5
```
be the value of each $`\delta_i`$ for the family $`\mathcal L`$. A direct expansion gives
```math
 p+p^3q-\delta_{\mathcal L}=p(1-4p)(1-p)^2\ge0. \tag{13}
```

Let $`\Gamma`$ be the graph of the pairs $`X\subset T`$ with $`\alpha_X\gt p`$. By (11) its edges pairwise intersect. So $`\Gamma`$ is empty, a triangle, or a star with at most four leaves.

### 4.1. No edges

All pairs have $`\alpha\le p`$, and so do all single points by Lemma 2. For single points $`i\ne j`$ (11) gives $`\alpha_i\alpha_j\le\beta^8`$, so all but at most one of them, say point 1, have $`\alpha_i\le\beta^4\le p^3`$. Let $`W=\{2,3,4,5\}`$ and use (12).

* A pair $`\{1,j\}`$ has weight 1 and its complement weight 3. As $`\beta^x\le\beta\lt3\beta`$, the two contribute at most $`3w_3`$, with equality only if $`x=\infty`$.
* A pair $`\{i,j\}\subset W`$ has weight 2 and its complement weight 2. They contribute at most $`2w_3`$.
* A point $`j\in W`$ has weight 1 and its complement weight 3. Here $`x\ge3`$, so they contribute at most $`3w_4`$. The complement of $`\{1\}`$ contributes at most $`4w_4`$, and $`T`$ at most $`4w_5`$.

The total is at most $`24w_3+16w_4+4w_5=4\delta_{\mathcal L}`$. So $`4(p+p^3q)\le4\delta_{\mathcal L}`$. By (13) this forces $`p_0=\frac14`$ and equality throughout. In particular $`\alpha_{1j}=0`$ for all $`j`$, and $`\alpha_1=0`$ by Lemma 2. Now add all five $`\delta_i`$ in the same way. A pair and its complement have weights 2 and 3, a point and its complement 1 and 4, and all points have $`x\ge3`$. The total is at most $`5\delta_{\mathcal L}`$, with equality only if every pair has $`x=\infty`$. Hence $`\alpha_X=0`$ for $`|X|\le2`$ and $`\alpha_X=1`$ for $`|X|\ge3`$.

This is excluded by an exact count. Let $`1\le|X|\le2`$, and suppose that $`\mathcal F(X)`$ has $`s\gt0`$ members. Put $`M=n-5`$, $`a=k-|X|`$, $`b=k-5+|X|`$ and $`s=\binom{M-x}{M-a}`$. The density of $`\mathcal F(X)`$ tends to zero, so $`x\to\infty`$. By Section 1 at least $`\binom{M-x}b`$ of the $`b`$-sets are disjoint from a member of $`\mathcal F(X)`$ and thus missing from $`\mathcal F(X^c)`$. Their number divided by $`s`$ is
```math
 \prod_{i=0}^{M-a-b-1}\frac{b+1+i}{a-x+1+i},
```
which increases with $`x`$. At $`x=10`$ it tends to $`3^{\,10-(a-b)}\ge3^7`$. So $`|X^c|`$ times the number of missing sets exceeds $`|X|s`$, and
```math
 \sum_{i\in T}d_i(\mathcal F)=\sum_{X\subseteq T}|X|\,|\mathcal F(X)|
 \le\sum_{|X|\ge3}|X|\binom{n-5}{k-|X|}=5\,d_5(\mathcal L).
```
So $`d_5(\mathcal F)\le d_5(\mathcal L)\le D_4(n,k)`$ by (2) and $`n\ge4k-4`$. This contradicts the choice of $`\mathcal F`$.

### 4.2. A triangle or a star with at most three leaves

Let $`e`$ be an edge of $`\Gamma`$. By (11), pairs disjoint from $`e`$ have $`\alpha\le\eta:=\beta^4/p`$, points outside $`e`$ have $`\alpha\le\zeta:=\beta^6/p\le p^3`$, and $`\alpha_{e^c}\le p`$.

*Two uncovered points.* Suppose that $`\Gamma`$ misses the points 4 and 5, and let $`e=\{1,2\}`$. Take $`W=\{4,5\}`$.

* The six pairs with one point in $`W`$ are not edges. By (12) each contributes at most $`w_3`$ together with its complement, which also has weight 1.
* The pair $`\{4,5\}`$ contributes at most $`2w_2\eta`$. The complements of $`\{1,2\},\{1,3\},\{2,3\}`$ contribute at most $`2w_3(p+1+1)`$.
* The points 4 and 5 with their complements contribute at most $`2w_4`$, since $`x\ge3`$. The complements of 1, 2, 3 contribute at most $`6w_4`$, and $`T`$ at most $`2w_5`$.

Dividing by $`p`$ gives
```math
 \frac{\delta_4+\delta_5}p\le10pq^2+2p^2q^2+\frac{2p^3}q+8p^2q+2p^3\le1.925\lt2 .
```
One of the two is less than $`p`$, a contradiction. This covers the triangle and the stars with one or two leaves.

*Three leaves.* Let the edges be $`\{1,2\},\{1,3\},\{1,4\}`$. We bound $`\delta_5`$. We have $`\alpha_5\le\zeta`$ and $`\alpha_{15}\le p`$. The other pairs containing 5 are disjoint from an edge. The triples $`\{i,j,5\}`$ with $`i,j\in\{2,3,4\}`$ are complements of edges. So
```math
 \frac{\delta_5}p\le\frac{p^4}{q^2}+q^3(p+3\eta)+pq^2(3+3p)+4p^2q+p^3
 =\frac{p^4}{q^2}+pq^3+\frac{3p^3}q+3pq^2(1+p)+4p^2q+p^3\le0.906\lt1 .
```

### 4.3. A star with four leaves

Now $`\alpha_{1i}\gt p`$ for $`i=2,\ldots,5`$. Let $`z=1`$. The limit of $`\gamma`$ from Section 2 is the sum of $`p^{|X|}q^{4-|X|}\alpha_X`$ over $`X\subseteq\{2,3,4,5\}`$. Triples are complements of edges, and every smaller $`X`$ is disjoint from an edge. By (11),
```math
\begin{aligned}
 \lim\gamma&\le p^4+4p^3q\cdot p+6p^2q^2\cdot\frac{\beta^4}p+4pq^3\cdot\frac{\beta^6}p+q^4\cdot\frac{\beta^8}p\\  &=p^4\left(1+4q+\frac{6p}{q^2}+\frac{4p^2}{q^3}+\frac{p^3}{q^4}\right).
\end{aligned}
```
Here $`p^2`$ times the bracket is increasing and at most $`0.457`$, while $`q^2\ge0.5625`$. So $`\lim\gamma\lt p^2q^2`$, and Lemma 1(c) gives a contradiction. This proves the theorem for $`\ell=4`$ when $`p_0\gt0`$.

## 5. Six points

Let $`\ell\ge5`$ and $`p_0\gt0`$. Choose any six points $`T'\subseteq T`$, so $`m=6`$ and $`w_j=p^{j-1}q^{6-j}`$. We use only $`\delta_i\ge p`$ for the six points.

Let $`\Gamma`$ be the graph of the pairs with $`\alpha\gt p^2`$. Disjoint pairs have $`\alpha_X\alpha_Y\le\beta^6\le p^4`$, because $`p\le q^3`$. So the edges of $`\Gamma`$ pairwise intersect.

### 5.1. No edges

All pairs and points have $`\alpha\le p^2`$. All but at most one point have $`\alpha\le\beta^5`$. Take $`W=T'`$. By (12) with $`x\ge2`$ a pair and its complement contribute at most $`4w_4`$. Two complementary triples have $`\alpha_X+\alpha_{X^c}\le1`$ by (11) and contribute at most $`3w_3`$. The points contribute at most $`5w_1\beta^5+w_1p^2`$. Hence
```math
 \frac1p\sum_{i\in T'}\delta_i\le30pq^3+60p^2q^2+30p^3q+6p^4+5p^4+pq^5\le5.74\lt6,
```
a contradiction.

### 5.2. Two uncovered points

Let $`e`$ be an edge. By (11), pairs disjoint from $`e`$ have $`\alpha\le\eta:=\beta^6/p^2`$, points outside $`e`$ have $`\alpha\le\zeta:=\beta^8/p^2`$, triples disjoint from $`e`$ have $`\alpha\le\tau:=\beta^4/p^2`$, and $`\alpha_{e^c}\le1-q^2`$.

Suppose that $`\Gamma`$ misses 5 and 6, and let $`e=\{1,2\}`$. Take $`W=\{5,6\}`$.

* The points 5 and 6 contribute at most $`2w_1\zeta`$, the six 5-sets at most $`10w_5`$, and $`T'`$ at most $`2w_6`$.
* The eight pairs with one point in $`W`$ have $`x\ge2`$. With their complements they contribute at most $`8w_4`$ by (12). The pair $`\{5,6\}`$ contributes at most $`2w_2\eta`$. The complements of the six pairs in $`\{1,2,3,4\}`$ contribute at most $`2w_4(5+1-q^2)`$.
* The twelve triples with one point in $`W`$ form six complementary pairs, contributing at most $`6w_3`$. The triples $`\{i,5,6\}`$ contribute at most $`2w_3(2+2\tau)`$.

Therefore
```math
 \frac{\delta_5+\delta_6}p\le\frac{2p^5}{q^3}+10p^3q+2p^4+8p^2q^2+\frac{2p^4}{q^2}+2p^2q^2(6-q^2)+10pq^3+\frac{4p^3}q\le1.946\lt2,
```
a contradiction. This covers a triangle and all stars with at most three leaves.

### 5.3. A star with at least four leaves

Let $`\{1,2\},\ldots,\{1,5\}`$ be edges. We claim that $`\alpha_{16}\gt p`$. Suppose not, and bound $`\delta_6`$. The pairs $`\{j,6\}`$ with $`2\le j\le5`$, the triples $`\{i,j,6\}`$ with $`2\le i\lt j\le5`$ and the point 6 are disjoint from an edge. The four 4-sets that contain 6 and miss 1 are complements of edges. So
```math
 \frac{\delta_6}p\le\frac{p^5}{q^3}+q^4(p+4\eta)+pq^3(4+6\tau)+p^2q^2(6+4(1-q^2))+5p^3q+p^4\le0.994\lt1,
```
a contradiction. Since $`p\gt p^2`$, all five pairs $`\{1,i\}`$ are edges, and the claim applies to each of them in turn. So $`\alpha_{1i}\gt p`$ for $`2\le i\le6`$.

**The shifted family.** Use the notation of Section 2 for $`\mathcal F'`$ with $`z=1`$ and $`A'=\{2,\ldots,6\}`$, with primes on $`\mathcal G',\mathcal H',g',\gamma'`$. As in 4.3,
```math
\begin{aligned}
 \lim\gamma'&\le p^5+5p^4q\cdot p+10p^3q^2\cdot\frac{\beta^4}p+10p^2q^3\cdot\frac{\beta^6}p+5pq^4\cdot\frac{\beta^8}p+q^5\cdot\frac{\beta^{10}}p\\  &=p^5\left(1+5q+\frac{10p}{q^2}+\frac{10p^2}{q^3}+\frac{5p^3}{q^4}+\frac{p^4}{q^5}\right).
\end{aligned}
```
Denote the bracket by $`S`$. The function $`p^3S`$ is increasing and at most $`0.171`$, while $`q^6\ge0.177`$. The right side of (8) therefore has upper limit at most $`p^3qS\lt q^7`$, so $`x_i\ge7`$ for large $`k`$ and all $`i\in A'`$ with $`e_i\gt0`$. As $`R(7)\to(q/p)^5\ge243`$, (7) gives $`e_i\lt g'/240`$. Fewer than $`g'/48`$ members of $`\mathcal G'`$ miss a point of $`A'`$, so $`g'\le\frac{48}{47}\binom{N-5}{k-5}`$.

By (4), $`d_{\mathcal H'}(i)\lt g'`$ for $`i\in A'`$. So $`\mathcal F'`$ contains all but $`5g'`$ of the $`k`$-sets that contain 1 and meet $`A'`$. Therefore
```math
 \liminf\frac{|\mathcal F'|}{\binom{n-1}{k-1}}\ge1-q^5-5.2\,p^4q. \tag{14}
```

**The original family.** We have $`|\mathcal F|=|\mathcal F'|`$. Let $`z`$ be a point of largest degree in $`\mathcal F`$. By [Kupavskii and Zakharov, Theorem 2](https://arxiv.org/pdf/1611.03129v2#page=6) with $`u=4`$, if at least $`\binom{n-5}{n-k-1}`$ members of $`\mathcal F`$ avoid $`z`$, then
```math
 |\mathcal F|\le\binom{n-1}{k-1}+\binom{n-5}{n-k-1}-\binom{n-5}{k-1}.
```
Divided by $`\binom{n-1}{k-1}`$, the right side tends to $`1+p^3q-q^4`$. By (14) this would give $`pq(q^3-p^2-5.2p^3)\le0`$, but the bracket is at least $`0.27`$. So fewer than $`\binom{n-5}{k-4}`$ members of $`\mathcal F`$ avoid $`z`$, and $`\limsup\gamma\le p^4`$. Lemma 1(b) gives a contradiction. This proves the theorem for $`p_0\gt0`$.

## 6. Sparse families

Let $`p_0=0`$ and $`\ell\ge4`$. Choose any five points $`T'\subseteq T`$ and shift into them, so $`m=5`$. We have $`\binom{n-5}{k-j}/\binom{n-1}{k-1}=(1+o(1))p^{j-1}`$ for $`1\le j\le5`$. The degree conditions become
```math
 \alpha_i+p\sum_{j\in T'\setminus\{i\}}\alpha_{ij}+O(p^2)\ge(1-o(1))p\qquad(i\in T'). \tag{15}
```
By Lemmas 2 and 3, $`\alpha_X\alpha_Y=O(p^{2(6-|X|-|Y|)})`$ for disjoint $`X,Y`$. In particular, all but at most one point have $`\alpha_i=O(p^4)`$. Let $`\Gamma`$ be the graph of the pairs with $`\alpha\gt\frac15`$. Its edges pairwise intersect for small $`p`$. By (15) every point with $`\alpha_i=O(p^4)`$ lies on an edge. So $`\Gamma`$ covers at least four points, and it is a star with center $`z'`$ and at least three leaves. A point not covered by $`\Gamma`$ would be disjoint from an edge and would have $`\alpha_i=O(p^6)`$. So it would be covered after all. Hence $`\Gamma`$ has four leaves.

Let $`i`$ be a leaf. Then $`\alpha_i=O(p^6)`$, and for another leaf $`j`$ the pair $`\{i,j\}`$ is disjoint from an edge, so $`\alpha_{ij}=O(p^4)`$. By (15), $`\alpha_{z'i}\ge1-o(1)`$ for all four leaves. Counting only members whose trace is one of these pairs,
```math
 |\mathcal F|=|\mathcal F'|\ge(4-o(1))\,p\binom{n-1}{k-1}.
```
Let $`z`$ be a point of largest degree in $`\mathcal F`$. If at least $`\binom{n-4}{n-k-1}`$ members avoid $`z`$, the theorem of Kupavskii and Zakharov with $`u=3`$ gives
```math
 |\mathcal F|\le\binom{n-1}{k-1}+\binom{n-4}{k-3}-\binom{n-4}{k-1}=(3+o(1))\,p\binom{n-1}{k-1},
```
a contradiction. So fewer than $`\binom{n-4}{k-3}\le p^2\binom{n-1}{k-1}`$ members avoid $`z`$. Since $`\binom{n-1}{k-1}=\frac k{n-k}\binom{n-1}k`$, this means $`\gamma=O(p^3)`$. Lemma 1(a) gives a contradiction and completes the proof of the theorem. The statement for $`2k\lt n\lt4k-4`$ is (2). ∎
