# The largest degrees of an intersecting family from order $`4k-4`$

Claude Opus 5.6 and Cinna Davis · 27 December 2026 · [Research record](https://github.com/1337isnot1337/solved-conjectures/issues/3543)

For a family $`\mathcal F`$ of $`k`$-subsets of $`[n]`$, list the numbers of members containing the individual points in decreasing order as $`d_1\ge\cdots\ge d_n`$. The family is intersecting if any two members meet. Put
```math
 D_\ell(n,k)=\binom{n-2}{k-2}+\binom{n-\ell-1}{k-\ell}.
```

**Theorem.** Let $`4\le\ell\le k`$ and $`n\ge4k-4`$. Every intersecting family $`\mathcal F`$ of $`k`$-subsets of $`[n]`$ satisfies
```math
 d_{\ell+1}(\mathcal F)\le D_\ell(n,k). \tag{1}
```
For $`\ell=4`$ and $`2k\lt n\lt4k-4`$ the bound fails.

[Huang and Rao, Question 5.5](https://arxiv.org/pdf/2602.01692v3#page=12) ask whether there is an absolute constant $`C`$ such that (1) holds for all $`4\le\ell\le k`$ and $`n\gt Ck`$, and what the smallest such constant is. The theorem answers both questions. The smallest constant is 4: if $`C\lt4`$, take $`k`$ large, $`\ell=4`$ and $`n=4k-5`$. In the notation of [Frankl and Wang, Problem 1.10](https://arxiv.org/pdf/2511.15508v1#page=3) it gives $`n_0(k,\ell)\le4k-5`$ for all $`4\le\ell\le k`$, with equality for $`\ell=4`$.

**Earlier ranges.** [Frankl and Wang, Theorem 1.12](https://arxiv.org/pdf/2511.15508v1#page=4) proved (1) for $`n\gt2\ell^2k`$. [Huang and Rao, Theorem 1.6](https://arxiv.org/pdf/2602.01692v3#page=2) proved it for $`\varepsilon k\le\ell\le k+1`$, $`n\gt C_\varepsilon k`$ and large $`k`$. The [first version](https://arxiv.org/pdf/2602.01692v1#page=2) of their paper stated it for $`20\le\ell\le k`$ and $`n\gt k^2/\ell+64k`$.

Two families explain the bound and the order $`4k-4`$.

* All $`k`$-sets that contain 1 and meet $`\{2,\ldots,\ell+1\}`$, together with all $`k`$-sets containing $`\{2,\ldots,\ell+1\}`$. The points $`2,\ldots,\ell+1`$ have degree exactly $`D_\ell(n,k)`$, so (1) is sharp.
* The family $`\mathcal L`$ of all $`k`$-sets with at least three points in $`[5]`$. Its five largest degrees equal $`6\binom{n-5}{k-3}+4\binom{n-5}{k-4}+\binom{n-5}{k-5}`$. By [Frankl and Wang, Example 1.13](https://arxiv.org/pdf/2511.15508v1#page=4)
```math
 d_5(\mathcal L)-D_4(n,k)=3\binom{n-5}{k-3}-\binom{n-5}{k-2}, \tag{2}
```
which is positive exactly when $`n-k-2\lt3(k-2)`$, that is $`n\lt4k-4`$.

**Outline.** Suppose (1) fails. We move the family into five or six of its points of largest degree by shifting. Members with disjoint traces on those points then meet in several points elsewhere, which bounds the product of the numbers of members with these traces. Counting degrees shows that almost every member contains one point $`z`$. Each member avoiding $`z`$ excludes many sets through $`z`$, and Kruskal–Katona shows that one of the $`\ell+1`$ points loses more than it gains.

**Conventions.** Binomial coefficients $`\binom ab`$ with integers $`b\lt0`$ or $`b\gt a\ge0`$ are zero. Throughout, $`4\le\ell\le k`$ and $`n\ge4k-4`$. We assume that (1) fails for $`\mathcal F`$, and $`T`$ is a set of $`\ell+1`$ points of degree more than $`D_\ell(n,k)`$.

## 1. Two counting lemmas

**Kruskal–Katona.** We use the [Lovász form](https://arxiv.org/pdf/1009.2375v2#page=1). If a nonempty family of $`w`$-sets has $`\binom yw`$ members with $`y\ge w`$ real, then at least $`\binom yu`$ sets of size $`u\le w`$ lie inside its members.

**Lemma 1.** Let $`\mathcal A`$ be a nonempty family of $`a`$-sets on $`M`$ points, let $`a+b\le M`$, and write $`|\mathcal A|=\binom{M-x}{M-a}`$ with $`0\le x\le a`$. Let $`\mathcal B`$ be the family of $`b`$-sets that are disjoint from some member of $`\mathcal A`$.

1. $`|\mathcal B|\ge\binom{M-x}b`$. In particular, if $`c\le a`$ is a nonnegative integer and $`|\mathcal A|\gt\binom{M-c}{M-a}`$, then $`|\mathcal B|\ge\binom{M-c}b`$.
2. If $`c`$ is an integer with $`\max(0,a-b)\le c\le a`$ and $`|\mathcal A|\le\binom{M-c}{M-a}`$, then $`|\mathcal B|\ge|\mathcal A|`$.

*Proof.* The complements of the members of $`\mathcal A`$ are $`(M-a)`$-sets, and $`\mathcal B`$ consists of the $`b`$-sets inside them. This gives the first part, as $`\binom yb`$ is increasing for $`y\ge b`$. For the second part, $`x\ge c\ge a-b`$. For $`y\ge M-a`$ the quotient $`\binom yb/\binom y{M-a}`$ is a constant divided by $`\prod_{b\le s\lt M-a}(y-s)`$, so it does not decrease as $`x=M-y`$ grows. If $`a\ge b`$, it equals 1 at $`x=a-b`$. If $`a\lt b`$, it is at least its value $`\binom Mb/\binom Ma`$ at $`x=0`$, which is at least 1 because $`a\lt b\le M-a`$. ∎

**Lemma 2.** Let $`r\ge1`$, let $`a,b\le(M+1)/2`$, and let $`\mathcal A,\mathcal B`$ be families of $`a`$-sets and $`b`$-sets on $`[M]`$ with $`|A\cap B|\ge r`$ for all $`A\in\mathcal A`$, $`B\in\mathcal B`$. Then there are integers $`u,v\ge0`$ with $`u+v=2r`$ and
```math
 |\mathcal A|\,|\mathcal B|\le\binom M{a-u}\binom M{b-v}.
```

*Proof.* We may assume that both families are nonempty. Apply the usual shifts that replace a point by a smaller one, simultaneously to both families. They keep the sizes and the condition $`|A\cap B|\ge r`$. So we may assume that both families are closed under such replacements.

*Claim (Frankl, The shifting technique in extremal set theory, 1987).* For all $`A\in\mathcal A`$ and $`B\in\mathcal B`$ there is an $`i`$ with $`|A\cap[i]|+|B\cap[i]|\ge i+r`$.

Suppose the claim fails for a pair $`(A,B)`$, and choose such a pair with $`|A\cap B|`$ as small as possible. Let $`j`$ be the $`r`$th smallest point of $`A\cap B`$. Then $`|(A\cup B)\cap[j]|+r\lt j+r`$, so some $`i\lt j`$ lies outside $`A\cup B`$. Put $`A'=(A\setminus\{j\})\cup\{i\}\in\mathcal A`$. For $`i\le s\lt j`$ the set $`A\cup B`$ misses $`i`$ and $`A\cap B`$ has fewer than $`r`$ points in $`[s]`$. Hence $`|A'\cap[s]|+|B\cap[s]|\le1+(s-1)+(r-1)`$. For other $`s`$ the sum is the same as for $`A`$. So the claim fails for $`(A',B)`$, and $`|A'\cap B|=|A\cap B|-1`$, a contradiction.

Let $`\lambda(A)=\max_{0\le i\le M}(2|A\cap[i]|-i)\ge0`$, and let $`u`$ and $`v`$ be the smallest values of $`\lambda`$ on $`\mathcal A`$ and $`\mathcal B`$. For sets attaining them, $`|A\cap[i]|+|B\cap[i]|\le i+(u+v)/2`$ for every $`i`$. The claim gives $`u+v\ge2r`$.

It remains to count the $`a`$-sets with $`\lambda\ge u`$. They correspond to walks from 0 with $`a`$ steps $`+1`$ and $`M-a`$ steps $`-1`$ that reach $`u`$. For $`u=0`$ there are $`\binom Ma`$. For $`u\ge1`$ the walk ends at $`2a-M\le1\le u`$. Reflecting the part after the first visit to $`u`$ gives a bijection with the walks ending at $`2u-2a+M`$. There are $`\binom M{a-u}`$ of them. The same holds for $`b`$ and $`v`$. As $`\binom M{a-u}`$ does not increase with $`u`$, we may lower $`u`$ and $`v`$ until their sum is $`2r`$. ∎

## 2. A point in almost all members

Let $`z`$ be a point and $`V=[n]\setminus\{z\}`$. Let $`\mathcal G`$ consist of the members of $`\mathcal F`$ avoiding $`z`$ and put $`g=|\mathcal G|`$. Let $`\mathcal H`$ consist of the $`(k-1)`$-sets $`L\subset V`$ with $`L\cup\{z\}\notin\mathcal F`$. Every $`(k-1)`$-subset of $`V`$ disjoint from a member of $`\mathcal G`$ belongs to $`\mathcal H`$.

Suppose that each point $`i`$ of a set $`A\subseteq V`$ has degree more than $`\binom{n-2}{k-2}+\Delta`$ in $`\mathcal F`$, where $`\Delta\ge0`$. As $`\binom{n-2}{k-2}`$ sets of size $`k`$ contain both $`z`$ and $`i`$,
```math
 d_{\mathcal G}(i)-d_{\mathcal H}(i)\gt\Delta\qquad(i\in A). \tag{3}
```
Let $`e_i`$ be the number of members of $`\mathcal G`$ that miss $`i`$. If $`e_i\gt0`$, write $`e_i=\binom{n-2-x_i}{n-2-k}`$ with $`0\le x_i\le k`$. The members counted by $`e_i`$ lie in the $`n-2`$ points of $`V\setminus\{i\}`$. The $`(k-2)`$-sets there that are disjoint from one of them give, after adding $`i`$, members of $`\mathcal H`$. By Lemma 1
```math
 d_{\mathcal H}(i)\ge\binom{n-2-x_i}{k-2}=R(x_i)\,e_i,\qquad R(x)=\binom{n-2-x}{k-2}/\binom{n-2-x}{n-2-k}. \tag{4}
```
As in the proof of Lemma 1, $`R`$ increases on $`[0,k]`$. For an integer $`c`$ with $`2\le c\le k`$,
```math
 R(c)=\binom{n-2-c}{k-2}/\binom{n-2-c}{k-c}=\prod_{s=0}^{c-3}\frac{n-k-2-s}{k-2-s}\ge\left(\frac{n-k-2}{k-2}\right)^{c-2}\ge3^{c-2}, \tag{5}
```
because $`n-k-2\ge3(k-2)`$. Since $`d_{\mathcal G}(i)\le g`$, (3) and (4) give for each $`i\in A`$ with $`e_i\gt0`$
```math
 \binom{n-2-x_i}{k-2}\lt g,\qquad e_i\lt g/R(x_i). \tag{6}
```
The left side of the first inequality decreases as $`x_i`$ grows on $`[0,k]`$, since $`n-2-k\ge k-2`$.

**Lemma 3.** The following cannot occur.

* (a) $`\ell=4`$ and $`g\le\binom{n-5}{k-2}`$ for some point $`z`$.
* (b) $`\ell\ge5`$ and $`g\lt\binom{n-5}{k-4}`$ for some point $`z`$.

*Proof.* Choose $`A\subseteq T\setminus\{z\}`$ with $`|A|=\ell`$ and use (3) with $`\Delta=\binom{n-\ell-1}{k-\ell}`$. At most $`\Delta`$ members of $`\mathcal G`$ contain $`A`$. If every $`e_i`$ vanishes, then $`d_{\mathcal G}(i)=g\le\Delta`$, which contradicts (3). Otherwise let $`e_j`$ be the largest. Then
```math
 d_{\mathcal G}(j)=g-e_j\le\Delta+\sum_{i\in A\setminus\{j\}}e_i\le\Delta+(\ell-1)e_j .
```
With (3) and (4) this gives
```math
 R(x_j)\lt\ell-1. \tag{7}
```

(a) By (6), $`\binom{n-2-x_j}{k-2}\lt\binom{n-5}{k-2}`$. So $`x_j\gt3`$ and $`R(x_j)\ge R(3)\ge3`$, which contradicts (7).

(b) For $`4\le t\le\ell`$, (5) and $`\frac{k-t}{n-1-k}\le\frac{k-4}{3k-5}\lt\frac13`$ give
```math
 \binom{n-2-t}{k-2}\ge3^{t-2}\binom{n-2-t}{k-t}=3^{t-2}\,\frac{n-1-k}{n-1-t}\binom{n-1-t}{k-t}\ge\frac34\,3^{t-2}\binom{n-1-t}{k-t}. \tag{8}
```
Let $`t\in[4,\ell]`$ be the largest integer with $`g\le2\binom{n-1-t}{k-t}`$. It exists, since $`t=4`$ has this property. By (8), $`\binom{n-2-t}{k-2}\gt g`$. So (6) gives $`x_i\gt t`$ and $`R(x_i)\ge3^{t-2}`$ whenever $`i\in A`$ and $`e_i\gt0`$.

We claim that $`R(x_i)\ge2(t+1)`$ for these $`i`$. This is clear for $`t\ge5`$. For $`t=4`$ we use $`g\lt\binom{n-5}{k-4}`$. By (8) and $`\frac{k-2}{n-6}\le\frac{k-2}{4k-10}\le\frac3{10}`$,
```math
 \binom{n-7}{k-2}=\left(1-\frac{k-2}{n-6}\right)\binom{n-6}{k-2}\ge\frac7{10}\cdot\frac{27}4\binom{n-5}{k-4}\gt g .
```
So $`x_i\gt5`$ and $`R(x_i)\ge R(5)\ge27`$.

Suppose $`t\lt\ell`$, and take $`t+1`$ points of $`A`$. By (6) at most $`g/2`$ members of $`\mathcal G`$ miss one of them. The others contain all $`t+1`$ points, so $`g\le2\binom{n-1-(t+1)}{k-(t+1)}`$. This contradicts the choice of $`t`$. Hence $`t=\ell`$ and $`R(x_j)\ge3^{\ell-2}\ge\ell-1`$, which contradicts (7). ∎

## 3. Shifting into a few points

Let $`T'\subseteq T`$ have $`m`$ points, where $`m`$ is 5 or 6. For $`u\notin T'`$ and $`j\in T'`$ replace $`F\in\mathcal F`$ by $`(F\setminus\{u\})\cup\{j\}`$ whenever $`u\in F`$, $`j\notin F`$ and the new set is not in $`\mathcal F`$. This keeps the size of the family and the intersection property ([Huang and Rao, Section 2](https://arxiv.org/pdf/2602.01692v3#page=3)), and no degree in $`T'`$ decreases. Repeat for all such pairs until nothing changes. The process stops, because each effective step raises the sum of the degrees in $`T'`$. Let $`\mathcal F'`$ be the result. Then $`|\mathcal F'|=|\mathcal F|`$, all degrees in $`T'`$ still exceed $`D_\ell(n,k)`$, and
```math
 F\in\mathcal F',\ u\in F\setminus T',\ j\in T'\setminus F\ \Longrightarrow\ (F\setminus\{u\})\cup\{j\}\in\mathcal F'. \tag{9}
```

For $`X\subseteq T'`$ let $`\mathcal F'(X)`$ consist of the sets $`F\setminus X`$ with $`F\in\mathcal F'`$ and $`F\cap T'=X`$. These are $`(k-|X|)`$-sets on $`n-m`$ points. Put
```math
 N_X=|\mathcal F'(X)|,\qquad W_j=\binom{n-m}{k-j},\qquad X^c=T'\setminus X .
```
So $`N_X\le W_{|X|}`$, and the degree of $`i\in T'`$ in $`\mathcal F'`$ is the sum of $`N_X`$ over the sets $`X`$ containing $`i`$. More generally, for $`S\subseteq T'`$ the sum of the degrees of the points of $`S`$ is $`\sum_X|X\cap S|\,N_X`$. We call $`|X\cap S|`$ the **weight** of $`X`$.

**Lemma 4.** Let $`X,Y\subseteq T'`$.

1. If $`X\subseteq Y`$ and $`|Y|\le k`$, then $`N_X/W_{|X|}\le N_Y/W_{|Y|}`$.
2. If $`X\cap Y=\emptyset`$ and $`s=2m+2-|X|-|Y|`$, then $`N_XN_Y\le W_{\lfloor s/2\rfloor}W_{\lceil s/2\rceil}`$.
3. If $`N_X\le\binom{n-m-c}{k-|X|-c}`$ for an integer $`c`$ with $`\max(0,m-2|X|)\le c\le k-|X|`$, and $`m-|X|\le k`$, then $`N_X+N_{X^c}\le W_{m-|X|}`$.
4. If $`N_X\gt\binom{n-m-c}{k-|X|-c}`$ for an integer $`c`$ with $`0\le c\le k-|X|`$, and $`m-|X|\le k`$, then $`N_{X^c}\le W_{m-|X|}-\binom{n-m-c}{k-m+|X|}`$.

*Proof.* 1. By (9), $`\mathcal F'(X\cup\{j\})`$ contains all sets obtained by deleting one point from a member of $`\mathcal F'(X)`$. Counting inclusions shows that the density does not decrease.

2. Let $`F,F'\in\mathcal F'`$ have traces $`X`$ and $`Y`$. If they had at most $`m-|X|-|Y|`$ common points, we could use (9) to replace these points in $`F`$ by distinct points of $`T'\setminus(X\cup Y)`$. The result would be a member of $`\mathcal F'`$ disjoint from $`F'`$. So they have at least $`r=m+1-|X|-|Y|`$ common points. The sizes $`k-|X|`$ and $`k-|Y|`$ are at most $`(n-m+1)/2`$, because $`n-m+1\ge4k-4-m+1\ge2k`$ for $`m=5,k\ge4`$ and for $`m=6,k\ge5`$. Lemma 2 gives $`N_XN_Y\le W_{|X|+u}W_{|Y|+v}`$ with $`u+v=2r`$, and the two indices add up to $`s`$. Binomial coefficients are log-concave, so the product is largest when the indices are as equal as possible.

3 and 4. Part 3 is clear if $`N_X=0`$. Every member of $`\mathcal F'(X)`$ meets every member of $`\mathcal F'(X^c)`$. Apply Lemma 1 with $`M=n-m`$, $`a=k-|X|`$ and $`b=k-m+|X|`$. Here $`a+b=2k-m\le M`$, $`a-b=m-2|X|`$ and $`\binom{M-c}{M-a}=\binom{M-c}{a-c}`$. ∎

## 4. Five points

Let $`\ell=4`$, $`T'=T`$ and $`m=5`$, so $`W_j=\binom{n-5}{k-j}`$. For $`j\ge2`$
```math
 \frac{W_{j+1}}{W_j}=\frac{k-j}{n-k-4+j}\le\frac13, \tag{10}
```
and splitting $`\binom{n-2}{k-2}`$ over three points gives
```math
 D_4(n,k)=W_2+3W_3+4W_4+W_5. \tag{11}
```
Put $`E=\binom{n-6}{k-3}=\frac{k-2}{n-5}W_2`$, and let $`\Gamma`$ be the graph of the pairs $`X\subset T`$ with $`N_X\gt E`$. By (10) and $`\frac{n-5}{n-k-2}=1+\frac{k-3}{n-k-2}\le\frac43`$,
```math
 \frac{W_4^2}E=\frac{k-3}{n-k-1}\cdot\frac{n-5}{n-k-2}\,W_4\le\frac49W_4\le\frac4{81}W_2. \tag{12}
```
In particular $`W_4\lt E`$. So no two edges of $`\Gamma`$ are disjoint, by Lemma 4(2) with $`s=8`$. Hence $`\Gamma`$ is empty, a triangle, or a star with at most four leaves.

Let $`e`$ be an edge of $`\Gamma`$. Lemma 4(2) with $`s=8,9,10`$, (10) and (12) give
```math
 N_X\le\frac4{81}W_2,\qquad N_X\le\frac4{243}W_2,\qquad N_X\le\frac4{729}W_2 \tag{13}
```
for a pair $`X`$ disjoint from $`e`$, a point $`X`$ outside $`e`$ and $`X=\emptyset`$, respectively. Lemma 4(4) with $`c=1`$ gives
```math
 N_{e^c}\le W_3-\binom{n-6}{k-3}=\binom{n-6}{k-4}=\frac{k-3}{n-5}W_3\le\frac14W_3. \tag{14}
```
If a pair $`X`$ is not an edge, Lemma 4(3) with $`c=1`$ gives
```math
 N_X+N_{X^c}\le W_3. \tag{15}
```

### 4.1. No edges

By Lemma 4(2) with $`s=10`$, two different points have $`N_iN_j\le W_5^2`$. So all but at most one point, say 1, have $`N_i\le W_5`$. Moreover
```math
 \frac{W_5}{\binom{n-8}{k-4}}=\frac{n-5}{n-k}\cdot\frac{n-6}{n-k-1}\cdot\frac{n-7}{n-k-2}\cdot\frac{k-4}{n-k-3}\le\left(\frac43\right)^3\cdot\frac13\lt1 .
```
So Lemma 4(3) with $`c=3`$ applies to the points $`X=\{j\}`$ with $`j\ge2`$ and gives $`N_X+N_{X^c}\le W_4`$.

Let $`S=\{2,3,4,5\}`$ and add the degrees of its points.

* A pair $`\{1,j\}`$ has weight 1 and its complement weight 3. Together they contribute at most $`3W_3`$ by (15).
* A pair in $`S`$ has weight 2 and its complement weight 2. They contribute at most $`2W_3`$.
* A point $`j\in S`$ has weight 1 and its complement weight 3. They contribute at most $`3W_4`$.
* The set $`S`$ contributes at most $`4W_4`$, and $`T`$ at most $`4W_5`$.

The sum of the four degrees is at most $`24W_3+16W_4+4W_5`$. So some point of $`T`$ has degree at most
```math
 6W_3+4W_4+W_5=D_4(n,k)-(W_2-3W_3)\le D_4(n,k)
```
by (11) and (10). This is a contradiction.

### 4.2. A triangle or a star with at most three leaves

*Two uncovered points.* Suppose that $`\Gamma`$ has an edge and misses the points 4 and 5. This covers the triangle and the stars with one or two leaves. We add the degrees of 4 and 5.

* The six pairs with exactly one point in $`\{4,5\}`$ are not edges, and their complements also have weight 1. By (15) they contribute at most $`6W_3`$.
* The pair $`\{4,5\}`$ is disjoint from an edge and contributes at most $`\frac8{81}W_2`$. The points 4 and 5 lie outside an edge and contribute at most $`\frac8{243}W_2`$.
* The triples containing 4 and 5 are the complements of the pairs in $`\{1,2,3\}`$, and one of these pairs is an edge. By (14) they contribute at most $`2(2+\frac14)W_3`$.
* The sets of size 4 contribute at most $`8W_4`$, and $`T`$ at most $`2W_5`$.

By (11) and $`W_3\le\frac13W_2`$, the sum minus $`2D_4(n,k)`$ is at most
```math
 \frac92W_3+\left(\frac8{81}+\frac8{243}\right)W_2-2W_2\le\left(\frac32+\frac{32}{243}-2\right)W_2\lt0 .
```
So one of the two degrees is less than $`D_4(n,k)`$, a contradiction.

*Three leaves.* Let the edges be $`\{1,2\},\{1,3\},\{1,4\}`$. We bound the degree of 5. The point 5 and the pairs $`\{2,5\},\{3,5\},\{4,5\}`$ are each disjoint from an edge. The pair $`\{1,5\}`$ is not an edge, so $`N_{\{1,5\}}\le E\le\frac{k-2}{4k-9}W_2\le\frac27W_2`$. The triples $`\{i,j,5\}`$ with $`i,j\in\{2,3,4\}`$ are complements of edges. So the degree of 5 is at most
```math
 \left(\frac4{243}+\frac27+\frac{12}{81}\right)W_2+3W_3+\frac34W_3+4W_4+W_5 .
```
By (11) and $`\frac34W_3\le\frac14W_2`$, this minus $`D_4(n,k)`$ is at most $`(\frac4{243}+\frac27+\frac4{27}+\frac14-1)W_2\lt0`$, a contradiction.

### 4.3. A star with four leaves

Let $`z=1`$ be the center, and let $`g`$ be the number of members of $`\mathcal F'`$ avoiding 1. Their traces lie in $`\{2,3,4,5\}`$. The triples there are complements of edges, and every smaller set is disjoint from an edge. By (13), (14) and (10)
```math
 g\le W_4+4\cdot\frac14W_3+\left(6\cdot\frac4{81}+4\cdot\frac4{243}+\frac4{729}\right)W_2\le\left(\frac19+\frac13+\frac{268}{729}\right)W_2=\frac{592}{729}W_2\lt\binom{n-5}{k-2}.
```
The family $`\mathcal F'`$ also violates (1), with the same set $`T`$. Lemma 3(a) applied to $`\mathcal F'`$ gives a contradiction. This proves the theorem for $`\ell=4`$.

## 5. Six points

Let $`\ell\ge5`$, so $`k\ge5`$. Choose six points $`T'\subseteq T`$, so $`m=6`$ and $`W_j=\binom{n-6}{k-j}`$. We use only that the degrees in $`T'`$ exceed
```math
 D=\binom{n-2}{k-2}=W_2+4W_3+6W_4+4W_5+W_6. \tag{16}
```
Here $`W_{j+1}/W_j=\frac{k-j}{n-k-5+j}`$, so
```math
 W_3\le\frac{k-2}{3k-7}W_2,\qquad W_4\le\frac{k-3}{3(3k-7)}W_2\le\frac19W_2,\qquad W_{j+1}\le\frac13W_j\quad(j\ge3). \tag{17}
```
In particular $`W_5\le\frac1{27}W_2`$. Put
```math
 E=\binom{n-8}{k-4}=\frac{(k-2)(k-3)}{(n-6)(n-7)}W_2,\qquad \frac{W_4}E=\frac{n-6}{n-k-2}\cdot\frac{n-7}{n-k-3}\le\frac{16}9, \tag{18}
```
where both factors are at most $`1+\frac{k-4}{n-k-3}\le\frac43`$. Let $`\Gamma`$ be the graph of the pairs $`X\subset T'`$ with $`N_X\gt E`$. Since $`W_5\le\frac13W_4\lt E`$, Lemma 4(2) with $`s=10`$ shows that no two edges are disjoint. So $`\Gamma`$ is empty, a triangle or a star.

Let $`e`$ be an edge. Lemma 4(2) with $`s=9,10,11`$ bounds $`N_X`$ for a set $`X`$ disjoint from $`e`$:
```math
 N_X\le\frac{W_4W_5}E\le\frac{16}9W_5\ (|X|=3),\qquad N_X\le\frac{W_5^2}E\le\frac{16}{27}W_5\ (|X|=2),\qquad N_X\le\frac{W_5W_6}E\le\frac{16}{81}W_5\ (|X|=1). \tag{19}
```
If a pair $`X`$ is not an edge, Lemma 4(3) with $`c=2`$ gives $`N_X+N_{X^c}\le W_4`$. For a triple $`X`$, Lemma 4(3) with $`c=0`$ gives $`N_X+N_{X^c}\le W_3`$.

### 5.1. No edges

By Lemma 4(2) with $`s=12`$, all but at most one point have $`N_i\le W_6`$. For the remaining point, Lemma 4(1) and the absence of edges give
```math
 N_i\le\frac{W_1}{W_2}E=\frac{n-k-4}{k-1}\cdot\frac{(k-2)(k-3)}{(n-6)(n-7)}W_2\le\frac{k-3}{n-7}W_2\le\frac14W_2 .
```
Add all six degrees. A pair and its complement have weights 2 and 4 and contribute at most $`4W_4`$. Two complementary triples contribute at most $`3W_3`$. So the sum is at most
```math
 60W_4+30W_3+30W_5+6W_6+5W_6+\frac14W_2 .
```
By (16) and (17), the sum minus $`6D`$ is at most
```math
 6W_3+24W_4+6W_5+5W_6+\frac14W_2-6W_2\le\left(\frac{14k-36}{3k-7}+\frac6{27}+\frac5{81}+\frac14-6\right)W_2\lt0,
```
since $`\frac{14k-36}{3k-7}\lt\frac{14}3`$. This is a contradiction.

### 5.2. Two uncovered points

Suppose that $`\Gamma`$ has an edge $`e=\{1,2\}`$ and misses the points 5 and 6. This covers a triangle and all stars with at most three leaves. Add the degrees of 5 and 6.

* The points 5 and 6 contribute at most $`\frac{32}{81}W_5`$, and the pair $`\{5,6\}`$ at most $`\frac{32}{27}W_5`$, by (19).
* The eight pairs with exactly one point in $`\{5,6\}`$ are not edges, and their complements have weight 1. They contribute at most $`8W_4`$. The six 4-sets containing 5 and 6 contribute at most $`12W_4`$.
* The twelve triples with exactly one point in $`\{5,6\}`$ form six complementary pairs and contribute at most $`6W_3`$. The triples $`\{i,5,6\}`$ contribute at most $`4W_3`$ for $`i=1,2`$ and at most $`4\cdot\frac{16}9W_5`$ for $`i=3,4`$, by (19).
* The 5-sets contribute at most $`10W_5`$, and $`T'`$ at most $`2W_6`$.

By (16) and (17), the sum minus $`2D`$ is at most
```math
 2W_3+8W_4+\left(2+\frac{32}{81}+\frac{32}{27}+\frac{64}9\right)W_5-2W_2\le\left(\frac{14k-36}{3(3k-7)}+\frac{10.7}{27}-2\right)W_2\le\left(\frac{14}9+0.4-2\right)W_2\lt0,
```
a contradiction.

### 5.3. A star with at least four leaves

Let $`\{1,2\},\ldots,\{1,5\}`$ be edges, and put $`E_1=\binom{n-7}{k-3}=\frac{k-2}{n-6}W_2`$. We claim that $`N_{\{1,6\}}\gt E_1`$. Suppose not, and bound the degree of 6.

* The point 6, the pairs $`\{j,6\}`$ with $`2\le j\le5`$ and the triples $`\{i,j,6\}`$ with $`2\le i\lt j\le5`$ are disjoint from an edge. By (19) they contribute at most $`(\frac{16}{81}+4\cdot\frac{16}{27}+6\cdot\frac{16}9)W_5`$.
* The pair $`\{1,6\}`$ contributes at most $`E_1`$, and the triples $`\{1,j,6\}`$ at most $`4W_3`$.
* The six 4-sets containing 1 and 6 contribute at most $`6W_4`$. The other four 4-sets containing 6 are complements of edges. By Lemma 4(4) with $`c=2`$ each contributes at most
```math
 W_4-\binom{n-8}{k-4}=\left(1-\frac{(n-k-2)(n-k-3)}{(n-6)(n-7)}\right)W_4\le\frac7{16}W_4 ,
```
where the last step is (18).
* The 5-sets contribute at most $`5W_5`$, and $`T'`$ at most $`W_6`$.

By (16) and (17), the degree of 6 minus $`D`$ is at most
```math
 E_1+\frac74W_4+\left(1+\frac{16}{81}+\frac{64}{27}+\frac{32}3\right)W_5-W_2\le\left(\frac{k-2}{4k-10}+\frac7{12}\cdot\frac{k-3}{3k-7}+\frac{14.3}{27}-1\right)W_2 .
```
The first two terms add up to $`\frac49+\frac{7-k}{36(2k-5)(3k-7)}`$. This is at most $`0.446`$ for $`k\ge5`$, and $`\frac{14.3}{27}\lt0.53`$. So the degree of 6 is less than $`D`$, a contradiction.

This proves the claim. Since $`E_1\gt E`$, all five pairs $`\{1,i\}`$ are edges, and the claim applies to each of them in turn. So $`N_{\{1,i\}}\gt E_1`$ for $`2\le i\le6`$.

**The shifted family.** Let $`g'`$ be the number of members of $`\mathcal F'`$ avoiding 1. Their traces lie in $`A'=\{2,\ldots,6\}`$. By Lemma 4(4) with $`c=1`$, a 4-set $`X\subset A'`$ has $`N_X\le W_4-\binom{n-7}{k-4}=\binom{n-7}{k-5}\le W_5`$. Every smaller subset of $`A'`$ is disjoint from a pair $`\{1,i\}`$, and
```math
 \frac{W_4}{E_1}=\frac{n-6}{n-k-3}\cdot\frac{k-3}{n-k-2}\le\frac43\cdot\frac13=\frac49 .
```
Lemma 4(2) with $`s=9,10,11,12`$ bounds $`N_X`$ by $`\frac49W_5,\frac4{27}W_5,\frac4{81}W_5,\frac4{243}W_5`$ for $`|X|=3,2,1,0`$. Therefore
```math
 g'\le\left(1+5+\frac{40}9+\frac{40}{27}+\frac{20}{81}+\frac4{243}\right)W_5\lt12.2\,W_5\lt0.46\,W_2\lt\left(1-\frac{k-2}{n-6}\right)W_2=\binom{n-7}{k-2}.
```
The last inequality uses $`\frac{k-2}{n-6}\le\frac3{10}`$. Now use Section 2 for $`\mathcal F'`$ with $`z=1`$, $`A=A'`$ and $`\Delta=0`$, and mark the corresponding quantities by primes. If $`e'_i\gt0`$ for some $`i\in A'`$, then (6) gives $`x'_i\gt5`$, so $`R(x'_i)\ge27`$ by (5) and $`e'_i\lt g'/27`$. So at least $`\frac{22}{27}g'`$ members avoiding 1 contain $`A'`$, and
```math
 g'\le\frac{27}{22}\binom{n-6}{k-5}=\frac{27}{22}W_5 .
```
By (3), $`d_{\mathcal H'}(i)\le g'`$ for $`i\in A'`$. So $`\mathcal F'`$ contains all but at most $`5g'`$ of the $`k`$-sets that contain 1 and meet $`A'`$. Therefore
```math
 |\mathcal F'|\ge\binom{n-1}{k-1}-\binom{n-6}{k-1}-5g'. \tag{20}
```

**The original family.** We have $`|\mathcal F|=|\mathcal F'|`$. Let $`z`$ be a point of largest degree in $`\mathcal F`$. By [Kupavskii and Zakharov, Theorem 2](https://arxiv.org/pdf/1611.03129v2#page=6) with $`u=4`$, if at least $`\binom{n-5}{n-k-1}=\binom{n-5}{k-4}`$ members of $`\mathcal F`$ avoid $`z`$, then
```math
 |\mathcal F|\le\binom{n-1}{k-1}+\binom{n-5}{k-4}-\binom{n-5}{k-1}.
```
With (20), $`\binom{n-5}{k-1}-\binom{n-6}{k-1}=W_2`$ and $`\binom{n-5}{k-4}=W_4+W_5`$ this would give
```math
 W_2\le W_4+W_5+5g'\le\left(\frac19+\frac1{27}+\frac{135}{22\cdot27}\right)W_2\lt0.4\,W_2,
```
a contradiction. So fewer than $`\binom{n-5}{k-4}`$ members of $`\mathcal F`$ avoid $`z`$, and Lemma 3(b) gives a contradiction. This proves (1) for $`\ell\ge5`$. The statement for $`\ell=4`$ and $`2k\lt n\lt4k-4`$ is (2), since then $`\binom{n-5}{k-3}\gt0`$. ∎
