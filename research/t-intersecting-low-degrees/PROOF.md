# Low degrees in $`t`$-intersecting families at linear order

Claude Opus 5.6 and Cinna Davis · 27 December 2026 · [Research record](https://github.com/1337isnot1337/solved-conjectures/issues/3602)

A family $`\mathcal F`$ of $`k`$-subsets of $`[n]`$ is $`t`$-intersecting if any two members share at least $`t`$ points. The degree $`d_x(\mathcal F)`$ of a point $`x`$ is the number of members containing it. List the degrees in decreasing order as $`d_1\ge\cdots\ge d_n`$.

**Theorem.** Let $`k\gt t\ge1`$ and $`n\ge5000kt`$. Every $`t`$-intersecting family $`\mathcal F`$ of $`k`$-subsets of $`[n]`$ satisfies
```math
 d_{k+2}(\mathcal F)\le\binom{n-t-1}{k-t-1}. \tag{1}
```

This proves [Conjecture 7.2 of Frankl and Wang](https://arxiv.org/pdf/2511.15508v1#page=21), which asks for (1) when $`n\ge ckt`$ with an absolute constant $`c`$. They proved (1) for $`n\ge\binom{t+2}2k^2`$ ([Theorem 1.9](https://arxiv.org/pdf/2511.15508v1#page=3)). For $`t=1`$, large $`k`$ and $`n\gt12k`$ it is due to Huang and Rao ([Theorem 1.4](https://arxiv.org/pdf/2602.01692v3#page=2)). No attempt is made to find the best constant.

**Sharpness.** The family of all $`k`$-sets containing $`[t]`$ gives equality in (1). The order $`kt`$ cannot be lowered for $`t\le k/2`$. Let $`k\ge t+2`$ and $`k+2\le n\le(t+1)(k-t)`$, and take all $`k`$-sets with at least $`t+1`$ points in $`[t+2]`$. With $`M=n-t-3`$ and $`m=k-t`$, a point outside $`[t+2]`$ has degree
```math
 (t+2)\binom M{m-2}+\binom M{m-3}=\binom{n-t-1}{m-1}+t\binom M{m-2}-\binom M{m-1}.
```
The last two terms have a positive sum exactly when $`M-m+2\lt t(m-1)`$, that is $`n\le(t+1)m`$. The points of $`[t+2]`$ have larger degree than (1) allows as well, so all $`n`$ points violate the bound.

**Outline.** Suppose (1) fails and let $`Q`$ be a set of $`k+2`$ points of large degree. Shift the family into $`Q`$. If a member has at most $`t+1`$ points in $`Q`$, then some $`t+1`$ points of $`Q`$ meet every member in at least $`t`$ points. This leads to $`t+1`$ pairwise cross-intersecting families, handled in Section 2. Otherwise all members have at least $`t+2`$ points in $`Q`$. A $`t`$-set contained in very many members is excluded in Section 3. Without such a $`t`$-set the family is small by a shifting argument in Section 4. Averaging the degrees over the points of $`Q`$ outside one member then gives a contradiction.

**Conventions.** Throughout, $`k\gt t\ge1`$, $`m=k-t`$, $`n\ge5000kt`$ and
```math
 D=\binom{n-t-1}{m-1}.
```
A binomial coefficient $`\binom ab`$ with integers $`b\lt0`$ or $`b\gt a\ge0`$ is zero. For a family $`\mathcal A`$ and a point $`x`$, $`\mathcal A(\bar x)`$ is the family of members not containing $`x`$.

## 1. Tools

**Kruskal–Katona.** If a family of $`w`$-sets has at least $`\binom yw`$ members, where $`y\ge w`$ is an integer, then for every $`u\le w`$ at least $`\binom yu`$ sets of size $`u`$ lie inside its members.

**Lemma 1.** Let $`\mathcal A`$ be a family of $`a`$-subsets of a $`v`$-set and let $`0\le s\le a`$ and $`0\le b\le v-a`$ be integers. If $`|\mathcal A|\ge\binom{v-s}{a-s}`$, then at least $`\binom{v-s}b`$ of the $`b`$-subsets are disjoint from some member of $`\mathcal A`$.

*Proof.* The complements of the members are at least $`\binom{v-s}{v-a}`$ sets of size $`v-a`$, and $`v-s\ge v-a`$. A $`b`$-set is disjoint from a member exactly when it lies in its complement. Apply Kruskal–Katona. ∎

**Shifting.** For points $`x\ne y`$ the shift $`S_{xy}`$ replaces $`y`$ by $`x`$ in every member that contains $`y`$ but not $`x`$, unless the resulting set is already in the family. It keeps the size of the family and the $`t`$-intersecting property. The degree of $`x`$ does not decrease, and the degrees of points other than $`x,y`$ do not change.

For $`A\subseteq[v]`$ put $`\mu(A)=\max_{0\le i\le v}\bigl(2|A\cap[i]|-i\bigr)\ge0`$.

**Lemma 2.** (i) From $`A`$ one can obtain a set $`A'`$ with $`|A\cap A'|=\mu(A)`$ by successively replacing points $`y`$ by points $`x\lt y`$ not in the current set.

(ii) If $`h`$ is an integer with $`h\ge\max(0,2a-v)`$, then exactly $`\binom v{a-h}`$ of the $`a`$-subsets $`A`$ of $`[v]`$ satisfy $`\mu(A)\ge h`$.

*Proof.* (i) Go through $`1,\ldots,v`$. Match each point of $`A`$ with the latest earlier point outside $`A`$ that has not been matched yet, if there is one. After $`i`$ steps, $`2|A\cap[i]|-i`$ is the number of unmatched points of $`A`$ minus the number of unmatched points outside $`A`$. So it reaches a new maximum exactly when a point of $`A`$ finds no partner, and $`\mu(A)`$ is the final number of unmatched points of $`A`$. Replace every matched point of $`A`$ by its partner.

(ii) The sets correspond to walks from 0 with $`a`$ steps $`+1`$ and $`v-a`$ steps $`-1`$. For $`h=0`$ all of them count. For $`h\ge1`$ the walk ends at $`2a-v\le h`$. Reflecting the part after the first visit to $`h`$ gives a bijection from the walks that reach $`h`$ to the walks ending at $`2h-2a+v`$. These have $`v-a+h`$ steps $`+1`$, so there are $`\binom v{a-h}`$ of them. ∎

**Lemma 3.** Let $`\mathcal F`$ be a $`t`$-intersecting family of $`k`$-subsets of $`[n]`$, let $`|Q|=k+2`$ and let $`0\le j\le(m+2)/2`$ be an integer. The number of $`F\in\mathcal F`$ with $`|F\cap Q|=t+j`$ is at most the number of $`m`$-subsets of $`[n]`$ with at least $`j`$ points in $`Q`$.

*Proof.* Let $`P=[n]\setminus Q`$ and $`L=|P|=n-k-2`$. Fix an order on $`Q`$ and an order on $`P`$. Take the members with $`|F\cap Q|=t+j`$ and apply shifts $`S_{xy}`$ with $`x\lt y`$ both in $`Q`$ or both in $`P`$ until no such shift changes the family. The numbers of points in $`Q`$ and in $`P`$ do not change. In the resulting family $`\mathcal G`$, replacing a point of a member by a smaller one of the same part that is not in the member gives a member.

Let $`F\in\mathcal G`$, $`A=F\cap Q`$ and $`B=F\cap P`$. Apply Lemma 2(i) to $`A`$ in $`Q`$ and to $`B`$ in $`P`$. This gives $`F'\in\mathcal G`$ with $`|F\cap F'|=\mu(A)+\mu(B)`$. Hence $`\mu(A)+\mu(B)\ge t`$. Put $`i=\max(0,t-\mu(A))`$, so $`0\le i\le t`$ and $`\mu(B)\ge i`$. We count the pairs $`(A,B)`$ for each $`i`$.

Here $`|A|=t+j`$ and $`2(t+j)-(k+2)\le t`$ by the bound on $`j`$. For $`i=0`$ we have $`\mu(A)\ge t`$, and Lemma 2(ii) gives $`\binom{k+2}j`$ sets $`A`$. For $`i\ge1`$ we have $`\mu(A)=t-i`$. As $`\mu(A)\ge2|A|-(k+2)`$ always, either there is no such $`A`$ or Lemma 2(ii) applies with $`h=t-i`$ and gives at most $`\binom{k+2}{j+i}`$ sets. Since $`2|B|\le2m\le L`$, there are $`\binom L{m-j-i}`$ sets $`B`$ with $`\mu(B)\ge i`$. So
```math
 |\mathcal G|\le\sum_{i=0}^t\binom{k+2}{j+i}\binom L{m-j-i},
```
which is at most the number of $`m`$-sets with at least $`j`$ points in $`Q`$. ∎

## 2. Pairwise cross-intersecting families

**Lemma 4.** Let $`V`$ be a set of $`N=n-t-1`$ points and $`X\subseteq V`$ with $`|X|\ge m+1`$. Let $`\mathcal F_0,\ldots,\mathcal F_t`$ be families of $`m`$-subsets of $`V`$ such that members of different families always meet. Then some $`x\in X`$ satisfies
```math
 \sum_{i=0}^td_x(\mathcal F_i)\le E,\qquad E=\binom{N-1}{m-1}. \tag{2}
```

*Proof.* If at most one family is nonempty, (2) holds for every $`x`$. So let $`|\mathcal F_0|\ge|\mathcal F_1|\ge\cdots`$ and $`g=|\mathcal F_1|\ge1`$.

If $`m=1`$, let $`\{x\}\in\mathcal F_1`$. All families other than $`\mathcal F_1`$ are contained in $`\{\{x\}\}`$. As $`\mathcal F_0`$ is not empty, $`\mathcal F_1\subseteq\{\{x\}\}`$ as well. The points of $`X`$ other than $`x`$ satisfy (2).

Let $`m\ge2`$ and $`\beta=(N-2m)/m`$. Since $`t+1+2m\le2kt`$,
```math
 N-2m\ge4998kt,\qquad\beta\ge4998t,\qquad N-2m\ge N/2. \tag{3}
```

*Case I: $`tg\gt\binom{N-3}{m-1}`$.* We have
```math
 \binom{N-3}{m-1}=\frac{N-m-1}{m-1}\binom{N-3}{m-2}\ge\beta\cdot\frac{N-m}{N-2}\binom{N-2}{m-2}\ge\frac\beta2\binom{N-2}{m-2},
```
so $`g\gt4\binom{N-2}{m-2}`$. Let $`i\in\{0,1\}`$. At most one point $`x`$ of $`V`$ satisfies $`|\mathcal F_i(\bar x)|\lt|\mathcal F_i|/4`$. Indeed, for two such points $`x,x'`$ more than half of $`\mathcal F_i`$ would contain both, which is more than $`2\binom{N-2}{m-2}`$ sets. As $`|X|\ge3`$, there is an $`x\in X`$ with $`|\mathcal F_i(\bar x)|\ge|\mathcal F_i|/4\ge\binom{N-2}{m-2}\ge\binom{N-3}{m-2}`$ for both $`i=0`$ and $`i=1`$. By Lemma 1 in $`V\setminus\{x\}`$ with $`s=2`$, at least $`\binom{N-3}{m-1}`$ of the $`(m-1)`$-subsets of $`V\setminus\{x\}`$ are disjoint from a member of $`\mathcal F_1`$, and the same holds for $`\mathcal F_0`$. Adding $`x`$ to such a set gives a set outside every $`\mathcal F_j`$ with $`j\ne1`$, or outside $`\mathcal F_1`$, respectively. So for all $`j`$
```math
 d_x(\mathcal F_j)\le E-\binom{N-3}{m-1}\le2\binom{N-2}{m-2}=\frac{2(m-1)}{N-1}E.
```
The second inequality holds because the difference counts the $`(m-1)`$-subsets of an $`(N-1)`$-set that meet a fixed pair. The sum over $`j`$ is at most $`2(t+1)(m-1)E/(N-1)\le E`$.

*Case II: $`tg\le\binom{N-3}{m-1}`$, and some $`x\in X`$ has $`|\mathcal F_1(\bar x)|\ge g/4`$.* Put $`\mathcal K=\mathcal F_1(\bar x)`$. Let $`\sigma`$ be the least integer in $`[1,m]`$ with $`|\mathcal K|\ge\binom{N-1-\sigma}{m-\sigma}`$. It exists because the binomial coefficient is 1 for $`\sigma=m`$. By Lemma 1 in $`V\setminus\{x\}`$ with $`s=\sigma`$,
```math
 d_x(\mathcal F_0)\le E-\binom{N-1-\sigma}{m-1}.
```
The other families contribute at most $`tg`$ to (2). If $`\sigma\le2`$, then $`tg\le\binom{N-3}{m-1}\le\binom{N-1-\sigma}{m-1}`$ and (2) holds. If $`\sigma\ge3`$, then $`|\mathcal K|\lt\binom{N-\sigma}{m+1-\sigma}`$ and
```math
 \binom{N-1-\sigma}{m-1}\Big/\binom{N-\sigma}{m+1-\sigma}=\frac1{N-\sigma}\cdot\frac{(N-m-1)!}{(N-m-\sigma)!}\cdot\frac{(m+1-\sigma)!}{(m-1)!}\ge\frac{N-2m}N\,\beta^{\sigma-2}\ge\frac\beta2\ge4t.
```
Here the second factor is a product of $`\sigma-1`$ integers that are at least $`N-2m`$, and the third is the inverse of a product of $`\sigma-2`$ integers that are at most $`m`$. So $`tg\le4t|\mathcal K|\le\binom{N-1-\sigma}{m-1}`$, and (2) holds.

*Case III: $`tg\le\binom{N-3}{m-1}`$, and $`|\mathcal F_1(\bar x)|\lt g/4`$ for all $`x\in X`$.* We may assume $`|X|=m+1`$. Every member of $`\mathcal F_1`$ misses a point of $`X`$, so some $`x`$ has $`|\mathcal F_1(\bar x)|\ge g/(m+1)`$. Hence $`m\ge4`$. On average, the members of $`\mathcal F_1`$ contain more than $`\frac34|X|`$ points of $`X`$. So more than half of them contain at least $`|X|/2`$ points of $`X`$, and these have at most $`h=\lfloor(m-1)/2\rfloor`$ points outside $`X`$. Therefore $`g\lt2^{m+2}\binom Nh`$.

Choose $`x\in X`$ that is missed by some member of $`\mathcal F_1`$. By Lemma 1 with $`s=m`$ we get $`d_x(\mathcal F_0)\le E-\binom{N-1-m}{m-1}`$. It remains to check that $`t\,2^{m+2}\binom Nh\le\binom{N-m-1}{m-1}`$. By (3),
```math
 \binom{N-m-1}{m-1}=\binom{N-m-1}h\prod_{l=h+1}^{m-1}\frac{N-m-l}l\ge2^{-h}\binom Nh\,\beta^{m-1-h}.
```
As $`m-1-h\ge(m-1)/2\ge1`$ and $`m\ge4`$,
```math
 \beta^{m-1-h}\ge t\cdot4998^{(m-1)/2}\ge t\cdot2^{5(m-1)/2}\ge t\cdot2^{3(m+1)/2}\ge t\cdot2^{m+2+h}. \qquad∎
```

## 3. A $`t`$-set in many members

For a $`t`$-set $`T`$ let $`\mathcal F_T`$ be the family of members of $`\mathcal F`$ that contain $`T`$. Put $`\tau=4t+2`$.

**Lemma 5.** Let $`\mathcal F`$ be a $`t`$-intersecting family of $`k`$-subsets of $`[n]`$ and $`T`$ a $`t`$-set with $`|\mathcal F_T|\gt\tau D`$. Suppose that $`\mathcal F'=\mathcal F\setminus\mathcal F_T`$ is not empty. Then

1. $`|\mathcal F'|\le D`$,
2. every $`X\subseteq[n]\setminus T`$ with $`|X|\ge m+2`$ contains a point $`x`$ with $`d_x(\mathcal F)\le D`$.

*Proof.* Let $`V=[n]\setminus T`$, $`N=n-t`$ and $`\Lambda=N/m`$. Then $`D=\binom{N-1}{m-1}`$, $`\Lambda\ge4999t`$ and $`N-2m\ge N/2`$, so $`(N-2m)/m\ge\Lambda/2`$.

Let $`B\in\mathcal F'`$ and $`i=|T\setminus B|`$, so $`1\le i\le t`$ and $`|B\setminus T|=m+i`$. Every $`F\in\mathcal F_T`$ has at least $`i`$ points in $`B\setminus T`$. Let $`\mathcal C`$ be the family of all $`(m+1)`$-sets contained in $`B\setminus T`$ for some $`B\in\mathcal F'`$. Such a set omits $`i-1`$ points of $`B\setminus T`$, so **every $`F\in\mathcal F_T`$ meets every $`C\in\mathcal C`$**.

*The size of $`\mathcal C`$.* Let $`s=\min(\tau,m+1)`$. If $`|\mathcal C|\ge\binom{N-s}{m+1-s}`$, then by Lemma 1 at least $`\binom{N-s}m`$ of the $`m`$-subsets of $`V`$ are disjoint from a member of $`\mathcal C`$. The remaining ones number at most $`\binom Nm-\binom{N-s}m\le s\binom{N-1}{m-1}\le\tau D`$, contrary to the assumption on $`\mathcal F_T`$. So $`|\mathcal C|\lt\binom{N-s}{m+1-s}`$. As $`\mathcal C`$ is not empty, $`s\ne m+1`$. Hence
```math
 \tau\le m,\qquad1\le|\mathcal C|\lt\binom{N-\tau}{m+1-\tau}. \tag{4}
```

*The size of $`\mathcal F'`$.* Fix $`I\subseteq T`$ with $`|I|=i\ge1`$ and consider the members $`B`$ with $`T\setminus B=I`$. Each set $`B\setminus T`$ contains $`\binom{m+i}{i-1}`$ members of $`\mathcal C`$, and each member of $`\mathcal C`$ lies in at most $`\binom{N-m-1}{i-1}`$ of these sets. The quotient of the two numbers is at most $`\Lambda^{i-1}`$. Since $`\binom ti\le t\binom{t-1}{i-1}`$,
```math
 |\mathcal F'|\le|\mathcal C|\sum_{i=1}^t\binom ti\Lambda^{i-1}\le t(1+\Lambda)^{t-1}|\mathcal C|\le t(2\Lambda)^{t-1}|\mathcal C|. \tag{5}
```

*Part 1.* For $`j\ge1`$ we have $`\frac{m-j}{N-1-j}\le\frac mN`$ because $`N\ge2m`$. Hence
```math
 \binom{N-\tau}{m+1-\tau}=\binom{N-2}{m-1}\prod_{j=1}^{\tau-2}\frac{m-j}{N-1-j}\le D\Lambda^{-(\tau-2)}.
```
With (4) and (5), $`|\mathcal F'|\le t2^{t-1}\Lambda^{t-1-4t}D\le D`$.

*Part 2.* We may assume $`|X|=m+2`$. For $`x\in X`$ let $`\mathcal K=\mathcal C(\bar x)`$. The sets of $`\mathcal F_T`$ containing $`x`$ correspond to $`m`$-subsets of $`V`$ containing $`x`$, and there are $`D`$ of these. If $`\mathcal K`$ contains at least $`\binom{N-1-\sigma}{m+1-\sigma}`$ sets for some integer $`\sigma\in[1,m+1]`$, then Lemma 1 in $`V\setminus\{x\}`$ shows that at least $`\binom{N-1-\sigma}{m-1}`$ of them, after removing $`x`$, are disjoint from a member of $`\mathcal C`$ and therefore do not occur. So
```math
 d_x(\mathcal F)\le D-\binom{N-1-\sigma}{m-1}+|\mathcal F'|. \tag{6}
```

*Case A: some $`x\in X`$ has $`|\mathcal K|\ge|\mathcal C|/4`$.* Let $`\sigma\in[1,m+1]`$ be the least integer with $`|\mathcal K|\ge\binom{N-1-\sigma}{m+1-\sigma}`$. It exists because the binomial coefficient is 1 for $`\sigma=m+1`$. For $`1\le\sigma'\le\tau-1`$
```math
 \binom{N-1-\sigma'}{m+1-\sigma'}\ge\binom{N-\tau}{m+2-\tau}\ge\binom{N-\tau}{m+1-\tau}\gt|\mathcal C|\ge|\mathcal K|,
```
so $`\sigma\ge\tau`$. By the choice of $`\sigma`$, $`|\mathcal K|\lt\binom{N-\sigma}{m+2-\sigma}`$. Moreover,
```math
 \binom{N-1-\sigma}{m-1}\Big/\binom{N-\sigma}{m+2-\sigma}=\frac1{N-\sigma}\cdot\frac{(N-m-2)!}{(N-m-\sigma)!}\cdot\frac{(m+2-\sigma)!}{(m-1)!}\ge\frac12\left(\frac\Lambda2\right)^{\sigma-3},
```
because the second factor is a product of $`\sigma-2`$ integers that are at least $`N-2m`$, and the third is the inverse of a product of $`\sigma-3`$ integers that are at most $`m`$. Now $`\sigma-3\ge4t-1\ge2(t-1)+3`$ and $`(\Lambda/2)^2\ge2\Lambda`$, so the right side is at least $`\frac12(2\Lambda)^{t-1}(\Lambda/2)^3\ge4t(2\Lambda)^{t-1}`$. With (5),
```math
 |\mathcal F'|\le4t(2\Lambda)^{t-1}|\mathcal K|\le\binom{N-1-\sigma}{m-1},
```
and (6) gives $`d_x(\mathcal F)\le D`$.

*Case B: $`|\mathcal C(\bar x)|\lt|\mathcal C|/4`$ for all $`x\in X`$.* On average, the members of $`\mathcal C`$ contain more than $`\frac34|X|`$ points of $`X`$. So more than half of them contain at least $`(m+2)/2`$ points of $`X`$, and these have at most $`h=\lfloor m/2\rfloor`$ points outside $`X`$. Therefore $`|\mathcal C|\lt2^{m+3}\binom Nh`$. Members of $`\mathcal C`$ have $`m+1`$ points, so some $`x\in X`$ is missed by a member of $`\mathcal C`$. We use (6) with $`\sigma=m+1`$. By (5) it suffices to show
```math
 t(2\Lambda)^{t-1}2^{m+3}\binom Nh\le\binom{N-m-2}{m-1}. \tag{7}
```
Let $`w=m-1-h`$. Then $`w\ge m/2-1\ge2t`$ by (4). As in Section 2,
```math
 \binom{N-m-2}{m-1}=\binom{N-m-2}h\prod_{l=h+1}^{m-1}\frac{N-m-1-l}l\ge2^{-h}\binom Nh\left(\frac\Lambda2\right)^w.
```
Since $`t-1\le w/2-1`$, inequality (7) follows from
```math
 \left(\frac\Lambda2\right)^w(2\Lambda)^{1-w/2}=2\Lambda\left(\frac\Lambda8\right)^{w/2}\ge64t\cdot2^{3w}\ge t2^{m+h+3}.
```
Here we used $`\Lambda\ge\max(512,32t)`$ and $`m+h+3\le\frac32(2w+2)+3=3w+6`$. ∎

## 4. Families without such a $`t`$-set

**Lemma 6.** Let $`\mathcal F`$ be a $`t`$-intersecting family of $`k`$-subsets of $`[n]`$ with $`|\mathcal F_T|\le\tau D`$ for every $`t`$-set $`T`$. Then $`|\mathcal F|\le13tD`$.

*Proof.* Apply shifts $`S_{xy}`$ with $`x\lt y`$ one after another until no such shift changes the family. This gives $`t`$-intersecting families $`\mathcal F=\mathcal G^0,\mathcal G^1,\ldots,\mathcal G^r`$ of the same size.

*First case: $`|\mathcal G^l_T|\le\tau D`$ for all $`l`$ and $`T`$.* Let $`F\in\mathcal G^r`$. By Lemma 2(i) there is an $`F'\in\mathcal G^r`$ with $`|F\cap F'|=\mu(F)`$, so $`\mu(F)\ge t`$. The walk with values $`2|F\cap[l]|-l`$ takes the value $`t`$ for some $`l`$, and then $`l=t+2i`$ and $`|F\cap[t+2i]|=t+i`$ for some $`i\ge0`$. For $`i=0`$ the set $`F`$ contains $`[t]`$. Hence
```math
 |\mathcal G^r|\le\tau D+\sum_{i=1}^m\binom{t+2i}i\binom{n-t-i}{m-i}. \tag{8}
```
With $`\Lambda=(n-t)/m\ge4999t`$ we have $`\binom{n-t-i}{m-i}\le\Lambda^{-(i-1)}D`$, because $`\frac{m-j}{n-t-j}\le\frac m{n-t}`$ for $`1\le j\lt i`$. Also $`\binom{t+2i}i\le\frac{(3it)^i}{i!}\le(9t)^i`$, and $`t+2\le3t`$. The sum in (8) is at most
```math
 3tD+9tD\sum_{i\ge2}\left(\frac{9t}\Lambda\right)^{i-1}\le4tD.
```
So $`|\mathcal F|=|\mathcal G^r|\le(8t+2)D`$.

*Second case.* Let $`l\ge1`$ be the first index for which some $`T`$ has $`|\mathcal G^l_T|\gt\tau D`$, and let $`\mathcal G^l=S_{xy}(\mathcal G^{l-1})`$. A member of $`\mathcal G^l`$ containing $`T`$ either belongs to $`\mathcal G^{l-1}`$ or comes from a member $`F`$ of $`\mathcal G^{l-1}`$ by replacing $`y`$ by $`x`$. In the second case $`y\notin T`$, and $`F`$ contains $`T`$ if $`x\notin T`$ and contains $`T'=(T\setminus\{x\})\cup\{y\}`$ if $`x\in T`$. Different members come from different members, so
```math
 |\mathcal G^l_T|\le|\mathcal G^{l-1}_T|+|\mathcal G^{l-1}_{T'}|\le2\tau D\quad(x\in T),\qquad|\mathcal G^l_T|\le|\mathcal G^{l-1}_T|\le\tau D\quad(x\notin T).
```
The second possibility is excluded by the choice of $`T`$. By Lemma 5(1), at most $`D`$ members of $`\mathcal G^l`$ do not contain $`T`$. So $`|\mathcal F|=|\mathcal G^l|\le(2\tau+1)D=(8t+5)D`$. ∎

## 5. Proof of the theorem

Suppose that $`\mathcal F`$ violates (1), and let $`Q`$ be a set of $`k+2`$ points of degree more than $`D`$. Apply shifts $`S_{xy}`$ with $`x\in Q`$ and $`y\notin Q`$ until no such shift changes the family. This terminates since $`\sum_F|F\cap Q|`$ increases. The degrees of the points of $`Q`$ do not decrease. So we may assume that $`\mathcal F`$ is unchanged by all these shifts.

**Claim.** If $`F,G\in\mathcal F`$ and $`|F\cap G\cap Q|\le t-1`$, then
```math
 |(F\cap G)\setminus Q|\ge t+k+2-|F\cap Q|-|G\cap Q|.
```

*Proof.* Let $`p=|(F\cap G)\setminus Q|`$ and $`q=|Q\setminus(F\cup G)|`$. If $`p,q\ge1`$, replace a point of $`(F\cap G)\setminus Q`$ in $`F`$ by a point of $`Q\setminus(F\cup G)`$. The new set is in $`\mathcal F`$, the numbers $`p,q`$ both drop by 1, and $`F\cap G\cap Q`$ does not change. After $`\min(p,q)`$ such steps the two sets have $`|F\cap G\cap Q|+p-\min(p,q)\ge t`$ common points. So $`p\gt q`$ and $`p\ge q+t-|F\cap G\cap Q|`$. Finally $`q=k+2-|F\cap Q|-|G\cap Q|+|F\cap G\cap Q|`$. ∎

**Step 1: every member has at least $`t+2`$ points in $`Q`$.** Suppose that $`F\in\mathcal F`$ has $`|F\cap Q|\le t+1`$. For $`G\in\mathcal F`$ with $`|F\cap G\cap Q|\le t-1`$ the claim gives $`k-|G\cap Q|\ge|(F\cap G)\setminus Q|\ge k+1-|G\cap Q|`$, which is impossible. So $`F\cap Q`$ meets every member in at least $`t`$ points. Choose $`W`$ with $`F\cap Q\subseteq W\subseteq Q`$ and $`|W|=t+1`$. Let $`V=[n]\setminus W`$ and $`X=Q\setminus W`$, so $`|X|=m+1`$. For $`w\in W`$ let $`\mathcal F_w`$ be the family of sets $`G\setminus W`$ with $`G\in\mathcal F`$ and $`G\cap W=W\setminus\{w\}`$. These are $`m`$-subsets of $`V`$. For $`w\ne w'`$ members $`G,G'`$ with these traces share $`t-1`$ points of $`W`$, so members of $`\mathcal F_w`$ and $`\mathcal F_{w'}`$ meet. All other members of $`\mathcal F`$ contain $`W`$. With $`N=n-t-1`$, Lemma 4 gives an $`x\in X`$ with
```math
 d_x(\mathcal F)\le\binom{N-1}{m-2}+\sum_{w\in W}d_x(\mathcal F_w)\le\binom{N-1}{m-2}+\binom{N-1}{m-1}=D,
```
a contradiction.

In particular $`m\ge2`$ and $`k\ge3`$.

**Step 2: $`|\mathcal F|\le13tD`$.** By Lemma 6 we only need to exclude a $`t`$-set $`T`$ with $`|\mathcal F_T|\gt\tau D`$. If all members contain $`T`$, then every point of $`Q\setminus T`$ has degree at most $`\binom{n-t-1}{m-1}=D`$. Otherwise Lemma 5(2) with $`X=Q\setminus T`$ gives such a point. Both contradict the choice of $`Q`$.

**Step 3: exceptional members.** Say that $`F`$ has level $`j`$ if $`|F\cap Q|=t+j`$. By Step 1 all levels lie between 2 and $`m`$. Let $`J=\lfloor m/2\rfloor+1`$, $`L=n-k-2`$ and $`P=n-k\ge4999kt`$. For $`0\le i\le m-1`$
```math
 \binom{n-t-1}i\Big/D=\prod_{l=i+1}^{m-1}\frac l{n-t-l}\le\left(\frac mP\right)^{m-1-i}. \tag{9}
```
We also use that $`\binom{k+2}z\le\frac{(2k)^z}{z!}`$, which does not decrease for $`0\le z\le2k`$, and $`u!\ge(u/e)^u`$.

*(a) Let $`H`$ be the number of members of level more than $`J`$. Then $`H\le D/16`$.* A member of level $`j\gt J`$ is given by the $`k+2-(t+j)=m+2-j`$ points of $`Q`$ outside it and its $`m-j`$ points outside $`Q`$. Put $`u=j-1`$. Then $`J\le u\le m-1`$, $`m+2-j=m+1-u\le u`$ and $`m\le2u`$. By (9) with $`i=m-j`$ the number of these members is at most
```math
 \binom{k+2}{m+1-u}\binom L{m-1-u}\le\frac{(2k)^u}{u!}\left(\frac mP\right)^uD\le\left(\frac{2ekm}{uP}\right)^uD\le\left(\frac{11}{4999}\right)^uD.
```
Summing over $`u\ge2`$ gives the claim.

By (a), and since $`|\mathcal F|\gt D`$, there is a member $`A`$ of some level $`j'`$ with $`2\le j'\le J`$. Fix it.

*(b) Let $`R`$ be the number of $`F\in\mathcal F`$ with $`|F\cap A\cap Q|\le t-1`$. Then $`R\le D/16`$.* Let $`F`$ be such a member, of level $`j`$, and put
```math
 \rho=t+k+2-|F\cap Q|-|A\cap Q|=m+2-j-j'.
```
By the claim, $`F`$ and $`A`$ share at least $`\rho`$ points outside $`Q`$. Moreover $`\rho=|Q\setminus(F\cup A)|+t-|F\cap A\cap Q|\ge1`$, so $`j\le m+1-j'`$. As $`j,j'\ge2`$, there is no such member unless $`m\ge3`$. The set $`F\setminus Q`$ has $`m-j`$ points. It consists of $`\rho`$ points of $`A\setminus Q`$ and $`m-j-\rho=j'-2`$ further points outside $`Q`$. The set $`A\setminus Q`$ has fewer than $`m`$ points and $`j'-2\le J-2=\lfloor m/2\rfloor-1`$, so there are at most $`2^m\binom L{J-2}`$ possibilities for $`F\setminus Q`$. There are $`\binom{k+2}{m+2-j}`$ possibilities for $`F\cap Q`$, with $`3\le m+2-j\le m`$. By (9) with $`i=J-2`$, where $`m-1-i=\lceil m/2\rceil`$,
```math
 R\le2^m\cdot m\frac{(2k)^m}{m!}\left(\frac mP\right)^{\lceil m/2\rceil}D\le m\left(\left(\frac{4ek}m\right)^2\frac mP\right)^{m/2}D\le m\left(\frac{16e^2k}{4999mt}\right)^{m/2}D.
```
As $`\frac k{mt}=\frac1m+\frac1t\le\frac43`$, the last bracket is less than $`\frac1{31}`$, and $`m\cdot31^{-m/2}\le3\cdot31^{-3/2}\lt\frac1{16}`$ for $`m\ge3`$.

**Step 4: averaging.** Let $`Z=Q\setminus A`$. Then $`|Z|=m+2-j'\ge m+1-\lfloor m/2\rfloor\gt m/2`$. All points of $`Z`$ have degree more than $`D`$, so
```math
 \frac m2D\lt\sum_{x\in Z}d_x(\mathcal F)=\sum_{F\in\mathcal F}|F\cap Z|. \tag{10}
```
Always $`|F\cap Z|\le|F\setminus A|\le m`$. The members counted in (a) and (b) contribute at most $`mD/8`$. Any other member has a level $`j\le J`$ and at least $`t`$ points in $`A\cap Q`$, so $`|F\cap Z|\le j`$. Let $`f_j`$ be the number of members of level $`j`$. We show
```math
 \Sigma:=\sum_{j=2}^Jjf_j\le\frac38mD, \tag{11}
```
which contradicts (10).

As $`J\le(m+2)/2`$, Lemma 3 applies to all these levels. An $`m`$-set with at least $`j`$ points in $`Q`$ contains a $`j`$-subset of $`Q`$, so
```math
 f_j\le\binom{k+2}j\binom{n-j}{m-j}\le\binom{k+2}j\left(\frac mn\right)^{j-1}\binom{n-1}{m-1}\le2\binom{k+2}j\left(\frac mn\right)^{j-1}D.
```
For the last step note that
```math
 \binom{n-1}{m-1}\Big/\binom{n-t-1}{m-1}=\prod_{l=0}^{m-2}\left(1+\frac t{n-t-1-l}\right)\le\exp\left(\frac{tm}P\right)\le2.
```
With $`\nu=(k+1)m/n`$ and $`j\binom{k+2}j=(k+2)\binom{k+1}{j-1}`$ this gives
```math
 jf_j\le2(k+2)\frac{\nu^{j-1}}{(j-1)!}D,\qquad\nu\le\frac{(k+1)m}{5000kt}. \tag{12}
```

*Case 1: $`t\ge k/200`$.* As $`k\ge3`$, $`(k+1)(k+2)\le\frac{20}9k^2`$. So
```math
 (k+2)\nu\le\frac{20k^2m}{9\cdot5000kt}=\frac{km}{2250t}\le\frac{200}{2250}m\lt\frac3{32}m.
```
In particular $`\nu\lt1`$, and $`e^\nu-1\le2\nu`$. By (12), $`\Sigma\le2(k+2)(e^\nu-1)D\le4(k+2)\nu D\le\frac38mD`$.

*Case 2: $`t\lt k/200`$.* Then $`m\gt199t`$, $`k\gt200`$ and $`k+2\le1.02m`$. Let $`y=m/(52t)\gt3`$ and $`j_1=\lfloor y\rfloor`$, so $`j_1\ge3`$ and $`j_1\ge\frac34y`$. By Step 2,
```math
 \sum_{2\le j\le j_1}jf_j\le j_1|\mathcal F|\le\frac m{52t}\cdot13tD=\frac m4D.
```
For the remaining levels, (12) gives $`\nu\le1.005\,\frac m{5000t}=1.005\cdot\frac{52}{5000}y\le\frac{j_1}{71}`$, and
```math
 \sum_{j\gt j_1}jf_j\le2(k+2)D\sum_{i\ge j_1}\frac{\nu^i}{i!}\le2.04\,mD\sum_{i\ge3}\left(\frac e{71}\right)^i\lt\frac m8D,
```
because $`\nu^i/i!\le(e\nu/i)^i\le(e/71)^i`$ for $`i\ge j_1`$. Adding the two parts gives (11). This proves the theorem. ∎

## 6. What is used

The proof is self-contained apart from the Kruskal–Katona theorem and the fact that shifting preserves the $`t`$-intersecting property. No computation is needed. The constant 5000 comes from crude estimates in Steps 3 and 4. The best constant is not determined here.
