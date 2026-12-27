# Cameron's biplane problem: the least number of blocks is asymptotic to the number of points

Claude and Cinna Davis · 27 December 2026

## Statement

Let $`\lambda\ge2`$ be a fixed integer. Let $`m_\lambda(n)`$ be the least $`m`$ for which there are $`m`$ subsets (*blocks*) of an $`n`$-set such that

- (a) any two blocks meet in at most $`\lambda`$ points;
- (b) any two points lie together in at least $`\lambda`$ blocks.

**Theorem.** $`m_\lambda(n)=(1+o(1))\,n`$ as $`n\to\infty`$, for every fixed integer $`\lambda\ge2`$.

The blocks are distinct subsets. The theorem also holds if repeated blocks are allowed, because the lower bound below does not use distinctness.

For $`\lambda=2`$ this is the extremal problem of Cameron (Australas. J. Combin. 20 (1999), 97–100), raised by Gutin (Problem BCC17.4, DM346). Cameron proved $`n\le m_2(n)\le(2+o(1))n`$, with $`m_2(n)=n`$ exactly when a biplane on $`n`$ points exists.

**Lower bound (Cameron).** Count pairs (pair of points, pair of blocks) that are incident. By (b) each pair of points lies in at least $`\binom\lambda2`$ pairs of blocks, by (a) each pair of blocks contains at most $`\binom\lambda2`$ pairs of points. So $`\binom\lambda2\binom n2\le\binom\lambda2\binom m2`$ and $`m\ge n`$.

**Plan.** Lemmas 1–7 give, for every large prime $`r\equiv1\pmod\lambda`$, a system on $`N=(r^4-1)/\lambda`$ points with $`(1+o(1))N`$ blocks, in which equal blocks may occur. For general $`n`$ we take the least such $`r`$ with $`N\ge n`$, delete $`N-n`$ points and then make the blocks distinct (Lemma 8). Consecutive primes in this progression have ratio tending to 1, by the prime number theorem for arithmetic progressions. So $`N/n\to1`$ as $`n\to\infty`$.

## Setting

$`r`$ is a large prime, $`r\equiv1\pmod\lambda`$, $`q=r^2`$, $`H\le\mathbb F_r^*`$ has order $`\lambda`$, $`V=\mathbb F_q^2`$, and the point set is $`P=(V\setminus0)/H`$, so $`|P|=N=(q^2-1)/\lambda`$. Write $`[x]`$ for the point $`Hx`$. The *$`q`$-class* of $`[x]`$ is the set of points $`[cx]`$, $`c\in\mathbb F_q^*`$. Its *$`r`$-class* is the set of $`[cx]`$, $`c\in\mathbb F_r^*`$, of size $`(r-1)/\lambda`$. Two distinct points $`[x],[x']`$ are of

- type 1 if $`x,x'`$ are independent over $`\mathbb F_q`$;
- type 2 if $`x'=cx`$ with $`c\in\mathbb F_q\setminus\mathbb F_r`$;
- type 3 if $`x'=cx`$ with $`c\in\mathbb F_r^*\setminus H`$.

## Blocks of type 1

For $`[a]\in P`$ let $`B_a=\{[x]:a\cdot x\in H\}`$. There are $`N`$ of them, each with $`q`$ points.

**Lemma 1.** A pair of type 1 lies in exactly $`\lambda`$ blocks $`B_a`$. A pair of type 2 or 3 lies in none, so $`B_a`$ meets each $`q`$-class in at most one point. Two distinct $`B_a,B_{a'}`$ meet in at most $`\lambda`$ points.

*Proof.* If $`x,x'`$ are independent, then $`a\mapsto(a\cdot x,a\cdot x')`$ is a bijection $`V\to\mathbb F_q^2`$, so $`\lambda^2`$ vectors $`a`$, that is $`\lambda`$ points $`[a]`$, satisfy both conditions. If $`x'=cx`$ and both hold, then $`c\in H`$. The last claim is the same count with the roles of $`a`$ and $`x`$ exchanged. ∎

## Blocks of type 2

Fix $`\omega\in\mathbb F_q\setminus\mathbb F_r`$, so $`\mathbb F_q=\mathbb F_r\oplus\omega\mathbb F_r`$. For $`w\in V\setminus0`$ put $`\Phi(w)=\{[w/(\omega+b)]:b\in\mathbb F_r\}`$. It depends only on $`[w]`$, lies in the $`q`$-class of $`w`$, and has $`r`$ points.

**Lemma 2.** (i) A pair of type 2 lies in $`\Phi(w)`$ for exactly $`\lambda`$ points $`[w]`$. (ii) A pair of type 3 lies in no $`\Phi(w)`$. (iii) If $`[w]\ne[w']`$ then $`|\Phi(w)\cap\Phi(w')|\le\lambda`$, and the intersection is empty if $`w'\in\mathbb F_r^*w`$.

*Proof.* The sets $`\Phi(w)`$ containing $`[x]`$ are those with $`[w]=[(\omega+b)x]`$, $`b\in\mathbb F_r`$, one for each $`b`$. Such a $`\Phi(w)`$ also contains $`[cx]`$ iff $`\omega+b=hc(\omega+b')`$ for some $`h\in H`$, $`b'\in\mathbb F_r`$. If $`hc\in\mathbb F_r`$, comparing $`\omega`$-coordinates gives $`hc=1`$, which is excluded for $`c\notin H`$. This proves (ii). If $`c\notin\mathbb F_r`$, then $`hc=d_0+d_1\omega`$ with $`d_1\ne0`$, and the $`\omega`$-coordinate of $`hc(\omega+b')`$ is $`e+d_1b'`$ with $`e`$ independent of $`b'`$. So for each $`h`$ there is exactly one $`b'`$, and then one $`b`$. Different $`h`$ give different $`b`$: if $`h(\omega+b')=h_1(\omega+b'_1)`$ then $`h=h_1`$. This proves (i). For (iii) let $`w'=ew`$ with $`e\notin H`$. A common point is $`[w/(\omega+b)]=[ew/(\omega+b')]`$ with $`\omega+b'=he(\omega+b)`$, and the same computation gives no solution if $`e\in\mathbb F_r`$ and exactly one $`b`$ for each $`h\in H`$ otherwise. ∎

For $`S\subset V\setminus0`$ put $`Y_S=\bigcup_{w\in S}\Phi(w)`$.

**Lemma 3.** Let $`W`$ be a 2-dimensional $`\mathbb F_r`$-subspace of $`V`$ and $`S\subset W\setminus0`$. If every affine $`\mathbb F_r`$-line of $`W`$ that misses 0 contains at most $`\lambda`$ points of $`HS`$, then $`|Y_S\cap B_a|\le\lambda`$ for all $`a`$.

*Proof.* Write $`a\cdot u=f_0(u)+f_1(u)\omega`$ for $`u\in W`$, with $`f_0,f_1:W\to\mathbb F_r`$ linear. The point $`[w/(\omega+b)]`$, $`w\in S`$, lies in $`B_a`$ iff $`a\cdot hw=\omega+b`$ for some $`h\in H`$, that is $`f_1(hw)=1`$ and $`b=f_0(hw)`$. So each point of $`Y_S\cap B_a`$ comes from an element $`u=hw`$ of $`HS`$ with $`f_1(u)=1`$, and $`u`$ determines the point. The set $`f_1=1`$ is empty or an affine line that misses 0. ∎

**The spread.** Write $`\bar x=x^r`$ and $`\mathrm N(x)=x\bar x\in\mathbb F_r`$ for $`x\in\mathbb F_q`$. Fix $`\delta\in\mathbb F_q^*`$ with $`\mathrm N(\delta)\ne1`$. For $`c\in\mathbb F_q^*`$ let $`W_c=\{(x,c(\bar x+\delta x)):x\in\mathbb F_q\}`$. Let $`L_0=\{(x,0)\}`$ and $`L_\infty=\{(0,y)\}`$.

**Lemma 4.** (i) $`V\setminus0`$ is the disjoint union of the sets $`U\setminus0`$ for $`U\in\{L_0,L_\infty\}\cup\{W_c:c\in\mathbb F_q^*\}`$. (ii) No $`W_c`$ meets the $`q`$-classes $`L_0`$ and $`L_\infty`$. It meets $`r+1`$ other $`q`$-classes, each in a 1-dimensional $`\mathbb F_r`$-space. (iii) For $`c\ne c'`$ at most two $`q`$-classes meet both $`W_c`$ and $`W_{c'}`$.

*Proof.* If $`\bar x+\delta x=0`$ with $`x\ne0`$, then $`\mathrm N(\delta)=\mathrm N(-\bar x/x)=1`$, a contradiction. So for $`x\ne0`$ and $`y\neq 0`$ there is exactly one $`c`$ with $`y=c(\bar x+\delta x)`$. This gives (i) and the first claim of (ii). A nonzero vector of $`W_c`$ lies in the $`q`$-class of slope $`y/x=c(u+\delta)`$, where $`u=\bar x/x`$ runs over the $`r+1`$ elements of norm 1, and $`x`$ is determined by $`u`$ up to $`\mathbb F_r^*`$. For (iii), a common slope $`s`$ satisfies $`\mathrm N(s-c\delta)=\mathrm N(c)`$ and $`\mathrm N(s-c'\delta)=\mathrm N(c')`$. Subtracting gives a nontrivial $`\mathbb F_r`$-affine equation $`\mathrm{Tr}(s\,\overline{(c-c')\delta})=\text{const}`$, because $`(c-c')\delta\ne0`$. Its solutions form an affine $`\mathbb F_r`$-line $`s_0+td`$, $`d\ne0`$, on which $`\mathrm N(s-c\delta)-\mathrm N(c)`$ is a quadratic polynomial in $`t`$ with leading coefficient $`\mathrm N(d)\ne0`$. So there are at most two solutions. ∎

**Lemma 5.** Let $`k`$ satisfy $`\lambda^3k^2<2(r-1)`$, and let $`D`$ be a set of at most $`k`$ one-dimensional $`\mathbb F_r`$-subspaces of $`W_c`$. There are vectors $`w_D(d)\in d\setminus0`$, $`d\in D`$, such that every affine line of $`W_c`$ that misses 0 contains at most two points of $`\{h\,w_D(d):h\in H,d\in D\}`$.

*Proof.* An affine line that misses 0 has at most one point in each $`d`$. Choose the vectors one after another. A new vector $`v\in d`$ is bad only if some $`hv`$ lies on a line through $`h_1w_D(d_1)`$ and $`h_2w_D(d_2)`$ with $`d_1\ne d_2`$ already treated. There are at most $`\lambda^2\binom{k-1}2`$ such lines, each meets $`d`$ in at most one point, and $`h`$ has $`\lambda`$ values. So at most $`\lambda^3\binom{k-1}2<r-1`$ vectors are bad. ∎

**Definition of the blocks of type 2.** Let $`k=\lfloor r^{1/4}\rfloor`$. For each $`c`$ take a partition of the $`r+1`$ one-dimensional subspaces of $`W_c`$ into $`\lceil(r+1)/k\rceil`$ parts of size at most $`k`$. Two parts $`D`$ of $`c`$ and $`D'`$ of $`c'`$, $`c\ne c'`$, are *in conflict* if two different $`q`$-classes meet both a member of $`D`$ and a member of $`D'`$.

Choose the partitions independently and uniformly at random. For $`c\neq c'`$ with two common $`q`$-classes, these correspond to two subspaces of $`W_c`$, which are in the same part with probability at most $`(k-1)/r`$, and independently to two subspaces of $`W_{c'}`$. So the expected number of conflicts is at most $`\binom{q-1}2k^2/r^2<k^2r^2/2`$. Fix a choice with at most this many. For each conflict, if it is still present, remove from $`D`$ one of its two members in question and make it a part of its own. This removes the conflict and creates none, since parts only get smaller. The vectors $`w_D(d)`$ are chosen for the final parts. So we have no conflicts and at most

```math
(q-1)\Big(\frac{r+1}k+1\Big)+\frac{k^2r^2}2=O(r^{2.75})
```

parts in total. For each part $`D`$ and each $`t`$ in a set $`T`$ of representatives of $`\mathbb F_r^*/H`$ take the block $`Y_S`$ with $`S=\{t\,w_D(d):d\in D\}`$. Also take the blocks $`\Phi(w)`$ for all points $`[w]`$ in $`L_0`$ and $`L_\infty`$. The number of blocks of type 2 is $`O(r^{2.75})\cdot r+2(q-1)/\lambda=O(r^{3.75})`$.

**Lemma 6.** (i) Each pair of type 2 lies in exactly $`\lambda`$ blocks of type 2, and no pair of type 3 lies in any. (ii) A block of type 2 meets any other block of type 1 or 2 in at most $`\lambda`$ points.

*Proof.* By Lemma 4(i) each point $`[w]`$ is used in exactly one block of type 2: for $`w\in W_c`$ the subspace $`\mathbb F_rw`$ lies in one part $`D`$ and $`[w]=[t\,w_D(d)]`$ for one $`t\in T`$. A block of type 2 contains at most one set $`\Phi(w)`$ from each $`q`$-class, by Lemma 4(ii). So (i) follows from Lemma 2(i), (ii). For (ii), blocks of type 1 are handled by Lemmas 3 and 5 (scaling by $`t`$ preserves the property), and by Lemma 1 for the blocks $`\Phi(w)`$. For two blocks of type 2 look at the $`q`$-classes that meet both. In each of them the intersection is $`\Phi(w)\cap\Phi(w')`$ with $`[w]\ne[w']`$, of size at most $`\lambda`$. If the blocks come from the same $`c`$ and different parts, or one comes from $`L_0`$ or $`L_\infty`$ and the other from some $`W_c`$ or from the other of the two, there is no common $`q`$-class. If they come from the same part and different $`t`$, then all these intersections are empty by Lemma 2(iii). If they come from $`c\ne c'`$, there is at most one common $`q`$-class, since there are no conflicts. Two blocks $`\Phi(w),\Phi(w')`$ in $`L_0`$ or in $`L_\infty`$ are covered by Lemma 2(iii). ∎

## Blocks of type 3

**Traces.** Let $`\ell`$ be a prime with $`\sqrt{(r-1)/\lambda}\le\ell\le2\sqrt{r}`$ and $`\ell>\lambda`$. Embed each $`r`$-class into $`\mathbb F_\ell^2`$ by some injection. In each $`r`$-class take as *traces* the preimages of the $`\lambda\ell^2`$ parabolas $`y=ix^2+bx+a`$ ($`1\le i\le\lambda`$; $`a,b\in\mathbb F_\ell`$), and $`\lambda`$ copies of each two-element set whose image lies on a vertical line $`x=`$ const. Delete all traces with fewer than two points. Two points of an $`r`$-class then lie together in exactly $`\lambda`$ traces, two traces of an $`r`$-class meet in at most $`2\le\lambda`$ points, and each point lies in at most $`\lambda\ell+\lambda(\ell-1)<2\lambda\ell=:\Delta=O(r^{1/2})`$ traces. An $`r`$-class has fewer than $`r`$ points, hence at most $`r\Delta=O(r^{3/2})`$ traces, and there are fewer than $`2r^3`$ $`r`$-classes. A trace lies in one $`r`$-class, so it meets every $`B_a`$ and every $`\Phi(w)`$ in at most one point (Lemmas 1 and 2(ii)).

**Random grouping.** Let $`J=\lceil r^{3.9}\rceil`$. Give each trace one of $`J`$ labels, independently and uniformly. Let $`Z_j`$ be the set of traces with label $`j`$. Call a trace *bad* if it takes part in one of the following events.

- E1: two traces with the same label lie in the same $`q`$-class.
- E2: three traces with the same label, from three different $`q`$-classes, contain points $`p_1,p_2,p_3`$ (one each) that lie in one block $`B_a`$.
- E3: the same with a block of type 2 in place of $`B_a`$.
- E4: traces $`\tau_1,\tau_2`$ with label $`j`$ and $`\tau_1',\tau_2'`$ with label $`j'\ne j`$ such that $`\tau_i\cap\tau_i'\ne\emptyset`$ for $`i=1,2`$, and $`\tau_1,\tau_2`$ lie in different $`q`$-classes.

Expected numbers of events:

- E1: a $`q`$-class has $`r+1`$ $`r`$-classes, so $`O(r^{2.5})`$ traces. The expectation is at most $`(q+1)\,O(r^{5})/J=O(r^{3.1})`$.
- E2: at most $`N q^3\Delta^3/J^2=O(r^{4+6+1.5-7.8})=O(r^{3.7})`$.
- E3: there are $`O(r^{3.75})`$ blocks of type 2, each with at most $`kr=O(r^{1.25})`$ points. The expectation is $`O(r^{3.75+3.75+1.5-7.8})=O(r^{1.2})`$.
- E4: the number of ordered pairs of traces that meet is at most $`N\Delta^2=O(r^5)`$. The expectation is at most $`O(r^{10})/J^2=O(r^{2.2})`$.

Fix labels for which the total number of events is $`O(r^{3.7})`$. Every event involves at most four traces, so there are $`O(r^{3.7})`$ bad traces. The blocks of type 3 are the sets $`\bigcup\{\tau\in Z_j:\tau\text{ not bad}\}`$, $`1\le j\le J`$, and each bad trace as a block of its own. There are $`O(r^{3.9})`$ of them.

**Lemma 7.** (i) Each pair of type 3 lies in exactly $`\lambda`$ blocks of type 3, where equal blocks are counted separately. (ii) A block of type 3 meets every other block in at most $`\lambda`$ points.

*Proof.* Because E1 does not occur among the remaining traces, a grouped block contains at most one trace from each $`q`$-class. So the $`\lambda`$ traces containing a given pair of type 3 are in $`\lambda`$ different blocks, and no other block of type 3 contains the pair. For (ii): a block of type 1 or 2 meets each trace in at most one point, and if it met a grouped block in three points, these would be in three traces from different $`q`$-classes, which is E2 or E3. So the intersection has at most $`2\le\lambda`$ points. A single trace meets a type 3 block inside one $`r`$-class, where that block has at most one trace, so in at most $`\lambda`$ points. If two grouped blocks meet inside only one $`q`$-class, the intersection lies in the intersection of two traces, so it has at most $`\lambda`$ points. If they meet in two different $`q`$-classes, that is E4. ∎

## Conclusion

Count equal blocks separately for the moment. Every pair of points is of one type and lies in at least $`\lambda`$ blocks of that type, by Lemmas 1, 6 and 7. Two blocks meet in at most $`\lambda`$ points, by the same lemmas. The number of blocks is $`N+O(r^{3.75})+O(r^{3.9})=N\,(1+O(N^{-1/40}))`$.

**Deleting points.** Let $`n`$ be large and let $`r`$ be the least prime with $`r\equiv1\pmod\lambda`$ and $`N\ge n`$. There are $`q+1`$ $`q`$-classes, each with $`(q-1)/\lambda`$ points. Write $`N-n=e(q-1)/\lambda+f`$ with integers $`e\ge0`$ and $`0\le f\lt(q-1)/\lambda`$. As $`N-n=o(N)`$, we have $`e=o(q)`$. Delete all points of $`e`$ $`q`$-classes and one point from each of $`f`$ other $`q`$-classes. This is possible since $`e+f\le q+1`$ for large $`n`$. Now $`n`$ points remain. Replace every block by the set of its remaining points, and drop the blocks with at most one remaining point. Conditions (a) and (b) still hold, with equal blocks counted separately.

- A block of type 1 has $`q`$ points, at most one in each $`q`$-class. It keeps at least $`q-e-f\ge q/2-o(q)`$ points, which is more than $`\lambda`$.
- A block of type 2 is a union of sets $`\Phi(w)`$ from different $`q`$-classes. If all these $`q`$-classes were deleted, the block is dropped. Otherwise it keeps at least $`r-1\gt\lambda`$ points.

**Lemma 8.** For large $`n`$ the remaining blocks can be made pairwise distinct, without changing their number, by adding one point to some of them. Conditions (a) and (b) stay true.

*Proof.* Equal blocks have at most $`\lambda`$ points by (a), so they are all of type 3. Let $`\beta`$ be a set that occurs more than once. A single trace lies in one $`q`$-class, and two grouped blocks do not meet in two different $`q`$-classes (E4). So $`\beta`$ lies in one $`q`$-class. A grouped block has at most one trace in each $`q`$-class (E1), so each copy of $`\beta`$ is the remaining part of one trace. Different traces share at most 2 points and $`|\beta|\ge2`$, so $`\beta`$ is a pair of type 3. By Lemmas 1, 6(i) and 7(i) exactly $`\lambda`$ blocks contain $`\beta`$.

For each repeated $`\beta`$ keep one copy, and replace every other copy by $`\beta\cup\{z\}`$. Choose all these points $`z`$ different from each other, each outside the $`r`$-class of its $`\beta`$ and such that $`\beta\cup\{z\}`$ is not one of the blocks before the replacement. This is possible: at most $`O(r^{3.9})`$ points are needed in total, and each choice excludes at most $`r+\lambda`$ further points, while $`n`$ has order $`r^4`$.

*Distinctness.* A new block has two points in the $`r`$-class of its $`\beta`$ and one point elsewhere, so it determines $`\beta`$ and $`z`$. It differs from the old blocks by the choice of $`z`$.

*Condition (a).* If $`\lambda\ge3`$, a new block has $`3\le\lambda`$ points and there is nothing to show. Let $`\lambda=2`$. Then the two copies of $`\beta`$ are the only blocks that contain $`\beta`$, and one of them is kept. So $`\beta\cup\{z\}`$ meets every other old block in at most $`1+1`$ points and the kept copy in two points. Let $`\beta_1\cup\{z_1\}`$ be another new block. Then $`\beta_1\ne\beta`$ and $`z_1\ne z`$. If $`\beta,\beta_1`$ lie in the same $`r`$-class, then $`z,z_1`$ are outside it, and the two blocks share at most one point. If not, then $`\beta\cap\beta_1=\emptyset`$, and the only possible common points are $`z\in\beta_1`$ and $`z_1\in\beta`$. Condition (b) is not affected by adding points. ∎

So $`n\le m_\lambda(n)\le N\,(1+O(N^{-1/40}))=(1+o(1))\,n`$. ∎ For $`n=N`$ no points are deleted, and $`N\le m_\lambda(N)\le N+O(N^{39/40})`$.

## Remarks

1. Cameron's Theorem 1 says that $`m_2(n)=n`$ exactly when there is a biplane on $`n`$ points. So whether $`m_2(n)=n`$ for infinitely many $`n`$ is the open question whether there are infinitely many biplanes. The theorem determines $`m_2(n)`$ up to a factor $`1+o(1)`$ and does not decide that question.
2. The blocks $`B_a`$ alone form a symmetric group divisible design. The content of the proof is that the pairs inside its groups can be covered with only $`o(n)`$ further blocks. Covering them group by group is not enough: there are $`q+1`$ groups of $`(q-1)/\lambda`$ points, and covering one of them with pairwise intersections at most $`\lambda`$ takes at least as many blocks as it has points. The pieces from different groups have to be merged into large blocks.
