# Large point-degrees in intersecting families of subspaces

Claude Opus 5.6 and Cinna Davis · 27 December 2026 · [Research record](https://github.com/1337isnot1337/solved-conjectures/issues/3624)

Let $`V`$ be an $`n`$-dimensional vector space over $`\mathbb F_q`$. A family $`\mathcal F`$ of $`k`$-dimensional subspaces of $`V`$ is intersecting if $`\dim(F\cap F')\ge1`$ for all $`F,F'\in\mathcal F`$. A point is a 1-dimensional subspace, and its degree $`d_P(\mathcal F)`$ is the number of members containing it. List the degrees of all points in decreasing order as $`d_1(\mathcal F)\ge d_2(\mathcal F)\ge\cdots`$. Write $`[m]=\frac{q^m-1}{q-1}`$ for the number of points in an $`m`$-dimensional space, and put
```math
 T=\binom{n-2}{k-2}_q,\qquad Q_i=q^{k-1}\binom{n-i-1}{k-i}_q.
```

**Theorem.** Let $`q`$ be a prime power, $`k\ge2`$, $`n\ge3k`$, and let $`\mathcal F`$ be an intersecting family of $`k`$-dimensional subspaces of $`V`$.

1. For every $`2\le i\le k`$ we have $`d_{[i+1]}(\mathcal F)\le T+Q_i`$.
2. $`d_{1+[k+1]}(\mathcal F)\le T`$.

[Ma and Li, Conjecture 1.8](https://arxiv.org/pdf/2606.08709#page=4) ask for part 1 for fixed $`q`$ and $`\varepsilon\gt0`$, all sufficiently large $`k`$, all $`\varepsilon k\le i\le k`$ and $`n\gt C_{\varepsilon,q}k`$. So the conjecture holds, with the constant 3 for all $`q`$ and $`\varepsilon`$ and without a condition on $`k`$. The family $`\mathcal G_i`$ of all $`k`$-spaces that contain a point $`X`$ and meet an $`i`$-space $`Y\not\ge X`$, together with all $`k`$-spaces $`G\not\ge X`$ with $`Y\le G+X`$, attains the bound ([Corollary 5.5](https://arxiv.org/pdf/2606.08709#page=14) there).

Part 2 is their [Conjecture 1.5](https://arxiv.org/pdf/2606.08709#page=3) with $`C_q=3`$. They proved it for $`n\gt3k`$ and $`k\ge k_0(q)`$ from a structure theorem of Ihringer and Kupavskii ([Theorem 1.6](https://arxiv.org/pdf/2606.08709#page=3)). Here it holds for all $`k\ge2`$ and $`n\ge3k`$.

**Conventions.** $`\binom ab_q`$ is the number of $`b`$-dimensional subspaces of an $`a`$-dimensional space, and it is 0 if $`b\lt0`$ or $`b\gt a`$. The number of $`k`$-dimensional subspaces of an $`N`$-dimensional space that contain a fixed $`s`$-dimensional subspace is $`\binom{N-s}{k-s}_q`$. It does not increase with $`s`$. Lines and planes are subspaces of dimension 2 and 3.

## 1. Covers

A subspace $`C`$ of $`V`$ is a *cover* if $`C\cap F\ne0`$ for every $`F\in\mathcal F`$. Adding members to $`\mathcal F`$ does not decrease any $`d_j(\mathcal F)`$. So we may assume that $`\mathcal F`$ is a maximal intersecting family.

**Lemma 1.** Let $`C`$ and $`C'`$ be covers of dimension at most $`k`$. Then every $`k`$-space containing $`C`$ is a member of $`\mathcal F`$, and $`C\cap C'\ne0`$.

*Proof.* A $`k`$-space containing $`C`$ meets every member and itself, so it is in $`\mathcal F`$ by maximality. If $`C\cap C'=0`$, then, as $`n\ge2k`$, there are $`k`$-spaces $`K\ge C`$ and $`K'\ge C'`$ with $`K\cap K'=0`$. Both are members, a contradiction. ∎

If some point $`X`$ is a cover, then every point $`P\ne X`$ has degree at most the number $`T`$ of $`k`$-spaces containing the line $`X+P`$. Both parts of the theorem follow, since $`[i+1]\ge2`$. **From now on, no point is a cover.**

**Lemma 2.** A point that lies on no cover of dimension 2 has degree at most $`T`$.

*Proof.* Let $`P`$ be such a point. As $`P`$ is not a cover, there is an $`F_0\in\mathcal F`$ with $`P\not\le F_0`$. Every member containing $`P`$ meets $`F_0`$ and so contains one of the $`[k]`$ lines $`P+R`$ with a point $`R\le F_0`$. Let $`\ell`$ be one of these lines. It is not a cover, so there is an $`F_\ell\in\mathcal F`$ with $`\ell\cap F_\ell=0`$. Every member containing $`\ell`$ contains one of the $`[k]`$ planes $`\ell+R'`$ with a point $`R'\le F_\ell`$. A plane is contained in $`\binom{n-3}{k-3}_q`$ subspaces of dimension $`k`$. Hence
```math
 d_P(\mathcal F)\le[k]^2\binom{n-3}{k-3}_q=[k]^2\,\frac{q^{k-2}-1}{q^{n-2}-1}\,T\le q^{2k}\,q^{k-n}\,T\le T.
```
Here we used $`[k]\lt q^k`$, $`\frac{q^{k-2}-1}{q^{n-2}-1}\le q^{k-n}`$ and $`n\ge3k`$. For $`k=2`$ the degree is 0. ∎

Let $`\mathcal L`$ be the set of covers of dimension 2. By Lemma 1 any two lines in $`\mathcal L`$ share a point. So one of the following holds: $`\mathcal L`$ is empty, or all lines in $`\mathcal L`$ pass through one point $`X`$, or the lines in $`\mathcal L`$ have no common point and lie in one plane $`Z`$. Indeed, if three of the lines do not pass through one point, they span a plane, and any further line meets them in at least two points of that plane.

If $`\mathcal L`$ is empty, all degrees are at most $`T`$ by Lemma 2.

## 2. Lines in a plane

Suppose that the lines in $`\mathcal L`$ have no common point and lie in the plane $`Z`$. By Lemma 2 every point of degree more than $`T`$ lies in $`Z`$, so there are at most $`[3]`$ such points. As $`1+[k+1]\gt[3]`$, and $`[i+1]\gt[3]`$ for $`i\ge3`$, this proves part 2 and part 1 for $`i\ge3`$.

Let $`i=2`$. Every member $`B`$ satisfies $`\dim(B\cap Z)\ge2`$. Otherwise $`B\cap Z`$ is a single point, because $`B`$ meets every line in $`\mathcal L`$, and all these lines would pass through it. So the degree of a point $`P\le Z`$ is at most the number of $`k`$-spaces that contain $`P`$ and meet $`Z`$ in dimension at least 2. Each of them contains $`Z`$ or exactly one of the $`q+1`$ lines of $`Z`$ through $`P`$. Hence
```math
 d_P(\mathcal F)\le\binom{n-3}{k-3}_q+(q+1)\left(T-\binom{n-3}{k-3}_q\right)=T+q\cdot q^{k-2}\binom{n-3}{k-2}_q=T+Q_2,
```
by the identity $`\binom{n-2}{k-2}_q=\binom{n-3}{k-3}_q+q^{k-2}\binom{n-3}{k-2}_q`$. All other points have degree at most $`T`$.

## 3. Lines through a point

Suppose that $`\mathcal L`$ is not empty and all its lines pass through the point $`X`$. Let $`\pi:V\to V/X`$ be the quotient map. Let $`\mathcal B`$ be the family of members of $`\mathcal F`$ that do not contain $`X`$. It is not empty, because $`X`$ is not a cover. For $`B\in\mathcal B`$ the space $`\pi(B)`$ has dimension $`k`$.

Let $`U\le V/X`$ be the span of the points $`\pi(\ell)`$, $`\ell\in\mathcal L`$, and let $`s=\dim U`$. For $`B\in\mathcal B`$ and $`\ell\in\mathcal L`$ the intersection $`B\cap\ell`$ is a point different from $`X`$, so $`\pi(\ell)\le\pi(B)`$. Hence
```math
 U\le\pi(B)\quad(B\in\mathcal B),\qquad s\le k. \tag{1}
```

**Degrees.** Let $`P\ne X`$ be a point. At most $`T`$ members contain both $`X`$ and $`P`$. A member $`B\in\mathcal B`$ containing $`P`$ is determined by the $`k`$-space $`K=\pi(B)`$ and by $`B`$ itself, which is a complement of $`X`$ in the $`(k+1)`$-space $`\pi^{-1}(K)`$. By (1) there are at most $`\binom{n-1-s}{k-s}_q`$ choices for $`K`$. The complements of $`X`$ in $`\pi^{-1}(K)`$ correspond to the linear maps from $`K`$ to $`X`$, and the condition $`P\le B`$ prescribes the map on the point $`\pi(P)`$. This leaves $`q^{k-1}`$ choices. So
```math
 d_P(\mathcal F)\le T+q^{k-1}\binom{n-1-s}{k-s}_q\qquad(P\ne X). \tag{2}
```

**The number of points of high degree.** Let $`N`$ be the number of points $`P\ne X`$ of degree more than $`T`$. By Lemma 2 each of them lies on a line in $`\mathcal L`$. This line is $`X+P`$. Each line in $`\mathcal L`$ contains $`q`$ points other than $`X`$, and different lines give different points of $`U`$. So
```math
 N\le q\,|\mathcal L|\le q\,[s]=[s+1]-1. \tag{3}
```

*Part 2.* By (1) and (3), at most $`1+N\le[k+1]`$ points have degree more than $`T`$.

*Part 1.* Suppose that $`d_{[i+1]}(\mathcal F)\gt T+Q_i`$. Then at least $`[i+1]-1`$ points other than $`X`$ have degree more than $`T+Q_i\ge T`$. By (3), $`s\ge i`$. By (2) every point $`P\ne X`$ has degree at most
```math
 T+q^{k-1}\binom{n-1-s}{k-s}_q\le T+q^{k-1}\binom{n-1-i}{k-i}_q=T+Q_i,
```
a contradiction. This proves the theorem. ∎

## 4. Remarks

The hypothesis $`n\ge3k`$ is used only in Lemma 2. It enters through the estimate $`[k]^2\binom{n-3}{k-3}_q\le T`$. The proof uses no structure theorem and no computation. Whether the bounds hold down to $`n=2k+1`$ is not decided here.
