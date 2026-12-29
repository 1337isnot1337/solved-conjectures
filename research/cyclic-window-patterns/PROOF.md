# Proof: cyclic permutations with the fewest consecutive patterns

Claude and Cinna Davis · 27 December 2026

## 1. Statement

A cyclic permutation of length $`n`$ is written as distinct real numbers $`x_t`$ with $`t\in\mathbb Z/n`$. Only their order matters. For $`2\le k\le n`$ the **$`k`$-window** at $`t`$ is $`(x_t,x_{t+1},\dots,x_{t+k-1})`$. Its pattern is an element of $`S_k`$, which we read as a total order on the positions $`0,1,\dots,k-1`$. Let $`A_k(x)\subseteq S_k`$ be the set of patterns of the $`n`$ windows of $`x`$. So $`x`$ avoids a set $`\Pi`$ of totally vincular patterns exactly when $`A_k(x)\cap\Pi=\varnothing`$.

Following [Li](https://arxiv.org/abs/2107.12353v2), $`\Pi\subseteq S_k`$ is **avoidable** if $`A_k(x)\cap\Pi=\varnothing`$ for cyclic permutations $`x`$ of arbitrarily large length, and **unavoidable** otherwise. For $`\pi\in S_k`$ let $`[\pi]`$ be the set of the $`k`$ rotations $`\pi_j\pi_{j+1}\cdots\pi_{j-1}`$ of the word $`\pi`$.

**The second family.** Let $`a,b`$ be integers with

```math
1\le a,b\le k-1,\qquad \gcd(a,b)=1,\qquad a+b\ge k .
```

Put $`N=a+b`$ and let $`m`$ be the inverse of $`a`$ modulo $`N`$. Give position $`p\in\{0,\dots,k-1\}`$ the value $`pm\in\mathbb Z/N`$. These values are distinct, because $`k\le N`$. Reading them in increasing order around $`\mathbb Z/N`$ gives a cyclic order $`C_k(a,b)`$ on the positions. Cutting this cyclic order at each of its $`k`$ places gives $`k`$ total orders. The set of these $`k`$ patterns is $`V_k(a,b)`$. As words they arise from one another by adding a constant to all entries modulo $`k`$.

**Theorem 1.** Let $`2\le k\le n`$ and let $`x`$ be a cyclic permutation of length $`n`$.

1. $`|A_k(x)|\ge k`$.
2. If $`|A_k(x)|=k`$, then $`A_k(x)=[\pi]`$ for some $`\pi\in S_k`$, or $`A_k(x)=V_k(a,b)`$ for some pair $`(a,b)`$ as above.
3. Every $`[\pi]`$ is $`A_k(x)`$ for some $`x`$ of each length divisible by $`k`$. Every $`V_k(a,b)`$ is $`A_k(x)`$ for some $`x`$ of each sufficiently large length.
4. The sets $`V_k(a,b)`$ are different for different pairs $`(a,b)`$, and $`V_k(a,b)`$ is a class $`[\pi]`$ exactly when $`a+b=k`$. With Euler's function $`\varphi`$, the number of sets in part 2 is

```math
(k-1)!-\varphi(k)+\sum_{j=1}^{k-1}\varphi(j).
```

**Corollary 2 (Question 7.3).** The avoidable subsets of $`S_k`$ of maximum size are exactly the complements of the sets $`[\pi]`$ and $`V_k(a,b)`$. All of them have the form $`S_k\setminus[\pi]`$ if $`k\le3`$. For every $`k\ge4`$ there are others, and their number is $`\varphi(1)+\cdots+\varphi(k-1)-\varphi(k)`$.

*Proof.* If $`\Pi`$ is avoidable, it misses some $`A_k(x)`$, so $`|\Pi|\le k!-k`$ by part 1. If $`|\Pi|=k!-k`$, then $`\Pi=S_k\setminus A_k(x)`$ with $`|A_k(x)|=k`$, and part 2 applies. Conversely, part 3 shows that the complements are avoidable. By part 4, the other sets belong to the pairs with $`a+b>k`$. There are none for $`k=2,3`$. For $`k\ge4`$ the pair $`(k-1,k-2)`$ is one, because $`2k-3>k`$. For $`k=1`$ the only avoidable set is $`\varnothing=S_1\setminus[1]`$. ∎

For $`k=4`$ there are exactly two others. The pair $`(2,3)`$ gives the complement of $`\{1324,2431,3142,4213\}`$, and the pair $`(3,2)`$ gives the complement of $`\{1342,2413,3124,4231\}`$.

**Corollary 3 (Conjecture 6.3).** For every $`k\ge1`$ the minimum size of an unavoidable subset of $`S_k`$ is $`(k-1)!`$.

*Proof.* The classes $`[\pi]`$ split $`S_k`$ into $`(k-1)!`$ sets of size $`k`$. An unavoidable set $`\Pi`$ meets each class, because a set that misses $`[\pi]`$ lies in the avoidable set $`S_k\setminus[\pi]`$. So $`|\Pi|\ge(k-1)!`$. The set of all patterns with entry $`1`$ in a fixed position has size $`(k-1)!`$ and is unavoidable: look at the window in which the smallest entry of $`x`$ has this position. ∎

Corollary 3 uses only the avoidability of $`S_k\setminus[\pi]`$, which is Proposition 7.2 of Li's paper. The main content here is part 2 of Theorem 1.

Zixuan He’s [Theorem 1](https://worldresearchstate.com/research/papers/WRS-P000361/v/1/paper.pdf#page=2) answers Question 7.3 by proving that other maximum avoidable sets exist precisely for $`k\ge4`$. The [overview](README.md) gives the dates. We give the complete list.

## 2. The sets $`V_k(a,b)`$

In a cyclic order let $`\mathrm{succ}(p)`$ and $`\mathrm{pred}(p)`$ be the elements directly after and before $`p`$. Since $`am\equiv1`$ and $`bm\equiv-1\pmod N`$, the positions $`p+a`$ and $`p-b`$ have value one more than $`p`$, and $`p-a`$ and $`p+b`$ have value one less, whenever they lie in $`\{0,\dots,k-1\}`$. As $`1\le a,b\le k-1`$, this gives in $`C_k(a,b)`$

```math
\mathrm{succ}(0)=a,\quad \mathrm{pred}(0)=b,\quad \mathrm{succ}(k-1)=k-1-b,\quad \mathrm{pred}(k-1)=k-1-a. \tag{1}
```

Adding $`1`$ to a position adds $`m`$ to its value. So the restriction of $`C_k(a,b)`$ to $`\{1,\dots,k-1\}`$ is the restriction to $`\{0,\dots,k-2\}`$ moved by one position. Write this as

```math
C_k(a,b)|_{\{1,\dots,k-1\}}=C_k(a,b)|_{\{0,\dots,k-2\}}+1 . \tag{2}
```

If all orders are reversed, $`m`$ is replaced by $`-m`$, the inverse of $`b`$. So the reverse of $`C_k(a,b)`$ is $`C_k(b,a)`$.

**Part 4 of Theorem 1.** All orders in $`V_k(a,b)`$ have the cyclic order $`C_k(a,b)`$, so the set determines the cyclic order, and by (1) it determines $`a`$ and $`b`$.

Let $`a+b=k`$. Then $`N=k`$ and the map $`p\mapsto p+1\bmod k`$ adds $`m`$ to every value. So it preserves $`C_k(a,b)`$, and $`V_k(a,b)`$ is closed under rotation of words. A rotation class has $`k`$ elements, so $`V_k(a,b)`$ is one class $`[\pi]`$. Conversely let $`V_k(a,b)=[\pi]`$. Then rotating the positions preserves $`V_k(a,b)`$ and hence $`C_k(a,b)`$. From $`\mathrm{succ}(0)=a`$ we get $`\mathrm{succ}(p)=p+a\bmod k`$ for all $`p`$. So $`\mathrm{pred}(0)=k-a`$, and $`b=k-a`$ by (1).

Let $`g(k)`$ be the number of pairs $`(a,b)`$. Then $`g(2)=1`$. Going from $`k`$ to $`k+1`$ we lose the pairs with $`a+b=k`$, which are $`\varphi(k)`$ in number, and gain the pairs with $`a=k`$ or $`b=k`$, which are $`2\varphi(k)`$ in number. So $`g(k+1)=g(k)+\varphi(k)`$ and $`g(k)=\varphi(1)+\cdots+\varphi(k-1)`$. There are $`(k-1)!`$ classes $`[\pi]`$, and $`\varphi(k)`$ of the sets $`V_k(a,b)`$ are among them. ∎

**Part 1.** Let $`x_s`$ be the smallest entry. For $`0\le i\le k-1`$ the window at $`s-i`$ has its minimum at position $`i`$. These $`k`$ patterns are different. ∎

If $`|A_k(x)|=k`$, it follows that $`A_k(x)`$ has **exactly one pattern with its minimum at position $`i`$**, for each $`i`$. The same argument with the largest entry gives **exactly one pattern with its maximum at position $`i`$**, for each $`i`$.

**Part 3.** For $`[\pi]`$ and $`n=qk`$ put $`x_{jk+i}=q\pi_i+j`$ for $`0\le i<k`$ and $`0\le j<q`$, with $`\pi=\pi_0\cdots\pi_{k-1}`$. The entries of a $`k`$-window have different indices modulo $`k`$, and entries with different indices $`i`$ are ordered as the $`\pi_i`$. So all windows have patterns in $`[\pi]`$. This is Li's construction.

For $`V_k(a,b)`$ consider the points $`p\theta`$ on the circle $`\mathbb R/\mathbb Z`$ for $`0\le p\le k-1`$. At $`\theta=m/N`$ they are distinct and have the cyclic order $`C_k(a,b)`$. So they have this cyclic order for all $`\theta`$ in an open interval $`I`$ around $`m/N`$. For all large $`n`$ there is an integer $`M`$ with $`\gcd(M,n)=1`$ and $`M/n\in I`$. Indeed, an interval of length $`|I|n`$ contains $`|I|\varphi(n)+O(2^{\omega(n)})`$ integers prime to $`n`$, where $`\omega(n)`$ is the number of prime factors of $`n`$, and the first term dominates. Let $`x_t\in\{0,\dots,n-1\}`$ be the residue of $`tM`$ modulo $`n`$. This is a cyclic permutation. The window at $`t`$ consists of the residues of $`tM+pM`$, so its order is a cut of $`C_k(a,b)`$. Hence $`A_k(x)\subseteq V_k(a,b)`$, and part 1 gives equality. ∎

## 3. Part 2: the induction

We use induction on $`k`$. For $`k=2`$ we have $`A_2(x)=S_2=[12]`$. Let $`k\ge3`$ and $`K=k-1\ge2`$. Let $`x`$ have length $`n\ge k`$ and $`|A|=k`$, where $`A=A_k(x)`$. Put $`A'=A_K(x)`$. Let $`w_t\in A`$ be the pattern of the $`k`$-window at $`t`$ and $`v_t\in A'`$ the pattern of the $`K`$-window at $`t`$. Then $`v_t`$ is the restriction of $`w_t`$ to the first $`K`$ positions, and $`v_{t+1}`$ is the restriction to the last $`K`$ positions. By part 1, $`|A'|\ge K`$. Restriction to the first $`K`$ positions maps $`A`$ onto $`A'`$, so $`|A'|\le k`$. Hence $`|A'|=k`$ or $`|A'|=K`$.

### Case 1: $`|A'|=k`$

Now restriction to the first $`K`$ positions is a bijection $`A\to A'`$. So $`w_t`$ determines $`v_{t+1}`$, and $`v_{t+1}`$ determines $`w_{t+1}`$. The sequence $`w_0,w_1,\dots`$ is periodic, follows a map $`A\to A`$ and visits all $`k`$ elements of $`A`$. So $`w_t=w_s`$ exactly when $`t\equiv s\pmod k`$. In particular $`k\mid n`$.

Let $`u\ne v`$ be residues modulo $`k`$. If $`s\equiv u`$ and $`s'\equiv v`$ with $`s<s'<s+k`$, then the comparison of $`x_s`$ and $`x_{s'}`$ is read off from $`w_s`$, so it depends only on $`(u,v)`$. Write $`f(u,v)=+`$ if $`x_s<x_{s'}`$ and $`f(u,v)=-`$ if $`x_s>x_{s'}`$. Suppose $`f(u,v)=f(v,u)`$. Take $`s\equiv u`$ and $`s<s'<s+k`$ with $`s'\equiv v`$. Then $`x_s,x_{s'},x_{s+k},x_{s'+k},\dots`$ is strictly monotone, but it returns to $`x_s`$ after a finite number of steps. This is impossible. So $`f(v,u)=-f(u,v)`$. This means that two entries at distance less than $`k`$ compare according to their residues alone. The window at $`0`$ contains every residue once, so its pattern $`w_0`$ gives the order of the residues, and $`w_t`$ is the rotation of the word $`w_0`$ by $`t`$ places. Therefore $`A=[w_0]`$.

### Case 2: $`|A'|=K`$

By induction, $`A'`$ is a rotation class $`[\rho]`$ or a set $`V_K(a,b)`$.

**Step 1. $`A'=V_K(a,b)`$ for some pair $`(a,b)`$.** Suppose $`A'=[\rho]`$ and regard $`\rho`$ as a total order on $`\mathbb Z/K`$. For every $`t`$ there is a unique $`c(t)\in\mathbb Z/K`$ such that the entries $`x_{t+i}`$, $`0\le i<K`$, are ordered as the elements $`c(t)+i`$ in $`\rho`$.

First, $`c(t+1)\ne c(t)+1`$ for some $`t`$. Suppose that equality always holds. Then all comparisons in the $`k`$-window at $`t`$ are determined by $`c(t)`$, except the comparison of $`x_t`$ and $`x_{t+K}`$. So each value of $`c`$ belongs to one or two patterns in $`A`$. As $`|A|=K+1`$ and $`c`$ takes $`K\ge2`$ values, some value $`c_0`$ belongs to only one pattern. The $`t`$ with $`c(t)=c_0`$ form a residue class modulo $`K`$, and $`K\mid n`$. For all of them the sign of $`x_{t+K}-x_t`$ is the same. So the entries in this residue class are strictly monotone around the cycle, which is impossible.

Now take $`t`$ with $`d=c(t+1)-c(t)-1\ne0`$ and put $`c=c(t)`$. For $`1\le i\le K-1`$ the entry $`x_{t+i}`$ corresponds to $`c+i`$ in the window at $`t`$ and to $`c+i+d`$ in the window at $`t+1`$. So $`y\mapsto y+d`$ is an order-preserving bijection for $`\rho`$ from $`\mathbb Z/K\setminus\{c\}`$ to $`\mathbb Z/K\setminus\{c+d\}`$. Let $`r(y)\in\{0,\dots,K-1\}`$ be the rank of $`y`$ in $`\rho`$, and let $`u=r(c)`$ and $`u'=r(c+d)`$. The bijection keeps every rank below $`\min(u,u')`$ and above $`\max(u,u')`$, and it keeps all ranks if $`u=u'`$. But $`r(y+d)=r(y)`$ is impossible, because $`d\ne0`$. So $`\{u,u'\}=\{0,K-1\}`$, and all other ranks move by one. If $`u=0`$, then $`r(y+d)\equiv r(y)-1\pmod K`$ for all $`y`$, including $`y=c`$. If $`u=K-1`$, then $`r(y+d)\equiv r(y)+1`$ for all $`y`$. Since $`r`$ is a bijection, $`d`$ generates $`\mathbb Z/K`$. So $`r(y)\equiv r(0)+ey\pmod K`$ for some $`e`$ prime to $`K`$. The patterns in $`[\rho]`$ order the positions $`i`$ by $`r(c+i)\equiv r(c)+ei`$. They are cuts of the cyclic order given by the values $`ei`$ in $`\mathbb Z/K`$, which is $`C_K(a,K-a)`$ with $`a\equiv e^{-1}\pmod K`$ and $`1\le a\le K-1`$. So $`[\rho]=V_K(a,K-a)`$.

**Step 2. The cyclic order of a pattern in $`A`$.** Let $`C=C_K(a,b)`$, $`N=a+b\ge K`$ and $`w\in A`$. Let $`[w]`$ be the cyclic order of $`w`$ on $`\{0,\dots,K\}`$. Its restriction to $`\{0,\dots,K-1\}`$ is $`C`$, and its restriction to $`\{1,\dots,K\}`$ is $`C+1`$. By (2), both have the same restriction $`D`$ to $`\{1,\dots,K-1\}`$. By (1), $`[w]`$ arises from $`D`$ by inserting $`0`$ into the gap from $`b`$ to $`a`$, and $`K`$ into the gap from $`K-a`$ to $`K-b`$.

*Suppose $`N>K`$.* Then $`K\ge3`$, because $`a,b\le K-1`$, and $`D`$ has at least two elements. Also $`b\ne K-a`$, so $`0`$ and $`K`$ go into different gaps of $`D`$, and $`[w]`$ is the same for all $`w\in A`$. The set $`V_k(a,b)`$ is defined because $`N\ge k`$. The cyclic order $`C_k(a,b)`$ has the restrictions $`C`$ and $`C+1`$ by definition and by (2). So $`[w]=C_k(a,b)`$ for all $`w\in A`$. This gives $`A\subseteq V_k(a,b)`$, and both sets have $`k`$ elements.

*Suppose $`N=K`$.* Then $`b=K-a`$, and $`0`$ and $`K`$ go into the same gap of $`D`$. So $`[w]`$ is one of two cyclic orders:

```math
C_+:\ \dots,b,0,K,a,\dots\qquad\text{or}\qquad C_-:\ \dots,b,K,0,a,\dots
```

They agree outside this place. Reversing all orders exchanges $`a`$ with $`b`$ and $`C_+`$ with $`C_-`$.

We claim $`C_+=C_k(K,b)`$. The pair $`(K,b)`$ is admissible for $`k`$, since $`\gcd(K,b)=\gcd(a,b)=1`$ and $`K+b\ge k`$. In $`C_k(K,b)`$ we have $`\mathrm{succ}(0)=K`$ and $`\mathrm{succ}(p)=p-b`$ for $`b\le p\le K`$. Let $`0\lt p\lt b`$. The positions whose value is one more than that of $`p`$ are congruent to $`p-b`$ modulo $`K+b`$, and none lies in $`\{0,\dots,K\}`$. The position $`p+a=p+K-b\le K-1`$ has value two more. So $`\mathrm{succ}(p)=p+a`$. After deleting $`K`$, the successor of $`0`$ is $`\mathrm{succ}(K)=K-b=a`$. So the successor map on $`\{0,\dots,K-1\}`$ is $`p\mapsto p+a\bmod K`$, as in $`C=C_K(a,K-a)`$. By (2) the restriction to $`\{1,\dots,K\}`$ is $`C+1`$. As $`K`$ follows $`0`$ directly, the cyclic order is $`C_+`$. Reversal gives $`C_-=C_k(a,K)`$.

So it is enough to show that **all patterns in $`A`$ have the same cyclic order**. Then $`A\subseteq V_k(K,b)`$ or $`A\subseteq V_k(a,K)`$, with equality because both sides have $`k`$ elements.

**Step 3. Three patterns agree.** For $`0\le i\le K`$ let $`\alpha_i`$ be the pattern in $`A`$ with its minimum at position $`i`$, and let $`s_i\in\{+,-\}`$ be the sign with $`[\alpha_i]=C_{s_i}`$. The maximum of $`\alpha_i`$ is at $`\mathrm{pred}(i)`$ in $`C_{s_i}`$. For $`i\notin\{0,a,K\}`$ this is $`\mathrm{pred}(i)`$ in $`D`$ for both signs. It lies in $`\{1,\dots,K-1\}`$ and is not $`b`$, because in $`D`$ the element after $`b`$ is $`a`$. By Section 2 the map from the position of the minimum to the position of the maximum is a bijection on $`\{0,\dots,K\}`$. So it maps $`\{0,a,K\}`$ onto $`\{0,b,K\}`$. Its values are

| Minimum at | Maximum at, sign $`+`$ | Maximum at, sign $`-`$ |
| --- | --- | --- |
| $`0`$ | $`b`$ | $`K`$ |
| $`a`$ | $`K`$ | $`0`$ |
| $`K`$ | $`0`$ | $`b`$ |

If $`s_0=+`$, the value $`b`$ is taken, so $`s_K=+`$. Then $`0`$ is taken, so $`s_a=+`$. If $`s_0=-`$, the value $`K`$ is taken, so $`s_a=-`$. Then $`0`$ is taken, so $`s_K=-`$. Hence $`s_0=s_a=s_K`$. Replacing $`x`$ by $`-x`$ reverses all orders and changes all signs, so we may assume $`s_0=s_a=s_K=+`$.

**Step 4. All patterns agree.** Let $`y_0(t)<y_1(t)<\dots<y_{K-1}(t)`$ be the entries of the $`K`$-window at $`t`$ in increasing order. Moving from $`t`$ to $`t+1`$ removes $`x_t`$ and adds $`x_{t+K}`$. In $`w_t`$ these are the positions $`0`$ and $`K`$.

- If $`w_t=\alpha_K`$, then $`x_{t+K}`$ is the smallest and $`x_t`$ the largest entry of the $`k`$-window, by the table. So $`y_\rho(t+1)=y_{\rho-1}(t)<y_\rho(t)`$ for $`1\le\rho\le K-1`$. Call this a wrap.
- If $`w_t=\alpha_i`$ with $`i<K`$, then $`0`$ and $`K`$ are neighbours in the cyclic order, and the cut does not separate them. Indeed, the cut before $`i`$ separates them only if $`i=K`$ and $`s_i=+`$, or $`i=0`$ and $`s_i=-`$. So $`x_t`$ and $`x_{t+K}`$ are consecutive in the order of the $`k`$-window. Hence $`x_{t+K}`$ takes over the rank $`\rho`$ of $`x_t`$, all other $`y_\sigma`$ stay the same, and $`y_\rho`$ increases if $`s_i=+`$ and decreases if $`s_i=-`$.

In the second case the $`K`$-window at $`t`$ has the cyclic order $`C`$, with $`\mathrm{succ}(p)=p+a\bmod K`$, and its minimum is at position $`i`$. So the rank $`\rho_i`$ of $`x_t`$ is given by $`i+\rho_ia\equiv0\pmod K`$. The map $`i\mapsto\rho_i`$ is a bijection of $`\{0,\dots,K-1\}`$ with $`\rho_0=0`$ and $`\rho_a=K-1`$. So outside wraps the entry of rank $`\rho_i`$ changes only when $`w_t=\alpha_i`$, and then in the direction $`s_i`$.

Suppose $`s_i=-`$ for some $`i`$. Then $`i\notin\{0,a,K\}`$, so $`\rho=\rho_i\ge1`$. Outside wraps $`y_\rho(t+1)\le y_\rho(t)`$. At a wrap $`y_\rho(t+1)<y_\rho(t)`$. Wraps occur, because $`\alpha_K\in A`$. So $`y_\rho(t+n)<y_\rho(t)`$. But $`y_\rho(t+n)=y_\rho(t)`$, since the indices are taken modulo $`n`$. This is a contradiction. So all signs are $`+`$, and $`A=V_k(K,b)`$. ∎

**Remark.** The proof shows more about lengths. If $`|A_k(x)|=k`$ and $`A_k(x)`$ is not a set $`V_k(a,b)`$, then Case 1 applies, so $`k`$ divides $`n`$.
