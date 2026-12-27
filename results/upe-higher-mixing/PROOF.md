# Minimal systems with uniformly positive entropy that are not mixing of higher order

## 1. Statement

Let $`\sigma`$ be the shift $`(\sigma x)_n=x_{n+1}`$ on $`A^{\mathbb Z}`$ with $`A`$ finite, let $`X\subset A^{\mathbb Z}`$ be a subshift (closed and shift invariant), and let $`[j]=\{x\in X:x_0=j\}`$. A set $`J\subset\mathbb Z`$ is an *independence set* for a tuple $`(U_1,\dots,U_r)`$ of subsets of $`X`$ if for every nonempty finite $`I\subset J`$ and every map $`\varphi:I\to\{1,\dots,r\}`$ there is $`x\in X`$ with $`\sigma^sx\in U_{\varphi(s)}`$ for all $`s\in I`$. The tuple has *positive independence density* if there is $`q>0`$ such that every nonempty finite $`F\subset\mathbb Z`$ contains an independence set with at least $`q|F|`$ elements. An *IE-tuple* is a tuple $`(x_1,\dots,x_r)\in X^r`$ such that $`(U_1,\dots,U_r)`$ has positive independence density for all neighbourhoods $`U_i`$ of $`x_i`$. By a theorem of Kerr and Li ([Independence in topological and C\*-dynamics](https://arxiv.org/abs/math/0603585), Theorem 3.16) the IE-tuples whose entries are not all equal are exactly the entropy tuples. So $`X`$ has uniformly positive entropy (UPE) of order $`r\ge2`$ if and only if every tuple in $`X^r`$ whose entries are not all equal is an IE-tuple. UPE without an order means order $`2`$.

**Theorem.** Let $`k\ge2`$. There are a minimal subshift $`X`$ on the letters $`0,1,\dots,k`$ and integers $`1\le a_1<a_2<\cdots`$ such that

1. every tuple in $`X^k`$ is an IE-tuple, so $`X`$ has UPE of order $`k`$,
2. for every $`n\ge1`$

```math
[0]\cap\sigma^{-a_n}[1]\cap\sigma^{-2a_n}[2]\cap\cdots\cap\sigma^{-ka_n}[k]=\emptyset,
```

3. $`([0],[1],\dots,[k])`$ does not have positive independence density, so $`X`$ does not have UPE of order $`k+1`$.

The sets $`[j]`$ are open and nonempty. For $`k=2`$, parts 1 and 2 with $`a=b=a_n`$ answer Problem 7.4 of Zhang and Zhou ([Uniformly positive entropy and mixing in minimal systems](https://arxiv.org/abs/2611.24665)) in the negative: they ask whether a minimal system with UPE satisfies $`U_0\cap T^{-a}U_1\cap T^{-(a+b)}U_2\ne\emptyset`$ for all nonempty open $`U_0,U_1,U_2`$ and all sufficiently large $`a,b`$. By their Theorem 1.1 the system $`X`$ is topologically mixing. Part 3 shows that also among minimal systems UPE of order $`k`$ does not imply UPE of order $`k+1`$.

## 2. Block subshifts

A *block system* is a sequence $`\mathcal B_0,\mathcal B_1,\dots`$ of nonempty finite sets of nonempty words over $`A`$ such that every word of $`\mathcal B_{n+1}`$ is a concatenation of at least three words of $`\mathcal B_n`$, called its blocks, and every word of $`\mathcal B_n`$ is one of these blocks. Its subshift $`X`$ is the set of all $`x\in A^{\mathbb Z}`$ such that every finite word of $`x`$ occurs in a word of some $`\mathcal B_n`$. For $`m\ge n`$ every word of $`\mathcal B_m`$ is a concatenation of words of $`\mathcal B_n`$, and every word that occurs in a word of $`\mathcal B_n`$ occurs in a word of $`\mathcal B_m`$.

**Lemma 1.** Every word that occurs in a word of some $`\mathcal B_n`$ occurs in an element of $`X`$, and $`X`$ is a minimal subshift.

*Proof.* Let $`\beta\in\mathcal B_n`$. Every word of $`\mathcal B_{n+2}`$ has at least three blocks in $`\mathcal B_{n+1}`$. A middle one of them contains $`\beta`$ as a block, so $`\beta`$ occurs in a word of $`\mathcal B_{n+2}`$ at distance at least $`1`$ from both ends. Repeating this step places $`\beta`$ in words of $`\mathcal B_{n+2i}`$ at distance at least $`i`$ from both ends, and a limit of these words, centred at $`\beta`$, lies in $`X`$. In particular $`X\ne\emptyset`$, and $`X`$ is closed and shift invariant by definition.

Let $`x\in X`$ and let $`\omega`$ be a finite word of some element of $`X`$. Then $`\omega`$ occurs in some $`\beta\in\mathcal B_n`$. Let $`H`$ be the maximal length of the words of $`\mathcal B_{n+1}`$. The word $`x_{[0,2H)}`$ occurs in a word of some $`\mathcal B_m`$ with $`m\ge n+1`$, which is a concatenation of words of $`\mathcal B_{n+1}`$. So $`x_{[0,2H)}`$ contains a complete word of $`\mathcal B_{n+1}`$, hence $`\beta`$, hence $`\omega`$. So the orbit of $`x`$ is dense. ∎

**Lemma 2.** Let $`d>0`$. Suppose that for infinitely many integers $`K\ge1`$ there is an interval of $`K`$ integers that contains an independence set for $`(U_1,\dots,U_r)`$ with at least $`dK`$ elements. Then every nonempty finite $`F\subset\mathbb Z`$ contains an independence set with at least $`d|F|`$ elements.

*Proof.* Let $`F\subset[-R,R]`$, let $`J\subset[a,a+K)`$ be an independence set with $`|J|\ge dK`$, and put $`G=[a-R,a+K+R)`$. For $`f\in F`$ the interval $`f+G`$ contains $`[a,a+K)`$, so $`\sum_{g\in G}|(F+g)\cap J|=|F|\,|J|\ge dK|F|`$. Hence some $`g`$ satisfies $`|(F+g)\cap J|\ge dK|F|/(K+2R)`$. Translates and subsets of independence sets are independence sets, so $`F\cap(J-g)`$ is an independence set in $`F`$ with at least this many elements. The largest size of an independence set in $`F`$ does not depend on $`K`$. Let $`K\to\infty`$. ∎

## 3. The construction

Let $`A=\{0,1,\dots,k\}`$. For $`n\ge1`$ we construct an integer $`\ell_n\ge2`$, a finite set $`\Theta_n`$ of *types*, and for $`\tau\in\Theta_n`$ and $`\varepsilon\in\{0,1\}`$ a nonempty finite set $`\mathcal B_n^\varepsilon(\tau)`$ of words of length $`\ell_n+\varepsilon`$. Put $`\mathcal B_n^\varepsilon=\bigcup_\tau\mathcal B_n^\varepsilon(\tau)`$ and $`\mathcal B_n=\mathcal B_n^0\cup\mathcal B_n^1`$. We also construct words $`b_n\in\mathcal B_n^0`$ and $`b_n'\in\mathcal B_n^1`$. The following properties will hold.

- **(P)** For all $`\tau,\varepsilon`$ and every position $`p\in[0,\ell_n+\varepsilon)`$, at most $`k`$ letters occur at position $`p`$ in the words of $`\mathcal B_n^\varepsilon(\tau)`$.
- **(Q)** The word $`b_n'`$ arises from $`b_n`$ by inserting one letter $`0`$ at some place. That is, $`b_n=gh`$ and $`b'_n=g0h`$ with words $`g,h`$ that may be empty.

**Start.** Let $`\mathcal B_0=A`$, as a set of words of length $`1`$, let $`\Theta_1=A^k`$ and $`\ell_1=k+2`$. For $`\kappa=(\kappa^1,\dots,\kappa^k)\in\Theta_1`$ let

```math
\mathcal B_1^0(\kappa)=\{0\,1\,2\cdots k\,y:y\in\{\kappa^1,\dots,\kappa^k\}\},\qquad
\mathcal B_1^1(\kappa)=\{0\,0\,1\,2\cdots k\,y:y\in\{\kappa^1,\dots,\kappa^k\}\}.
```

Let $`b_1=0\,1\cdots k\,0`$ and $`b_1'=0\,0\,1\cdots k\,0`$. Then (P) and (Q) hold for $`n=1`$.

**Step.** Let $`n\ge1`$ and suppose that level $`n`$ is constructed. Write $`b=b_n`$, $`b'=b'_n`$, and choose the following.

- Let $`L_n=4\ell_n^2`$, and let $`\mathcal C_n`$ be the set of all words of length $`L_n`$ that are concatenations of words of $`\mathcal B_n`$. It contains $`b^{4\ell_n}`$.
- Let $`u_n`$ be a concatenation of words of $`\mathcal B_n`$ in which every word of $`\mathcal B_n`$ appears as a block and whose length is a multiple of $`\ell_n`$. It exists: concatenate all words of $`\mathcal B_n`$ and append copies of $`b'`$, each of which adds $`1`$ to the length modulo $`\ell_n`$.
- Let $`a_n`$ be a multiple of $`\ell_n`$ with $`a_n>|u_n|`$, $`a_n>L_n`$ and $`a_n>a_{n-1}`$ (for $`n\ge2`$), and let $`D_n=ka_n/\ell_n`$. So $`D_n\ell_n=ka_n`$.
- For each $`\tau\in\Theta_n`$ choose a word $`c_\tau\in\mathcal B_n^0(\tau)`$.
- Let $`f_n\ge1`$ be an integer, to be chosen large below.

Let $`\Theta_{n+1}=\Theta_n\times\mathcal C_n^k`$. For $`(\tau,\kappa)\in\Theta_{n+1}`$ with $`\kappa=(\kappa^1,\dots,\kappa^k)`$, let $`\mathcal B_{n+1}^\varepsilon(\tau,\kappa)`$ be the set of all words

```math
b^{D}\,e_\varepsilon\,b^{D}\;u_n\;b^{D}\;y\;b^{D}\;c_\tau^{D}\,z_1z_2\cdots z_{f_n}\,c_\tau^{D}\;b^{D}
\qquad(D=D_n,\ e_0=b,\ e_1=b')
```

with $`y\in\{\kappa^1,\dots,\kappa^k\}`$ and arbitrary $`z_1,\dots,z_{f_n}\in\mathcal B_n^0(\tau)`$. All words with $`\varepsilon=0`$ have the same length, which we call $`\ell_{n+1}`$, and those with $`\varepsilon=1`$ have length $`\ell_{n+1}+1`$. The number $`\ell_{n+1}`$ is a multiple of $`\ell_n`$. Only the term $`f_n\ell_n`$ of $`\ell_{n+1}`$ depends on $`f_n`$, so we can choose $`f_n`$ with

```math
f_n\ell_n\ge(1-2^{-n-1})\,\ell_{n+1}.\qquad(1)
```

Property (P) holds at level $`n+1`$: for given $`\varepsilon`$ and $`(\tau,\kappa)`$ each part of the word stands at a fixed place, the parts other than $`y`$ and the $`z_i`$ are fixed words, $`y`$ is one of $`k`$ words, and $`z_i`$ ranges over $`\mathcal B_n^0(\tau)`$, for which (P) holds.

Finally choose any $`(\tau,\kappa)\in\Theta_{n+1}`$, $`y=\kappa^1`$ and $`z_i=c_\tau`$ for all $`i`$, and let $`b_{n+1}`$ and $`b'_{n+1}`$ be the words with these parameters and $`\varepsilon=0`$, $`\varepsilon=1`$. They differ only in the block $`e_\varepsilon`$, so (Q) at level $`n+1`$ follows from (Q) at level $`n`$.

The sets $`\mathcal B_n`$, $`n\ge0`$, form a block system: every word of $`\mathcal B_{n+1}`$ is a concatenation of words of $`\mathcal B_n`$ with at least three blocks, and all words of $`\mathcal B_n`$ appear as blocks in $`u_n`$ (in $`0\,1\cdots k`$ for $`n=0`$). Let $`X`$ be its subshift. By Lemma 1, $`X`$ is minimal, and each letter occurs in it.

**Sizes.** By (1) and since $`y`$ is a part outside the $`z_i`$, $`L_n\le2^{-n-1}\ell_{n+1}`$ for $`n\ge1`$. Also $`L_{n+1}=4\ell_{n+1}^2\ge4\ell_{n+1}\geq 2L_n`$. Hence for $`n\ge2`$

```math
\sum_{j=1}^{n-1}L_j\le2L_{n-1}\le2^{1-n}\ell_n .\qquad(2)
```

## 4. The forbidden pattern

**Proposition 3.** Let $`n\ge1`$ and let $`x`$ be a finite concatenation of words of $`\mathcal B_{n+1}`$. There is no $`p`$ such that all positions $`p,p+a_n,\dots,p+ka_n`$ lie in $`x`$ and $`x_{p+ia_n}=i`$ for $`0\le i\le k`$.

Part 2 of the theorem follows. For $`x\in X`$ and $`p\in\mathbb Z`$ the word $`x_{[p,p+ka_n]}`$ occurs in a word of some $`\mathcal B_m`$ with $`m\ge n+1`$, and this is a concatenation of words of $`\mathcal B_{n+1}`$.

*Proof.* Write $`\ell=\ell_n`$, $`a=a_n`$, $`D=D_n`$. Suppose that there is such a $`p`$, and let $`Q=\{p,p+a,\dots,p+ka\}`$. The letters at the $`k+1\ge3`$ positions of $`Q`$ are distinct, the positions of $`Q`$ are congruent modulo $`\ell`$, and two elements of $`Q`$ differ by at most $`ka=D\ell`$. So:

> (∗) If a segment of $`x`$ of length at least $`D\ell`$ lies between two positions, not containing them, then the two positions are not both in $`Q`$.

Divide $`x`$ into segments as follows. In each word of $`\mathcal B_{n+1}`$ in the concatenation, $`u_n`$ and $`y`$ are called *inserts* and $`Z=c_\tau^Dz_1\cdots z_{f_n}c_\tau^D`$ is called the *typed segment*. The remaining positions form the *$`b`$-runs*. A $`b`$-run is a maximal segment that contains no position of an insert or typed segment. It is a concatenation of copies of $`b`$ and at most one copy of $`b'`$, because between a typed segment and the next insert $`u_n`$ there is only one place $`e_\varepsilon`$. If a $`b`$-run contains $`b'=g0h`$, we call the inserted letter $`0`$ of (Q) the *defect* of the run. On each side of the defect the run is periodic with period $`\ell`$, since the run is $`b^{m}g\,0\,h\,b^{m'}`$ and both $`b^{m}g`$ and $`hb^{m'}`$ are words of the periodic sequence $`\cdots bbb\cdots`$.

Call the inserts, the typed segments and the defects *obstacles*. In the concatenation any two different obstacles have at least $`D`$ consecutive copies of $`b`$ between them: this is clear from the shape of the words of $`\mathcal B_{n+1}`$, which also begin and end with $`b^D`$. So (∗) gives:

> (∗∗) If an element of $`Q`$ lies in an obstacle or two elements of $`Q`$ lie on different sides of it, then $`Q`$ meets no other obstacle, and no two elements of $`Q`$ lie on different sides of another obstacle.

For the second case note that if $`q<q'`$ in $`Q`$ lie on different sides of the obstacle $`S`$ and $`S'`$ is another obstacle, say to the right of $`S`$, then an element of $`Q`$ in $`S'`$ or to the right of $`S'`$ would be separated from $`q`$ by $`D`$ copies of $`b`$. The other cases are the same.

*Case 1: $`Q`$ meets an insert $`S`$ or has elements on both sides of an insert $`S`$.* The length of $`S`$ is less than $`a`$, so at most one element of $`Q`$ lies in $`S`$. By (∗∗) the other elements, at least $`k\ge2`$ of them, lie in the parts of the two neighbouring $`b`$-runs between $`S`$ and the nearest other obstacles. The part before $`S`$ is an end of $`\cdots bbb`$, and the part after $`S`$ is a beginning of $`bbb\cdots`$. Since $`|S|`$ is a multiple of $`\ell`$, the letter at a position $`q`$ in these parts depends only on $`q`$ modulo $`\ell`$. So at least two elements of $`Q`$ carry the same letter, a contradiction.

*Case 2: $`Q`$ meets a typed segment $`Z`$ of type $`\tau`$ or has elements on both sides of it.* Since $`|Z|\ge D\ell`$, (∗) excludes elements on both sides. So $`Q`$ meets $`Z`$, and by (∗∗) its other elements lie in $`Z`$ or in the parts of the neighbouring $`b`$-runs between $`Z`$ and the nearest other obstacles. All blocks of $`Z`$ have length $`\ell`$. If $`Q`$ meets $`z_1\cdots z_{f_n}`$, then by (∗) all elements of $`Q`$ lie in $`Z`$, because the words $`c_\tau^D`$ of length $`D\ell`$ separate $`z_1\cdots z_{f_n}`$ from the outside of $`Z`$. All elements of $`Q`$ then have the same position inside the blocks of $`Z`$ that contain them. These blocks belong to $`\mathcal B_n^0(\tau)`$, so by (P) at most $`k`$ letters occur at the positions of $`Q`$, a contradiction. If $`Q`$ does not meet $`z_1\cdots z_{f_n}`$, then every element of $`Q`$ lies in a copy of $`c_\tau`$ in $`Z`$ or in one of the neighbouring parts, which are an end of $`\cdots bbb`$ before $`Z`$ and a beginning of $`bbb\cdots`$ after $`Z`$. Since $`|Z|`$ is a multiple of $`\ell`$, there is one position $`j`$ such that each letter in question is the letter of $`c_\tau`$ or of $`b`$ at position $`j`$. So at most two letters occur at the positions of $`Q`$, a contradiction, since $`k+1\ge3`$.

*Case 3: neither case 1 nor case 2 holds.* Then $`Q`$ lies in one $`b`$-run. If an element of $`Q`$ is the defect of this run, it carries the letter $`0`$, so it is $`p`$, the smallest element of $`Q`$. The other $`k\ge2`$ elements lie to the right of the defect and carry the same letter by periodicity, a contradiction. If no element of $`Q`$ is a defect, then two of the at least three elements of $`Q`$ lie on the same side of the defect (or the run has no defect), and they carry the same letter, a contradiction. ∎

## 5. Uniformly positive entropy of order $`k`$

Let $`(x^1,\dots,x^k)\in X^k`$ and $`R\ge1`$, let $`\omega^i=x^i_{[-R,R]}`$ and $`U_i=\{x\in X:x_{[-R,R]}=\omega^i\}`$. We show that $`(U_1,\dots,U_k)`$ has positive independence density. Since $`R`$ is arbitrary, $`(x^1,\dots,x^k)`$ is then an IE-tuple, which is part 1 of the theorem.

There is $`n\ge1`$ such that each $`\omega^i`$ occurs in a word $`\gamma^i\in\mathcal B_n`$, at offset $`o_i`$ say. Write $`\ell=\ell_n`$, so $`0\le o_i\le\ell`$. Every integer $`m\ge\ell^2`$ is the length of a concatenation of words of $`\mathcal B_n`$: write $`m=s\ell+r`$ with $`0\le r<\ell\le s`$ and use $`s-r`$ words of length $`\ell`$ and $`r`$ words of length $`\ell+1`$. Let $`h=\ell^2+\ell`$. The numbers $`h-o_i`$ and

```math
L_n-(h-o_i)-|\gamma^i|\ \ge\ 4\ell^2-(\ell^2+\ell)-(\ell+1)=3\ell^2-2\ell-1\ \ge\ \ell^2
```

are at least $`\ell^2`$ (recall $`\ell\ge2`$). So there are concatenations $`\lambda^i,\rho^i`$ of words of $`\mathcal B_n`$ with $`|\lambda^i|=h-o_i`$ such that $`\kappa^i=\lambda^i\gamma^i\rho^i`$ has length $`L_n`$. Then $`\kappa^i\in\mathcal C_n`$, and $`\omega^i`$ occurs in $`\kappa^i`$ at the same offset $`h`$ for every $`i`$. Let $`\kappa=(\kappa^1,\dots,\kappa^k)\in\mathcal C_n^k`$. Choose types $`\tau_N\in\Theta_N`$ for $`N\ge n+1`$ such that $`\tau_{n+1}=(\tau,\kappa)`$ for some $`\tau\in\Theta_n`$ and $`\tau_{N+1}\in\{\tau_N\}\times\mathcal C_N^k`$.

*Claim.* For $`N\ge n+1`$ there is a set $`G_N\subset[0,\ell_N)`$ with $`|G_N|=\prod_{j=n+1}^{N-1}f_j`$ such that for every map $`\varphi:G_N\to\{1,\dots,k\}`$ some word of $`\mathcal B_N^0(\tau_N)`$ has $`\kappa^{\varphi(g)}`$ at offset $`g`$ for all $`g\in G_N`$.

For $`N=n+1`$ let $`G_{n+1}`$ consist of the offset of $`y`$ in the words of $`\mathcal B_{n+1}^0`$. For the step from $`N`$ to $`N+1`$ let $`G_{N+1}`$ be the union of the sets $`g_i+G_N`$, where $`g_i`$ is the offset of $`z_i`$, $`1\le i\le f_N`$. The words $`z_1,\dots,z_{f_N}\in\mathcal B_N^0(\tau_N)`$ can be chosen independently, so the claim follows by induction.

By (1), $`f_j\ge(1-2^{-j-1})\ell_{j+1}/\ell_j`$, so

```math
|G_N|\ge\frac{\ell_N}{\ell_{n+1}}\prod_{j\ge n+1}(1-2^{-j-1})\ge\frac{\ell_N}{2\ell_{n+1}} .
```

By Lemma 1 every word of $`\mathcal B_N`$ occurs in an element of $`X`$. If it has $`\kappa^{\varphi(g)}`$ at offset $`g`$, it has $`\omega^{\varphi(g)}`$ at offset $`g+h`$. So $`G_N+h+R`$ is an independence set for $`(U_1,\dots,U_k)`$, and it lies in an interval of $`\ell_N`$ integers. By Lemma 2 with $`d=1/(2\ell_{n+1})`$, the tuple $`(U_1,\dots,U_k)`$ has positive independence density. ∎

## 6. No uniformly positive entropy of order $`k+1`$

Let $`M\ge2`$ and let $`S\subset[0,\ell_M)`$ be a set of $`m`$ integers. We bound the number of restrictions $`x|_S`$, $`x\in X`$. The word $`x_{[0,\ell_M)}`$ occurs in a concatenation of words of $`\mathcal B_M`$. All of these have length at least $`\ell_M`$, so $`x_{[0,\ell_M)}`$ occurs in $`\gamma\gamma'`$ for some $`\gamma\in\mathcal B_M^\varepsilon(\tau)`$ and $`\gamma'\in\mathcal B_M^{\varepsilon'}(\tau')`$, at an offset $`c`$ with $`0\le c\le\ell_M`$. By (P), for given $`\varepsilon,\varepsilon',\tau,\tau',c`$ each coordinate of $`x|_S`$ takes at most $`k`$ values. So the number of restrictions is at most

```math
4\,|\Theta_M|^2(\ell_M+1)\,k^m .
```

Since $`\Theta_M=A^k\times\mathcal C_1^k\times\cdots\times\mathcal C_{M-1}^k`$, (2) gives

```math
|\Theta_M|\le(k+1)^{k\,(1+L_1+\cdots+L_{M-1})}\le(k+1)^{k(1+2^{1-M}\ell_M)} .
```

Suppose that $`([0],[1],\dots,[k])`$ has positive independence density, with constant $`q>0`$. Then $`[0,\ell_M)`$ contains an independence set $`S`$ with $`m\ge q\ell_M`$ elements, and all $`(k+1)^m`$ maps $`S\to A`$ are restrictions of elements of $`X`$. Hence

```math
q\,\ell_M\log\frac{k+1}{k}\ \le\ m\log\frac{k+1}{k}\ \le\ \log\bigl(4(\ell_M+1)\bigr)+2k\,(1+2^{1-M}\ell_M)\log(k+1) .
```

Divide by $`\ell_M`$ and let $`M\to\infty`$. The right side tends to $`0`$, a contradiction. So part 3 holds: for any $`x^j\in[j]`$ the tuple $`(x^0,\dots,x^k)`$ of distinct points is not an IE-tuple. ∎
