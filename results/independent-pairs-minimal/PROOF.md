# Independent pairs in minimal systems need not form an independent triple

## 1. Statement

Let $`\sigma`$ be the shift $`(\sigma x)_n=x_{n+1}`$ on $`A^{\mathbb Z}`$, where $`A`$ is a finite alphabet, and let $`X\subset A^{\mathbb Z}`$ be closed and shift invariant. Write $`x_{[a,b]}`$ for the word $`x_ax_{a+1}\cdots x_b`$, and $`[j]=\{x\in X:x_0=j\}`$.

A set $`J\subset\mathbb Z`$ is an *independence set* for a tuple $`(U_1,\dots,U_r)`$ of subsets of $`X`$ if for every nonempty finite $`I\subset J`$ and every map $`\varphi:I\to\{1,\dots,r\}`$ there is $`x\in X`$ with $`\sigma^sx\in U_{\varphi(s)}`$ for all $`s\in I`$. The tuple has *positive independence density* if there is $`q>0`$ such that every nonempty finite set $`F\subset\mathbb Z`$ contains an independence set with at least $`q|F|`$ elements. A tuple $`(x_1,\dots,x_r)\in X^r`$ is

- an IE-tuple if $`(U_1,\dots,U_r)`$ has positive independence density,
- an IT-tuple if $`(U_1,\dots,U_r)`$ has an infinite independence set,
- an IN-tuple if $`(U_1,\dots,U_r)`$ has arbitrarily large finite independence sets,

in each case for all neighbourhoods $`U_i`$ of $`x_i`$. These are the definitions of García-Ramos and Li, [Local entropy theory and applications](https://arxiv.org/abs/2401.10012), for the group $`\mathbb Z`$. IE-tuples and IT-tuples are IN-tuples.

**Theorem.** Let $`k\ge3`$. There are a minimal subshift $`X`$ on $`k`$ letters and distinct points $`x_i\in X`$, for $`i\in\mathbb Z/k`$, such that

1. for every $`o\in\mathbb Z/k`$ the tuple $`(x_i)_{i\ne o}`$ is an IE-tuple and an IT-tuple, and hence an IN-tuple,
2. $`(x_i)_{i\in\mathbb Z/k}`$ is not an IN-tuple, and hence neither an IT-tuple nor an IE-tuple.

Since $`\mathbb Z`$ is amenable, $`X`$ carries an invariant probability measure. An independence set for $`(U_i)_{i\in S}`$ is one for every tuple with entries among the $`U_i`$, $`i\in S`$, so by part 1 every pair $`(x_i,x_j)`$, also with $`i=j`$, is an IE-pair and an IT-pair. With $`k=3`$ this answers Question 4.38 of the survey in the negative for IT-tuples, IE-tuples and IN-tuples.

The letters are the elements of $`\mathbb Z/k`$ throughout.

## 2. Independence density from long intervals

**Lemma 1.** Let $`d>0`$. Suppose that for infinitely many integers $`K\ge1`$ there is an interval of $`K`$ integers that contains an independence set for $`(U_1,\dots,U_r)`$ with at least $`dK`$ elements. Then every nonempty finite $`F\subset\mathbb Z`$ contains an independence set with at least $`d|F|`$ elements.

*Proof.* Let $`F\subset[-R,R]`$, let $`J\subset[a,a+K)`$ be an independence set with $`|J|\ge dK`$, and put $`G=[a-R,a+K+R)`$. For $`f\in F`$ the interval $`f+G`$ contains $`[a,a+K)`$. Hence

```math
\sum_{g\in G}|(F+g)\cap J|=\sum_{f\in F}|(f+G)\cap J|=|F|\,|J|\ge dK|F| .
```

So some $`g`$ satisfies $`|(F+g)\cap J|\ge dK|F|/(K+2R)`$. Translates and subsets of independence sets are independence sets, because $`X`$ is shift invariant. Thus $`F\cap(J-g)`$ is an independence set in $`F`$ with at least $`dK|F|/(K+2R)`$ elements. The largest size of an independence set in $`F`$ does not depend on $`K`$, so letting $`K\to\infty`$ gives the claim. ∎

## 3. A minimal subshift with few patterns

Let $`v(n)`$ be the exponent of $`2`$ in the integer $`n\ne0`$, and $`\theta_n=v(n)\bmod k`$ for $`n\neq 0`$. Let $`T`$ be the set of all $`t\in(\mathbb Z/k)^{\mathbb Z}`$ such that every finite word of $`t`$ occurs in the sequence $`\theta_1\theta_2\theta_3\cdots`$. The set $`T`$ is closed and shift invariant.

**Lemma 2.**

1. For each $`o\in\mathbb Z/k`$ the sequence $`t^o`$ with $`t^o_0=o`$ and $`t^o_n=\theta_n`$ for $`n\ne0`$ lies in $`T`$.
2. For every finite word $`\tau`$ that occurs in an element of $`T`$ there is $`M`$ such that, for every $`t\in T`$, the set of positions at which $`\tau`$ occurs in $`t`$ contains a residue class modulo $`2^M`$.
3. For every finite $`N\subset\mathbb Z`$ with $`m\ge1`$ elements, the restrictions $`t|_N`$, $`t\in T`$, take at most $`km^2`$ values.

*Proof.* (1) Let $`R\ge1`$ and choose $`M\equiv o\pmod k`$ with $`2^M>R`$. For $`0<|n|\le R`$ we have $`v(n)<M`$, so $`\theta_{2^M+n}=\theta_n`$. Also $`\theta_{2^M}=o`$. So $`t^o_{[-R,R]}`$ occurs in $`\theta_1\theta_2\cdots`$ around position $`2^M`$.

(2) Let $`\tau=\theta_p\cdots\theta_{p+L-1}`$ with $`p\ge1`$ and choose $`M`$ with $`2^M\geq p+L`$. For $`p\le j<p+L`$ and $`i\ge0`$ we have $`v(j)<M`$ and so $`\theta_{j+2^Mi}=\theta_j`$. So $`\tau`$ occurs in $`\theta_1\theta_2\cdots`$ at every position $`p+2^Mi`$, $`i\ge0`$, and these are all the positions $`n\ge1`$ with $`n\equiv p\pmod{2^M}`$, because $`p<2^M`$. Let $`t\in T`$. For each $`R`$ the word $`t_{[-R,R]}`$ occurs in $`\theta_1\theta_2\cdots`$, so there is a residue class $`c_R`$ modulo $`2^M`$ such that $`\tau`$ occurs in $`t`$ at every $`n\in c_R`$ with $`[n,n+L)\subset[-R,R]`$. Some class $`c`$ equals $`c_R`$ for infinitely many $`R`$, and $`\tau`$ occurs in $`t`$ at every $`n\in c`$.

(3) Each restriction equals $`(\theta_{q+n})_{n\in N}`$ for some integer $`q`$ with $`q+n\ge1`$ on $`N`$. Let $`e=\max_{n\in N}v(q+n)`$ and let $`e=v(q+n_*)`$ with $`n_*\in N`$. Let $`n\in N`$, $`n\neq n_*`$, and use $`n-n_*=(q+n)-(q+n_*)`$. If $`v(q+n)<e`$, then $`v(n-n_*)=v(q+n)<e`$. If $`v(q+n)=e`$, then $`v(n-n_*)>e`$, since the difference of two odd integers is even. So the restriction is determined by $`n_*`$, by $`e\bmod k`$ and by the set $`\{n\in N\setminus\{n_*\}:v(n-n_*)<e\}`$: on this set the value is $`v(n-n_*)\bmod k`$, and elsewhere on $`N`$ it is $`e\bmod k`$. For fixed $`n_*`$ these sets increase with $`e`$ and lie in a set of $`m-1`$ elements, so there are at most $`m`$ of them. This gives at most $`m\cdot k\cdot m`$ restrictions. ∎

## 4. A minimal subshift with independent words and odd periods

Put $`B_0=\mathbb Z/k`$, regarded as a set of words of length $`\ell_0=1`$. Suppose $`B_n`$ is a finite set of words of the same odd length $`\ell_n`$. Let $`r_n=|B_n|`$, let $`u_n`$ be the concatenation of all words of $`B_n`$ in some order, and choose $`s_n\ge2`$ with $`r_n+s_n`$ odd and $`r_n\le2^{-n-2}(r_n+s_n)`$. Put

```math
B_{n+1}=\{u_n\beta_1\beta_2\cdots\beta_{s_n}:\beta_1,\dots,\beta_{s_n}\in B_n\},\qquad \ell_{n+1}=(r_n+s_n)\ell_n .
```

Every word of $`B_n`$ is one of the blocks of every word of $`B_{n+1}`$. For $`N\ge n`$, a word of $`B_N`$ is a concatenation of words of $`B_n`$. Let $`W`$ be the set of all $`w\in(\mathbb Z/k)^{\mathbb Z}`$ such that every finite word of $`w`$ occurs in a word of some $`B_n`$. It is closed and shift invariant.

**Extension.** Every $`\beta\in B_n`$ occurs in $`W`$. In a word of $`B_{n+1}`$ whose free blocks $`\beta_1,\beta_2`$ are equal to $`\beta`$, the block $`\beta_1`$ is neither the first nor the last block. Repeating this step places $`\beta`$ in words of $`B_N`$ at distances from both ends that tend to infinity with $`N`$, and a limit of these words is an element of $`W`$.

**Lemma 3.** For every finite word $`\omega`$ that occurs in an element of $`W`$ there is an odd number $`\ell`$ such that, for every $`w\in W`$, the set of positions at which $`\omega`$ occurs in $`w`$ contains a residue class modulo $`\ell`$.

*Proof.* The word $`\omega`$ occurs in some $`\beta\in B_n`$, and $`\beta`$ occurs at a fixed place in $`u_n`$. So there is $`c`$ such that $`\omega`$ occurs at offset $`c`$ in every word of $`B_{n+1}`$. For $`N>n`$ it occurs in every word of $`B_N`$ at the offsets $`c+i\ell_{n+1}`$, $`0\le i<\ell_N/\ell_{n+1}`$. Let $`w\in W`$. For each $`R`$ the word $`w_{[-R,R]}`$ occurs in a word of some $`B_N`$, and we may take $`N>n`$ because each word of $`B_N`$ occurs in the words of $`B_{N+1}`$. So there is a residue class $`c_R`$ modulo $`\ell=\ell_{n+1}`$ such that $`\omega`$ occurs in $`w`$ at every position $`j\in c_R`$ for which $`w_{[-R,R]}`$ contains the whole block of length $`\ell`$ around that occurrence. As in Lemma 2, a class that equals $`c_R`$ for infinitely many $`R`$ has the required property. ∎

**Free places.** Put $`F_{n,n}=\{0\}`$ and, for $`N\ge n`$,

```math
F_{n,N+1}=\bigcup_{i=0}^{s_N-1}\bigl((r_N+i)\ell_N+F_{n,N}\bigr).
```

By induction on $`N`$, the set $`F_{n,N}\subset[0,\ell_N)`$ consists of multiples of $`\ell_n`$, and for every map $`\sigma:F_{n,N}\to B_n`$ there is a word of $`B_N`$ that has $`\sigma(f)`$ at offset $`f`$ for every $`f\in F_{n,N}`$. Moreover

```math
|F_{n,N}|=\prod_{j=n}^{N-1}s_j=\frac{\ell_N}{\ell_n}\prod_{j=n}^{N-1}\Bigl(1-\frac{r_j}{r_j+s_j}\Bigr)\ge\frac{\ell_N}{\ell_n}\Bigl(1-\sum_{j\ge0}2^{-j-2}\Bigr)=\frac{\ell_N}{2\ell_n}.
```

**The points $`w^i`$.** For $`i\in\mathbb Z/k`$ let $`\beta^i_0=i`$ and $`\beta^i_{n+1}=u_n\,\beta^i_n\,\beta^0_n\cdots\beta^0_n`$ with $`s_n-1`$ copies of $`\beta^0_n`$. Then $`\beta^i_n\in B_n`$, and $`\beta^i_n`$ stands at offset $`r_n\ell_n`$ in $`\beta^i_{n+1}`$. With $`a_n=\sum_{j<n}r_j\ell_j`$ there is therefore a unique sequence $`w^i`$ whose restriction to $`[-a_n,\ell_n-a_n)`$ is $`\beta^i_n`$ for every $`n`$. Here $`a_n\to\infty`$, and $`\ell_n-a_n\to\infty`$ because $`s_n\ge2`$. So $`w^i\in W`$, and $`w^i_0=i`$.

**Lemma 4.** Let $`n\ge0`$. There is an infinite set $`D\subset\mathbb Z`$ such that

1. $`|D\cap[-a_N,\ell_N-a_N+a_n)|\ge\ell_N/(2\ell_n)`$ for all $`N\ge n`$,
2. for every map $`\sigma:D\to\mathbb Z/k`$ there is $`w\in W`$ with $`w_{[d-a_n,\,d-a_n+\ell_n)}=\beta^{\sigma(d)}_n`$ for all $`d\in D`$.

*Proof.* Put $`D_N=F_{n,N}-a_N+a_n`$. The part $`i=0`$ of $`F_{n,N+1}`$ and $`a_{N+1}=a_N+r_N\ell_N`$ give $`D_N\subset D_{N+1}`$. Let $`D=\bigcup_ND_N`$. Part 1 follows from $`D_N\subset[-a_N+a_n,\ell_N-a_N+a_n)`$ and the bound for $`|F_{n,N}|`$, and it shows that $`D`$ is infinite. For part 2, take a word of $`B_N`$ that has $`\beta_n^{\sigma(d)}`$ at offset $`d-a_n+a_N`$ for all $`d\in D_N`$, and place it on $`[-a_N,\ell_N-a_N)`$. By the extension remark it is a word of some element of $`W`$. Since $`W`$ is compact, a limit as $`N\to\infty`$ has the required property for all $`d\in D`$. ∎

## 5. The example

Define $`g:\mathbb Z/k\times\mathbb Z/k\to\mathbb Z/k`$ by $`g(o,j)=j`$ for $`j\ne o`$ and $`g(o,o)=o+1`$. Then $`g(o,j)\neq o`$ always. Define

```math
\Phi:T\times W\to(\mathbb Z/k)^{\mathbb Z},\qquad\Phi(t,w)_n=g(t_n,w_n),\qquad X=\Phi(T\times W).
```

The map $`\Phi`$ is continuous and commutes with the shifts, so $`X`$ is a subshift.

**$`X`$ is minimal.** It is enough to show that $`T\times W`$ is minimal. Let $`(t,w),(t',w')\in T\times W`$ and $`R\ge1`$. By Lemma 2 the word $`t'_{[-R,R]}`$ occurs in $`t`$ at all positions of a residue class modulo a power of $`2`$. By Lemma 3 the word $`w'_{[-R,R]}`$ occurs in $`w`$ at all positions of a residue class modulo an odd number. By the Chinese remainder theorem the two classes have a common element $`n`$. Then $`\sigma^{n+R}(t,w)`$ agrees with $`(t',w')`$ on $`[-R,R]`$. So every orbit in $`T\times W`$ is dense.

**The points $`x_i`$.** For $`i\ne o`$ consider $`\Phi(t^o,w^i)`$. At $`n\ne0`$ its value is $`g(\theta_n,w^i_n)`$, and at $`n=0`$ it is $`g(o,i)=i`$. So this point does not depend on $`o`$, and we call it $`x_i`$:

```math
x_i=\Phi(t^o,w^i)\qquad\text{for every }o\ne i .
```

Since $`(x_i)_0=i`$, the points $`x_i`$, $`i\in\mathbb Z/k`$, are distinct.

**Part 1 of the theorem.** Fix $`o`$ and $`R\ge1`$, and let $`U_i=\{x\in X:x_{[-R,R]}=(x_i)_{[-R,R]}\}`$ for $`i\ne o`$. Choose $`n`$ with $`a_n\ge R`$ and $`\ell_n-a_n>R`$, and let $`D`$ be the set of Lemma 4. Let $`\tau=t^o_{[-R,R]}`$ and let $`M`$ be the number of Lemma 2 for $`\tau`$. Some residue class modulo $`2^M`$ contains, for infinitely many $`N`$, at least the fraction $`2^{-M}`$ of $`D\cap[-a_N,\ell_N-a_N+a_n)`$. Let $`D'`$ be the part of $`D`$ in this class. Then $`D'`$ is infinite. The interval $`[-a_N,\ell_N-a_N+a_n)`$ has at most $`2\ell_N`$ elements, so for infinitely many $`N`$ an interval of $`2\ell_N`$ integers contains at least $`d\cdot2\ell_N`$ elements of $`D'`$, where $`d=2^{-M}/(4\ell_n)`$.

We show that $`D'`$ is an independence set for $`(U_i)_{i\ne o}`$. By Lemma 2 and shift invariance there is $`t\in T`$ such that $`t_{[d-R,d+R]}=\tau`$ for all $`d\in D'`$. Let $`\varphi:D'\to\mathbb Z/k\setminus\{o\}`$ be any map. By Lemma 4 there is $`w\in W`$ with $`w_{[d-a_n,d-a_n+\ell_n)}=\beta_n^{\varphi(d)}`$, and so $`w_{[d-R,d+R]}=w^{\varphi(d)}_{[-R,R]}`$, for all $`d\in D'`$. Then $`x=\Phi(t,w)`$ satisfies

```math
x_{[d-R,d+R]}=\Phi(t^o,w^{\varphi(d)})_{[-R,R]}=(x_{\varphi(d)})_{[-R,R]},\qquad\text{that is, }\sigma^dx\in U_{\varphi(d)},
```

for all $`d\in D'`$. So $`D'`$ is an infinite independence set, and by Lemma 1 the tuple $`(U_i)_{i\neq o}`$ has positive independence density. Every neighbourhood of $`x_i`$ contains a set $`U_i`$ for some $`R`$, and one $`R`$ serves all $`i`$. Hence $`(x_i)_{i\ne o}`$ is an IT-tuple and an IE-tuple.

**Part 2 of the theorem.** Let $`N\subset\mathbb Z`$ have $`m`$ elements. For fixed $`t\in T`$ each coordinate $`\Phi(t,w)_n=g(t_n,w_n)`$ with $`n\in N`$ takes at most $`k-1`$ values, because it is never $`t_n`$, and the possible values depend only on $`t|_N`$. By Lemma 2 the restrictions $`x|_N`$, $`x\in X`$, take at most $`km^2(k-1)^m`$ values. If $`N`$ is an independence set for $`([i])_{i\in\mathbb Z/k}`$, then all $`k^m`$ maps $`N\to\mathbb Z/k`$ are such restrictions, so

```math
\Bigl(\frac{k}{k-1}\Bigr)^m\le km^2 .
```

This fails for all large $`m`$. So the independence sets for $`([i])_{i\in\mathbb Z/k}`$ have bounded size. Since $`[i]`$ is a neighbourhood of $`x_i`$, the tuple $`(x_i)_{i\in\mathbb Z/k}`$ is not an IN-tuple. ∎

For $`k=3`$ the inequality fails for every $`m\ge17`$, so no independence set for $`([0],[1],[2])`$ has more than $`16`$ elements.
