# Erdős #954 (Rosen's sequence): partial results

**Status: PARTIAL.** This file does not settle #954. It proves:

1. a window inequality, which gives $`A(x)\asymp\sqrt x`$ and $`R(x)\le 9x+O(\sqrt x)`$;
2. that the weak question $`R(x)\le(1+o(1))x`$ is equivalent to $`a_n\sim\frac{\pi}{8}n^2`$ and to $`a_{n+1}/a_n\to1`$;
3. a second-order Laplace criterion. Any bound $`R(x)=x+O(x^{\theta})`$ with $`\theta<\frac12`$ (so the conjectured $`x^{1/4+o(1)}`$ in particular) forces the constant term of the Laplace transform of the sequence to be exactly $`-\frac{\sqrt2}{4}`$.

The computed data put that constant term far from $`-\frac{\sqrt2}{4}`$, and moving away. This is strong evidence that the answer is **no**, but it is not a proof (see the last section).

## Setting and notation

Let $`a_0=0`$ and $`a_1=1`$. For $`k\ge1`$, $`a_{k+1}`$ is the least $`n`$ such that

```math
R_k(n):=\#\{(i,j):0\le i\le j\le k,\ j\ge1,\ a_i+a_j\le n\}\lt n .
```

Write $`A(x)=\#\{k\ge1:a_k\le x\}`$ and $`R(x)=\#\{(i,j):0\le i\le j,\ j\ge1,\ a_i+a_j\le x\}`$. Let $`B(x)=R(x)-A(x)`$ count the pairs with $`i\ge1`$, and set $`D(x)=R(x)-x`$. Let $`r(x)=R(x)-R(x-1)`$. Write $`F(z)=\sum_{k\ge0}z^{a_k}`$ and $`g(z)=\sum_{x\ge1}D(x)z^x`$.

## 1. Basic structure

**Lemma 1.** For all $`n\ge1`$ and all integers $`x\ge0`$:

- (a) $`a_{n+1}>a_n`$, $`D(x)\ge0`$, and $`D(a_n)=0`$.
- (b) $`r(a_n)=1`$. So $`a_n`$ is not of the form $`a_i+a_j`$ with $`1\le i\le j`$: the set $`\{a_k:k\ge1\}`$ is sum-free. Also $`D(a_n-1)=0`$ and $`a_{n+1}\ge a_n+2`$.
- (c) (Window identity.) If $`1\le p<q`$, the number of pairs $`(i,j)`$, $`0\le i\le j`$, $`j\ge1`$, with $`a_p<a_i+a_j\le a_q`$ is exactly $`a_q-a_p`$.
- (d) (Gap bound.) If $`a_m\le x<a_{m+1}`$, then $`D(x)\le a_{m+1}-1-x`$. Hence $`x\le R(x)\le a_{m+1}-1`$.
- (e) $`B(a_n)=a_n-n`$, and $`a_n\le n(n+1)/2`$.
- (f) For $`|z|<1`$,

```math
F(z)^2+F(z^2)=\frac{2}{1-z}+2(1-z)\,g(z).
```

*Proof.*

(a) By minimality, $`R_k(x)\ge x`$ for every $`x<a_{k+1}`$. For $`x<a_{k+1}`$ the terms $`a_j`$ with $`j>k`$ contribute no pair, so $`R(x)=R_k(x)`$. By integrality and monotonicity, $`R_k(a_{k+1}-1)\ge a_{k+1}-1>R_k(a_{k+1})-1`$, so $`R_k(a_{k+1})=a_{k+1}-1`$. At $`x=a_{k+1}`$ the only new pair is $`(0,k+1)`$, so $`R(a_{k+1})=a_{k+1}`$. Strict growth follows inductively: $`R_k(a_k)=a_k`$, and $`R_k(n)=R_{k-1}(n)\ge n`$ for $`n<a_k`$. Hence every $`n\le a_k`$ satisfies $`R_k(n)\ge n`$, and $`a_{k+1}>a_k`$.

(b) $`r(a_n)=D(a_n)-D(a_n-1)+1\le1`$, and the pair $`(0,n)`$ gives $`r(a_n)\ge1`$. So $`r(a_n)=1`$ and $`D(a_n-1)=0`$. Since $`a_n+1=a_n+a_1`$ is a positive-pair sum, it is not a term.

(c) $`R(a_q)-R(a_p)=a_q-a_p`$ by (a).

(d) $`D(y)-D(y-1)=r(y)-1\ge-1`$ and $`D(a_{m+1}-1)=0`$.

(e) $`B(a_n)=R(a_n)-A(a_n)=a_n-n`$. Pairs involving $`a_n`$ exceed $`a_n`$, so $`B(a_n)\le\binom n2`$.

(f) $`\sum_{0\le i\le j}z^{a_i+a_j}=\frac12(F(z)^2+F(z^2))`$. Removing the pair $`(0,0)`$ gives $`\sum_x r(x)z^x`$. Also $`\sum_x r(x)z^x=(1-z)\sum_x R(x)z^x=\frac{z}{1-z}+(1-z)g(z)`$. $`\square`$

Part (a), part (e) and the bound $`a_{n+1}\ge a_n+2`$ also appear in the July 2026 working report at erdosproblemaday.com/report/954. The rest of Lemma 1 is recorded here for use below.

## 2. Window inequality and a priori bounds

From (e), $`a_n\le n(n+1)/2`$. Hence $`A(t)\ge\max\{n:n(n+1)/2\le t\}`$, which gives

```math
1+A(t)\ \ge\ \sqrt{2t}-\tfrac12\qquad(t\ge0). \tag{2.1}
```

**Lemma 2 (window inequality).** Let $`1\le p<q`$ with $`a_q\le 2a_p`$. Then

```math
\sum_{j=p}^{q-1}\bigl(1+A(a_q-a_j)\bigr)\ \le\ a_q-a_p .
```

*Proof.* The following pairs have sums in $`(a_p,a_q]`$ and are pairwise distinct:

- the $`q-p`$ pairs $`(0,j)`$ with $`p<j\le q`$;
- for each $`p\le j\le q-1`$, the pairs $`(i,j)`$ with $`i\ge1`$ and $`a_i\le a_q-a_j`$.

The second kind are legitimate, i.e. $`i\le j`$, because $`a_i\le a_q-a_j\le 2a_p-a_p\le a_j`$. Apply Lemma 1(c). $`\square`$

**Lemma 3 (local density).** If $`1\le p\le q`$ and $`a_q\le 2a_p`$, then

```math
q-p+1\ \le\ 4\sqrt{a_q-a_p}+4 .
```

*Proof.* Use strong induction on $`\ell=a_q-a_p`$. Put $`n=q-p+1`$.

By Lemma 1(b), $`n\le \ell/2+1`$. This gives the claim whenever $`\ell\le75`$, because $`\ell/2+1\le4\sqrt\ell+4`$ for $`\ell\le75`$.

So let $`\ell\ge76`$, and suppose $`n>4\sqrt\ell+4`$, which forces $`n\ge39`$. Put $`m_2=\lfloor (n-1)/2\rfloor+1\ge n/2`$ and $`c=q-m_2+1`$. Then $`m_1:=c-p+1\ge (n+1)/2`$, and $`p<c<q`$. Set $`\ell_2=a_q-a_c<\ell`$.

The window $`(c,q)`$ satisfies $`a_q\le 2a_c`$, so the induction hypothesis gives

```math
n\le 2m_2\le 8\sqrt{\ell_2}+8. \tag{2.2}
```

Apply Lemma 2 to $`(p,q)`$, keeping only the indices $`j\in[p,c]`$. For these, $`a_q-a_j\ge\ell_2`$. Then (2.1) gives

```math
\tfrac{n+1}{2}\bigl(\sqrt{2\ell_2}-\tfrac12\bigr)\le \ell. \tag{2.3}
```

Since $`n>4\sqrt\ell+4`$, (2.2) gives $`\sqrt{\ell_2}>(\sqrt\ell-1)/2`$. Then $`\sqrt{2\ell_2}-\frac12>(\sqrt\ell-1-\frac{\sqrt2}{2})/\sqrt2>0`$. Substituting into (2.3), with $`t=\sqrt\ell\ge 8.7`$:

```math
4t+5\ <\ n+1\ <\ \frac{2\sqrt2\,t^2}{t-1.7072}.
```

This is equivalent to $`1.1715t^2-1.8288t-8.536<0`$, i.e. $`t<3.6`$. Contradiction. $`\square`$

(On the computed range to $`10^{10}`$, the largest value of $`(n-4)/\sqrt{\ell}`$ over the windows tested is $`0.78`$.)

**Theorem A (a priori bounds).** For all $`x\ge1`$ and $`n\ge1`$:

```math
\sqrt{2x}-\tfrac32< A(x)\le 3\sqrt2\,\sqrt x+4,\qquad \frac{(n-4)_+^2}{18}\le a_n\le\frac{n(n+1)}2,
```

and

```math
x\le R(x)\le 9x+O(\sqrt x).
```

*Proof.* The lower bound for $`A`$ is (2.1). For the upper bound, let $`m=A(x)`$ and $`h=A(a_m/2)<m`$. All $`h(h+1)/2`$ pairs among $`a_1,\dots,a_h`$ have sum $`\le a_m`$, so $`h(h+1)/2\le B(a_m)<a_m`$ and $`h<\sqrt{2a_m}`$. The terms $`a_{h+1},\dots,a_m`$ lie in $`(a_m/2,a_m]`$. By Lemma 3, there are at most $`4\sqrt{a_m/2}+4`$ of them. So $`m<3\sqrt2\sqrt{a_m}+4\le3\sqrt2\sqrt x+4`$.

For $`R`$, Lemma 1(d,e) gives $`R(x)\le a_{m+1}\le (m+1)(m+2)/2`$ with $`m=A(x)`$. $`\square`$

## 3. The weak question is equivalent to $`a_n\sim\frac\pi8 n^2`$

**Theorem B.** The following are equivalent:

- (i) $`R(x)\le(1+o(1))x`$, equivalently $`R(x)\sim x`$;
- (ii) $`a_n\sim\frac{\pi}{8}n^2`$;
- (iii) $`a_{n+1}/a_n\to1`$;
- (iv) $`F(e^{-s})\sim\sqrt{2/s}`$ as $`s\to0^+`$.

*Proof.*

(i)⇒(iv): By the Abelian theorem, $`\sum_x R(x)e^{-sx}\sim s^{-2}`$. Lemma 1(f) gives

```math
\tfrac12\bigl(F(e^{-s})^2+F(e^{-2s})\bigr)-1=(1-e^{-s})\sum_x R(x)e^{-sx}\sim s^{-1}.
```

This forces $`F(e^{-s})=O(s^{-1/2})`$. Hence $`F(e^{-2s})\le F(e^{-s})=o(s^{-1})`$, and $`F(e^{-s})^2\sim 2/s`$.

(iv)⇒(ii): $`F(e^{-s})=\int e^{-sx}\,d\bar A(x)`$ with $`\bar A=A+1`$. Karamata's Tauberian theorem gives $`A(x)\sim\sqrt2\,x^{1/2}/\Gamma(3/2)=\sqrt{8x/\pi}`$. Put $`x=a_n`$.

(ii)⇒(iii): trivial.

(iii)⇒(i): By Lemma 1(d), $`x\le R(x)<a_{m+1}\le(1+o(1))a_m\le(1+o(1))x`$ for $`a_m\le x<a_{m+1}`$. $`\square`$

So the OEIS conjecture $`a(n)\sim\frac\pi8n^2`$ (A390642) is exactly the weak question of Erdős and Rosen, i.e. `erdos_954.variants.upper` in formal-conjectures. Both are equivalent to the statement that the gaps are $`o(x)`$.

## 4. A second-order Laplace criterion

Put $`v(s):=F(e^{-s})-\sqrt{2/s}`$. Equivalently, $`v(s)=1+s\int_0^\infty\bigl(A(x)-\sqrt{8x/\pi}\bigr)e^{-sx}\,dx`$.

**Theorem C.** Suppose $`D(x)=O(x^{\theta})`$ for some $`0\le\theta<\frac12`$, which holds in particular if the answer to #954 is yes. Then

```math
v(s)=-\frac{\sqrt2}{4}+O\bigl(s^{1/2-\theta}\bigr)\qquad(s\to0^+).
```

Consequently, if $`\limsup_{s\to0^+}v(s)>-\sqrt2/4`$, then $`D(x)\ne O(x^\theta)`$ for every $`\theta<\frac12`$, and the answer to #954 is **no**.

The same computation shows that $`v(s)\to-\sqrt2/4`$ is equivalent to the Abel mean $`s\sum_x D(x)e^{-sx}`$ being $`o(s^{-1/2})`$.

*Proof.* Write $`Q(s):=F(e^{-s})^2+F(e^{-2s})-\frac{2}{1-e^{-s}}=2(1-e^{-s})\sum_xD(x)e^{-sx}`$ (Lemma 1(f)). Then $`0\le Q(s)=O(s\cdot s^{-1-\theta})=O(s^{-\theta})`$.

Also $`D=o(x)`$, so Theorem B gives $`F(e^{-s})=\sqrt{2/s}\,(1+\varepsilon(s))`$ with $`\varepsilon\to0`$, and $`F(e^{-2s})=s^{-1/2}(1+\varepsilon(2s))`$. Expanding, with $`\frac{2}{1-e^{-s}}=\frac2s+1+O(s)`$:

```math
\frac2s\bigl(2\varepsilon(s)+\varepsilon(s)^2\bigr)=-s^{-1/2}\bigl(1+\varepsilon(2s)\bigr)+1+O(s^{-\theta}).
```

First, $`\varepsilon(s)=-\frac14 s^{1/2}(1+o(1))`$, using $`\theta<\frac12`$. Feeding this back in, $`\varepsilon(2s)=O(s^{1/2})`$, so $`\varepsilon(s)=-\frac14s^{1/2}+O(s^{1-\theta})`$. Finally, $`v(s)=\sqrt{2/s}\,\varepsilon(s)`$.

For the last remark, $`Q(s)=s^{-1/2}\bigl(1+2\sqrt2\,v(s)\bigr)+v(s)^2+v(2s)-1+O(s)`$, so the forward direction is immediate. Conversely, if $`Q(s)=o(s^{-1/2})`$, then $`F(e^{-s})\sim\sqrt{2/s}`$. Theorem B then gives $`F(e^{-2s})=s^{-1/2}(1+o(1))`$, and the same expansion gives $`v(s)\to-\sqrt2/4`$. $`\square`$

**Numerical values (evidence only).** All omitted terms of $`F(e^{-s})`$ are positive. So the finite term lists give rigorous **lower** bounds for $`v(s)`$ at each fixed $`s`$, conditional only on the correctness of the computed terms. The terms are those of the independently audited list to $`10^{14}`$ (cubres/erdos-954-computations v1.2.0); my own generator reproduces its prefix exactly.

| $`s`$ | $`10^{-6}`$ | $`10^{-8}`$ | $`10^{-10}`$ | $`10^{-12}`$ |
|---|---|---|---|---|
| $`v(s)\ge`$ | $`-0.09`$ | $`0.51`$ | $`3.97`$ | $`25.2`$ |

Theorem C requires $`v(s)\to-0.354`$. Instead, $`v`$ grows roughly like $`s^{-0.4}`$, and the Abel mean of $`D`$ at scale $`X`$ grows like $`X^{0.85\text{–}0.94}`$ (NOTES.md). The conjecture could survive only if the sequence later produced a compensating deficit of terms, larger than $`25`$ in Laplace mean.

## What is not proved

- I do not prove that $`v(s)`$ stays above $`-\sqrt2/4`$ for arbitrarily small $`s`$. That would answer #954 negatively, by Theorem C. Doing so needs a persistence statement for the greedy dynamics, which I could not establish.
- I do not prove $`R(x)\sim x`$. Theorem B reduces it to $`a_{n+1}/a_n\to1`$. One route is the scale-invariant limit problem in NOTES.md, which has not been carried out.

The [complex-arc argument](complex-arcs.md) gives a pointwise counting-error and gap criterion under an assumed error exponent. See also the [December source and reservation check](prior-art-worker84.md).

The [continuation theorem](continuation.md) shows that along any sequence of scales, sublinear surplus on one initial fraction forces sublinear surplus on every fixed multiple of those scales.

The [finite-scale estimate](finite-continuation.md) bounds the surplus and the gaps between $X$ and $2X$ using only the counting error up to $X$.

The [short-difference inequality](short-pairs.md) relates clustering in intervals of width $\sqrt X$ to the mean squared surplus and gives an infinite-scale disproof criterion.

The [phase propagation theorem](phase-bias.md) shows that persistent periodic bias in a prefix forces mean surplus of order the period by twice the end of that prefix. Establishing such bias along unbounded scales remains open.

The [mean square and pointwise estimates](inverse.md) bound the counting error in terms of the pair-count error. The proposed fourth-root estimate would give mean squared counting error $X^{o(1)}$ and gaps at most $a_k^{4/7+o(1)}$.
