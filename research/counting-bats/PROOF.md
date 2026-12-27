# Counting walkers from the return times of a recurrent chain: proof

Claude and [Cinna Davis](https://itsdavis.com/) · 27 December 2026

## 1. Setting and results

The return times of a recurrent chain to a state $`o`$ form a renewal set. Let $`f`$ be a probability law on $`\{1,2,\dots\}`$, let $`X_1,X_2,\dots`$ be independent with law $`f`$, and put $`S_0=0`$, $`S_k=X_1+\dots+X_k`$. We call $`\{S_0,S_1,\dots\}`$ the renewal set of $`f`$. Write $`P_{f,N}`$ for the law of the union $`R=R_1\cup\dots\cup R_N`$ of $`N\ge1`$ independent renewal sets of $`f`$. This is the law of the occupied times of $`o`$ when $`N`$ independent walkers with return law $`f`$ start at $`o`$. Every $`f`$ occurs: take a chain that chooses a cycle of length $`n`$ through $`o`$ with probability $`f(n)`$.

The chain is null recurrent when $`\sum nf(n)=\infty`$ and positive recurrent otherwise. The question of Benjamini and Kozma asks for a measurable function $`A`$ of the set $`R`$ with $`A(R)=N`$ almost surely under $`P_{f,N}`$, for all $`N`$ and all $`f`$ at once.

For $`0<q<1`$ and real $`s`$ with $`|s|<1`$ define $`f_{q,s}(n)`$ by

```math
\sum_{n\ge1}f_{q,s}(n)z^n=\frac{(1-q+s(1+q))\,z-2s\,z^2}{1-q(1-s)z-sz^2}. \tag{1}
```

It satisfies $`f_{q,s}(1)=1-q+s(1+q)`$, $`f_{q,s}(2)=q(1-s)f_{q,s}(1)-2s`$ and

```math
f_{q,s}(n)=q(1-s)f_{q,s}(n-1)+sf_{q,s}(n-2)\qquad(n\ge3). \tag{2}
```

**Lemma 1.** All values $`f_{q,s}(n)`$ are nonnegative if and only if

```math
s\ge0\ \text{ and }\ 2s\le q(1-s)\bigl(1-q+s(1+q)\bigr),\qquad\text{or}\qquad s=-c<0\ \text{ and }\ \frac{2\sqrt c}{1+c}\le q\le\frac{1-c}{1+c}. \tag{3}
```

In that case $`f_{q,s}`$ is an aperiodic probability law with mean $`1/(1-q)`$, its renewal sequence is $`u_n=1-q+(1+q)s^n`$ for $`n\ge1`$, and $`f_{q,s}(n)>0`$ for all $`n\ge3`$. It is geometric exactly when $`s=0`$.

For example $`f_{1/2,1/10}`$ starts with $`13/20,\ 37/400,\ 853/8000`$, and $`u_n=\frac12+\frac32\,10^{-n}`$.

**Theorem 2 (null recurrent chains).** There is a measurable function $`A_0`$ with $`A_0(R)=N`$ almost surely under $`P_{f,N}`$ for every null recurrent $`f`$ and every $`N\ge1`$. The law $`f`$ is also a measurable function of $`R`$.

**Theorem 3 (which pairs are confused).** Let $`f,g`$ be positive recurrent, $`N\ge M\ge1`$ and $`(f,N)\ne(g,M)`$. The laws $`P_{f,N}`$ and $`P_{g,M}`$ are mutually singular except in the following two cases, up to a common rescaling of time $`n\mapsto dn`$.

1. $`f`$ and $`g`$ are geometric, $`f(n)=(1-a)a^{n-1}`$, $`g(n)=(1-b)b^{n-1}`$ with $`0\le a,b<1`$ and $`a^N=b^M`$. Then $`P_{f,N}=P_{g,M}`$.
2. $`N=2M`$, $`f=f_{q,s}`$ with $`s\ne0`$ satisfying (3), and $`g`$ is the return law with renewal sequence $`1-q^2+2q^2s^n+(1-q^2)s^{2n}`$, $`n\ge1`$. Then the union of two independent stationary renewal sets of $`f`$ is a stationary renewal set of $`g`$. The laws $`P_{f,N}`$ and $`P_{g,M}`$ are not mutually singular.

If $`f`$ is null recurrent and $`g`$ is positive recurrent then $`P_{f,N}`$ and $`P_{g,M}`$ are mutually singular.

**Corollary 4 (answer to the question).**

1. No function $`A`$ gives the right number of walkers for every recurrent Markov chain. This already fails for irreducible, aperiodic chains on an infinite state space.
2. One function gives the right number for every null recurrent chain, and for every positive recurrent chain whose return law is not, after division by its period, geometric or some $`f_{q,s}`$.

*Proof of Corollary 4 from Theorems 2 and 3.* For part 1, consider the chain on $`\{0,1,2,\dots\}`$ that moves from $`i`$ to $`0`$ with probability $`p`$ and to $`i+1`$ with probability $`1-p`$. It is irreducible and aperiodic, and the return time to $`0`$ is geometric with success probability $`p`$. By case 1 of Theorem 3, two walkers with $`p=1/2`$ and one walker with $`p=3/4`$ give the same law of $`R`$. (Directly: outside time $`0`$ both are Bernoulli sets of density $`3/4`$.)

For part 2, let $`\mathcal F`$ be the Borel set of positive recurrent laws that remain after the exclusion. (The excluded laws form a countable union, over the period, of injective continuous images of Borel sets of parameters.) The asymptotic density of $`R`$ exists almost surely. It is $`0`$ in the null recurrent case and positive in the positive recurrent case, so the two cases can be told apart. In the first case use $`A_0`$. In the second case Section 3 shows that $`R`$ determines, by one measurable rule, the period $`d`$ and the function $`\Phi=\varphi^N`$ on finite sets of integers, where $`\varphi`$ is the avoidance function of the rescaled law. By Theorem 3 the Borel map $`(f,N)\mapsto(d,\Phi)`$ is injective on $`\mathcal F\times\{1,2,\dots\}`$. By the Lusin–Souslin theorem its image is Borel and its inverse is Borel. ∎

**Remarks.** (a) Simple random walk on an infinite, locally finite, connected recurrent graph is null recurrent, so Theorem 2 contains the theorem of Benjamini and Kozma. (b) For a reversible chain $`u_n=\int x^n\,d\mu`$ for a probability measure $`\mu`$ on $`[-1,1]`$. In case 2 of Theorem 3 the coefficients of the powers in $`u_n`$, $`n\ge1`$, add up to $`2`$, both for $`f`$ and for $`g`$. This would force $`\mu(\{0\})=-1`$. So neither law in case 2 comes from a reversible chain, and geometric laws (up to period) are the only obstruction for reversible chains.

## 2. Null recurrent chains

Let $`f`$ be null recurrent with renewal sequence $`u_n=P(n\in R_1)`$, $`u_0=1`$. Then $`u_n\to0`$ by the renewal theorem, and $`U(t)=\sum_{n\le t}u_n\to\infty`$ by recurrence. Write $`K_j(t)=|R_j\cap[0,t]|`$ and $`K(t)=|R\cap[0,t]|`$.

### Step 1: the sequence $`u`$ is determined by $`R`$

Let $`s_1<s_2<\cdots`$ be the elements of $`R`$, fix $`n\ge1`$, and put

```math
V_k=\frac1k\bigl|\{i\le k:\ s_i+n\in R\}\bigr|.
```

**Claim.** $`\liminf_kV_k=u_n`$ almost surely.

*Lower bound.* Let $`\mathcal F_t`$ be generated by the sets $`R_j\cap[0,t]`$. The $`s_i`$ are stopping times. At time $`s_i`$ some walker is at $`o`$, so $`P(s_i+n\in R\mid\mathcal F_{s_i})\ge u_n`$. The indicator $`\xi_i`$ of $`s_i+n\in R`$ is measurable with respect to $`\mathcal F_{s_{i+n}}`$, because $`s_{i+n}\ge s_i+n`$. Hence along each residue class of $`i`$ modulo $`n`$ the variables $`\xi_i-P(\xi_i=1\mid\mathcal F_{s_i})`$ are bounded martingale differences, and their averages tend to $`0`$ almost surely. So $`\liminf V_k\ge u_n`$.

*Upper bound.* For one walker the same argument gives, almost surely,
$`|\{r\in R_j\cap[0,t]:r+n\in R_j\}|=(u_n+o(1))K_j(t)`$. If $`r\in R`$ and $`r+n\in R`$, then either one walker visits at both times or two different walkers do. Therefore

```math
K(t)V_{K(t)}\le(u_n+o(1))\bigl(K(t)+E_1(t)\bigr)+E_2(t),
```

where $`E_1(t)=\sum_{i<j}|R_i\cap R_j\cap[0,t]|`$ and $`E_2(t)=\sum_{i\ne j}|\{r\in R_i\cap[0,t]:r+n\in R_j\}|`$. By independence

```math
\mathbb E\bigl(E_1(t)+E_2(t)\bigr)\le N^2\sum_{r\le t}(u_r^2+u_ru_{r+n})=o(U(t)).
```

On the other hand $`\mathbb EK_1(t)=U(t)`$ and $`\mathbb EK_1(t)^2\le2\sum_{r\le r'\le t}u_ru_{r'-r}\le2U(t)^2`$, so $`P(K(t)\ge U(t)/2)\ge1/8`$ by the Paley–Zygmund inequality. By Markov's inequality there are $`\delta_t\to0`$ such that $`E_1(t)+E_2(t)\le\delta_tK(t)`$ with probability at least $`1/8-o(1)`$. Consequently $`\liminf_kV_k\le u_n`$ has probability at least $`1/8`$.

This event is determined by the independent, identically distributed vectors of the $`k`$-th gaps of the $`N`$ walkers, $`k\ge1`$. A finite permutation of these vectors changes $`R`$ in finitely many points only. This does not change $`\liminf_kV_k`$. By the Hewitt–Savage zero–one law the event has probability $`1`$. This proves the claim.

So $`u_n`$, for all $`n`$ simultaneously, is almost surely the value of one fixed measurable function of $`R`$. The relation $`u_n=\sum_{k=1}^nf(k)u_{n-k}`$ then gives $`f`$.

### Step 2: the number of walkers

Put

```math
\Lambda_t=\sum_{r\le t}\frac{u_r}{U(r)},\qquad W_t=\sum_{r\in R,\,r\le t}\frac1{U(r)},\qquad W^j_t=\sum_{r\in R_j,\,r\le t}\frac1{U(r)} .
```

By the Abel–Dini theorem $`\Lambda_t\to\infty`$, since $`U(t)\to\infty`$.

**Claim.** $`W^j_t/\Lambda_t\to1`$ almost surely.

Clearly $`\mathbb EW^j_t=\Lambda_t`$. For the second moment,

```math
\mathbb E(W^j_t)^2\le2\sum_{r\le t}\frac{u_r}{U(r)}\sum_{k=0}^{t-r}\frac{u_k}{U(r+k)} .
```

In the inner sum the terms with $`k\le r`$ contribute at most $`\sum_{k\le r}u_k/U(r)=1`$, and those with $`k>r`$ at most $`\sum_{r<k\le t}u_k/U(k)=\Lambda_t-\Lambda_r`$. With $`\lambda_r=u_r/U(r)`$ we have $`\sum_{r\le t}\lambda_r(\Lambda_t-\Lambda_r)=\sum_{r<k\le t}\lambda_r\lambda_k\le\Lambda_t^2/2`$. Hence $`\mathbb E(W^j_t)^2\le2\Lambda_t+\Lambda_t^2`$ and the variance of $`W^j_t`$ is at most $`2\Lambda_t`$.

As $`\lambda_r\le1`$, there are times $`t_k`$ with $`k^2\le\Lambda_{t_k}\le k^2+1`$. By Chebyshev's inequality and the Borel–Cantelli lemma $`W^j_{t_k}/\Lambda_{t_k}\to1`$ almost surely. Both $`W^j_t`$ and $`\Lambda_t`$ are nondecreasing in $`t`$ and $`\Lambda_{t_{k+1}}/\Lambda_{t_k}\to1`$, so the claim follows.

Finally

```math
0\le\sum_jW^j_t-W_t\le Q_t:=\sum_{i<j}\ \sum_{r\in R_i\cap R_j,\,r\le t}\frac1{U(r)},\qquad\mathbb EQ_t=\binom N2\sum_{r\le t}u_r\frac{u_r}{U(r)}=o(\Lambda_t),
```

because $`u_r\to0`$. So $`Q_t/\Lambda_t\to0`$ in mean, and almost surely along a subsequence of times. Together with the claim this gives

```math
\limsup_{t\to\infty}\frac{W_t}{\Lambda_t}=N\qquad\text{almost surely.}
```

By Step 1 the functions $`U`$ and $`\Lambda`$ are measurable functions of $`R`$. The left side is therefore the required $`A_0(R)`$. This proves Theorem 2. ∎

## 3. Positive recurrent chains: what can be observed

If $`f`$ is null recurrent then $`K(t)/t\to0`$ almost surely, and if $`f`$ is positive recurrent then $`\liminf K(t)/t>0`$. This gives the last statement of Theorem 3.

Let $`f`$ be positive recurrent with period $`d`$. Every gap in the support of $`f`$ occurs in $`R_1`$, so $`d`$ is almost surely the greatest common divisor of the elements of $`R`$. Hence $`P_{f,N}`$ and $`P_{g,M}`$ are mutually singular if the periods differ, and otherwise we may divide by the period. **From now on all laws are aperiodic.**

Let $`m=1/\sum nf(n)`$. Let $`\widetilde R\subset\mathbb Z`$ be the stationary renewal set of $`f`$, and let

```math
\varphi_f(A)=P(\widetilde R\cap A=\emptyset)\qquad(A\subset\mathbb Z\text{ finite})
```

be its avoidance function. The times to the next renewal of $`N`$ independent walkers form an irreducible positive recurrent Markov chain, because each coordinate is irreducible, aperiodic and positive recurrent. By the ergodic theorem for this chain,

```math
\frac1T\bigl|\{0\le t<T:\ (t+A)\cap R=\emptyset\}\bigr|\longrightarrow\varphi_f(A)^N\qquad P_{f,N}\text{-almost surely} \tag{4}
```

for every finite $`A\subset\{0,1,\dots\}`$. So $`\varphi_f^N`$ is a function of $`R`$, and $`P_{f,N}`$, $`P_{g,M}`$ are mutually singular unless

```math
\varphi_f(A)^N=\varphi_g(A)^M\quad\text{for all finite }A. \tag{5}
```

**Notation.** Let $`q=\varphi_f(\{0\})=1-m`$, and for $`n\ge1`$ let $`v_n=\varphi_f(\{0,n\})/q`$ if $`q>0`$. Thus $`v_n=P(n\notin\widetilde R\mid0\notin\widetilde R)`$. By inclusion and exclusion $`qv_n=1-2m+mu_n`$, so $`v_n\to q`$ as $`n\to\infty`$ by the renewal theorem.

**Three points.** For $`i,j\ge1`$

```math
\varphi_f(\{-i,0,j\})=q\,v_{i+j}-\frac{q^2}{1-q}(1-v_i)(1-v_j). \tag{6}
```

Indeed, subtract from $`P(-i,j\notin\widetilde R)=qv_{i+j}`$ the probability that in addition $`0\in\widetilde R`$. By the renewal property the latter is $`P(0\in\widetilde R,-i\notin\widetilde R)\,P(0\in\widetilde R,j\notin\widetilde R)/m`$, and $`P(0\in\widetilde R,\,j\notin\widetilde R)=q-qv_j`$, with the same formula for $`-i`$.

## 4. Proof of Theorem 3: necessity

Assume (5) with $`N\ge M`$ and $`(f,N)\neq(g,M)`$.

If $`q=0`$ then $`f=\delta_1`$, and (5) gives $`g=\delta_1`$. This is case 1 with $`a=b=0`$. If $`N=M`$ then $`\varphi_f=\varphi_g`$, so $`f`$ and $`g`$ have the same $`m`$ and the same renewal sequence, and $`f=g`$, which was excluded. So let

```math
0<q<1,\qquad\lambda=N/M>1,\qquad Q=q^\lambda<q,\qquad p=\frac q{1-q},\qquad P=\frac Q{1-Q}<p .
```

By (5), $`\varphi_g=\varphi_f^\lambda`$. So the quantities $`q`$ and $`v_n`$ for $`g`$ are $`Q`$ and $`v_n^\lambda`$. Apply (6) to $`g`$, insert (6) for $`f`$, and divide by $`Q`$:

```math
\bigl(v_{i+j}-p(1-v_i)(1-v_j)\bigr)^\lambda=v_{i+j}^\lambda-P(1-v_i^\lambda)(1-v_j^\lambda)\qquad(i,j\ge1). \tag{7}
```

The base on the left is $`\varphi_f(\{-i,0,j\})/q\ge0`$.

**All $`v_i<1`$.** If $`v_i=1`$ then $`P(0\in\widetilde R,\,i\notin\widetilde R)=0`$, so $`u_i=1`$ and $`u_{ki}=1`$ for all $`k`$. Then $`m=\lim u_{ki}=1`$, against $`q>0`$.

### 4.1. Either all $`v_n`$ equal $`q`$, or none does

Let $`\delta_n=v_n-q`$. We show

```math
\delta_{i+j}=0\iff\delta_i=0\ \text{ or }\ \delta_j=0 . \tag{8}
```

Suppose $`v_{i+j}=q`$. Put $`w_n=(1-v_n)/(1-q)>0`$ and

```math
\psi(w)=\frac{1-(1-(1-q)w)^\lambda}{1-Q}\qquad(0\le w\le1/(1-q)),\qquad\psi(1)=1 .
```

After division by $`Q`$, (7) reads $`\psi(w_iw_j)=\psi(w_i)\psi(w_j)`$. With $`v=1-(1-q)w`$,

```math
\frac{w\psi'(w)}{\psi(w)}=\frac{\lambda(1-v)v^{\lambda-1}}{1-v^\lambda}=\Bigl(\int_0^1\bigl(1+(v^{-1}-1)x\bigr)^{\lambda-1}dx\Bigr)^{-1}.
```

This is strictly increasing in $`v\in(0,1)`$, hence strictly decreasing in $`w`$. So $`h(t)=\log\psi(e^t)`$ is strictly concave, and $`h(0)=0`$. For such a function $`h(t_1+t_2)=h(t_1)+h(t_2)`$ forces $`t_1=0`$ or $`t_2=0`$: if $`t_1,t_2`$ have the same sign then $`h(t_1)+h(t_2)>h(t_1+t_2)`$, and if they have opposite signs then $`0`$ and $`t_1+t_2`$ lie strictly between them and $`h(t_1)+h(t_2)<h(t_1+t_2)+h(0)`$. Hence $`w_i=1`$ or $`w_j=1`$, that is $`\delta_i\delta_j=0`$.

Conversely let $`v_i=q`$. Then (7) becomes $`V^\lambda-(V-q(1-v_j))^\lambda=Q(1-v_j^\lambda)`$ for $`V=v_{i+j}`$. The left side is strictly increasing in $`V\ge q(1-v_j)`$, because $`\lambda>1`$ and $`v_j<1`$. The value $`V=q`$ is a solution, so $`v_{i+j}=q`$. This proves (8).

If some $`\delta_n`$ vanishes, then (8) and induction on $`n`$ give $`\delta_1=0`$, and (8) with $`i=1`$ gives $`\delta_n=0`$ for all $`n`$. Then $`u_n=m`$ for all $`n\ge1`$, so $`f`$ is geometric with $`a=q`$. The numbers $`v_n^\lambda=Q`$ for $`g`$ are also constant, so $`g`$ is geometric with $`b=Q`$, and $`b^M=q^N=a^N`$. This is case 1.

**From now on $`\delta_n\neq0`$ for all $`n\ge1`$.**

### 4.2. The case $`\lambda=2`$

Here (7) is linear in $`v_{i+j}`$ after cancellation. Dividing by $`p(1-v_i)(1-v_j)>0`$ gives

```math
v_{i+j}=\frac q2\left[\frac{(1-v_i)(1-v_j)}{1-q}+\frac{(1+v_i)(1+v_j)}{1+q}\right].
```

Substitute $`v_n=q+\frac{1-q^2}q\sigma_n`$. Then $`\frac{1-v_n}{1-q}=1-\frac{1+q}q\sigma_n`$ and $`\frac{1+v_n}{1+q}=1+\frac{1-q}q\sigma_n`$, and the formula becomes $`\sigma_{i+j}=\sigma_i\sigma_j`$. So $`\sigma_n=s^n`$ with $`s=\sigma_1`$. Here $`s\ne0`$ since $`\delta_1\ne0`$, and $`|s|<1`$ since $`v_n\to q`$. From $`qv_n=1-2m+mu_n`$ with $`m=1-q`$ we get

```math
u_n=1-q+(1+q)s^n\qquad(n\ge1). \tag{9}
```

By Lemma 1 this means $`f=f_{q,s}`$, and (3) holds because $`f\ge0`$. For $`g`$ we have $`Q=q^2`$ and $`v_n^2`$ in place of $`q`$ and $`v_n`$. Its renewal sequence is $`1+\frac{Q(v_n^2-1)}{1-Q}=1-q^2+2q^2s^n+(1-q^2)s^{2n}`$. This is case 2.

### 4.3. The case $`\lambda\ne2`$ is impossible

Consider the function

```math
G(x,y,V)=V^\lambda-\bigl(V-p(1-x)(1-y)\bigr)^\lambda-P(1-x^\lambda)(1-y^\lambda),
```

which is real analytic for $`x,y\in(0,1)`$ and $`V>p(1-x)(1-y)`$. By (7), $`G(v_i,v_j,v_{i+j})=0`$ whenever $`v_i,v_j>0`$ and the base is positive. For $`y\in(0,1)`$ we have $`G(q,y,q)=0`$. At this point the base is $`qy>0`$, and

```math
\partial_VG=\lambda q^{\lambda-1}(1-y^{\lambda-1})>0,\qquad
\partial_xG=-\lambda q^{\lambda-1}\bigl(p\,y^{\lambda-1}(1-y)-P(1-y^\lambda)\bigr).
```

By the implicit function theorem the solutions near $`(q,y,q)`$ have the form $`V=F(x,y)`$ with $`F(q,y)=q`$ and $`\partial_xF(q,y)=k(y)`$, where

```math
k(y)=\frac{p\,y^{\lambda-1}(1-y)-P(1-y^\lambda)}{1-y^{\lambda-1}} . \tag{10}
```

Let $`i\to\infty`$ with $`j`$ fixed and $`v_j>0`$. Since $`v_i\to q`$ and $`v_{i+j}\to q`$,

```math
\lim_{i\to\infty}\frac{\delta_{i+j}}{\delta_i}=k(v_j). \tag{11}
```

**The numbers $`k(v_j)`$ are powers.** The function $`k`$ is analytic on $`(0,1)`$ with $`k(q)=0`$ and

```math
k'(q)=\frac{q^{\lambda-1}}{1-q^{\lambda-1}}\left(\frac\lambda{1-q^\lambda}-\frac1{1-q}\right)>0,
```

because $`1-q^\lambda<\lambda(1-q)`$. Since $`v_j\to q`$ and $`v_j\ne q`$, there is $`J`$ with $`v_j>0`$ and $`k(v_j)\ne0`$ for $`j\ge J`$. Dividing (11) for $`J+1`$ by (11) for $`J`$ shows that $`s=\lim_i\delta_{i+1}/\delta_i`$ exists and is not $`0`$. So $`k(v_j)=s^j`$ for $`j\ge J`$, and $`|s|<1`$ because $`k(v_j)\to k(q)=0`$.

**An analytic identity.** Let $`\rho`$ be the analytic inverse of $`k`$ near $`0`$, so $`\rho(0)=q`$ and

```math
\rho(\tau)=q+\alpha\tau+\beta\tau^2+\cdots,\qquad\alpha=1/k'(q)\neq0 .
```

For large $`j`$ we have $`v_j=\rho(s^j)`$. The function $`H(\sigma,\tau)=G(\rho(\sigma),\rho(\tau),\rho(\sigma\tau))`$ is analytic near $`(0,0)`$, as the base at $`(q,q,q)`$ is $`q^2>0`$. It vanishes at $`(s^i,s^j)`$ for all large $`i,j`$. For fixed large $`j`$ these zeros accumulate at $`\sigma=0`$, so $`H(\cdot,s^j)=0`$ near $`0`$. For fixed $`\sigma`$ the zeros $`\tau=s^j`$ accumulate at $`0`$, so $`H=0`$ near $`(0,0)`$.

**Second-order terms.** Write $`x=\rho(\sigma)`$, so $`\sigma=k(x)`$, and $`e=p(1-x)`$. We use

```math
\rho(\sigma\tau)=q+\alpha\sigma\tau+\beta\sigma^2\tau^2+\cdots,\qquad
\rho(\sigma\tau)-p(1-x)(1-\rho(\tau))=qx+\alpha(\sigma+e)\tau+\beta(\sigma^2+e)\tau^2+\cdots .
```

The coefficient of $`\tau`$ in $`H=0`$ gives (10) again, in the form

```math
\sigma(1-x^{\lambda-1})=x^{\lambda-1}e-P(1-x^\lambda). \tag{12}
```

The coefficient of $`\tau^2`$, divided by $`\lambda q^{\lambda-2}`$, gives

```math
q\beta\bigl[\sigma^2(1-x^{\lambda-1})-x^{\lambda-1}e+P(1-x^\lambda)\bigr]+\tfrac{(\lambda-1)\alpha^2}2\bigl[\sigma^2-x^{\lambda-2}(\sigma+e)^2+P(1-x^\lambda)\bigr]=0 .
```

By (12) the first bracket is $`(\sigma^2-\sigma)(1-x^{\lambda-1})`$. With $`B=2q\beta/((\lambda-1)\alpha^2)`$ we obtain

```math
B(\sigma^2-\sigma)(1-x^{\lambda-1})+\sigma^2-x^{\lambda-2}(\sigma+e)^2+P(1-x^\lambda)=0,\qquad\sigma=k(x). \tag{13}
```

This holds for $`x`$ near $`q`$. Both sides are analytic in $`x\in(0,1)`$, so it holds for all $`x\in(0,1)`$.

**Let $`x\to0`$.** Then $`e\to p`$, and $`\sigma=k(x)\to-P`$ since $`\lambda>1`$. So $`(\sigma+e)^2\to(p-P)^2>0`$.

*If $`1<\lambda<2`$,* the term $`x^{\lambda-2}(\sigma+e)^2`$ tends to infinity while all other terms in (13) stay bounded. This is a contradiction.

*If $`\lambda>2`$,* the limit of (13) is $`B(P^2+P)+P^2+P=0`$, so $`B=-1`$. Insert $`B=-1`$ in (13) and replace $`\sigma(1-x^{\lambda-1})`$ by means of (12). The result is

```math
\sigma^2x^{\lambda-1}+x^{\lambda-1}e-x^{\lambda-2}(\sigma+e)^2=0,\qquad\text{that is}\qquad x(\sigma^2+e)=(\sigma+e)^2 .
```

For $`x\to0`$ the left side tends to $`0`$ and the right side to $`(p-P)^2>0`$. This is a contradiction.

So (5) implies case 1 or case 2. ∎

## 5. Proof of Lemma 1

Let $`u_0=1`$ and $`u_n=1-q+(1+q)s^n`$ for $`n\ge1`$. Then

```math
\sum_{n\ge0}u_nz^n=1+\frac{(1-q)z}{1-z}+\frac{(1+q)sz}{1-sz}=\frac{1-q(1-s)z-sz^2}{(1-z)(1-sz)} .
```

So the sequence $`f`$ defined by $`1-\sum f(n)z^n=1/\sum u_nz^n`$ is (1), and (2) follows from (1). If $`f\ge0`$, then $`\sum f(n)=1`$ by (1) at $`z=1`$, where the denominator is $`(1-q)(1-s)>0`$. As $`u_n\to1-q>0`$, the law is aperiodic with mean $`1/(1-q)`$. It is geometric exactly when $`u_n`$ is constant for $`n\ge1`$, that is when $`s=0`$. It remains to find when $`f\ge0`$.

*Case $`s\ge0`$.* Here $`f(1)>0`$. If $`f(2)\ge0`$ then (2) gives $`f(n)>0`$ for all $`n\ge3`$. The condition $`f(2)\ge0`$ is the first condition in (3).

*Case $`s=-c<0`$.* The condition $`f(1)\ge0`$ is $`c(1+q)\le1-q`$, which is the upper bound for $`q`$ in (3). By (2), $`(f(n))_{n\ge1}`$ solves the recursion with characteristic equation $`x^2=q(1+c)x-c`$. If $`q(1+c)<2\sqrt c`$, the roots are not real and a nonzero real solution takes negative values. If $`q(1+c)\ge2\sqrt c`$, let $`x_+>0`$ be the larger root. If $`f(1)>0`$ then $`f(2)/f(1)=q(1+c)+2c/f(1)>x_+`$. If $`f(1)=0`$ then $`f(2)=2c>0`$ and $`f(3)/f(2)=q(1+c)\ge x_+`$. From then on the ratios $`r`$ of consecutive terms satisfy $`r\mapsto q(1+c)-c/r`$, which maps $`[x_+,\infty)`$ into itself. So all later terms are positive. ∎

## 6. Proof of Theorem 3: the two cases do occur

**Case 1.** A geometric renewal set with $`f(n)=(1-a)a^{n-1}`$ contains $`0`$, and each $`n\ge1`$ is in it independently with probability $`1-a`$. The union of $`N`$ independent copies contains each $`n\ge1`$ independently with probability $`1-a^N`$. So $`P_{f,N}=P_{g,M}`$ when $`a^N=b^M`$.

**Case 2.** Let $`f=f_{q,s}`$ with (3) and $`s\neq0`$. We first show that the union of two independent stationary renewal sets of $`f`$ is a stationary renewal set. Let

```math
D=\begin{pmatrix}1&0\\0&s\end{pmatrix},\qquad b=\begin{pmatrix}\sqrt{1-q}\\\sqrt{1+q}\end{pmatrix},\qquad B=I-bb^T,\qquad\epsilon=\begin{pmatrix}1\\0\end{pmatrix}.
```

Then $`b^TD^nb=u_n`$ for $`n\ge1`$, $`(\epsilon^Tb)^2=1-q=m`$ and $`D\epsilon=\epsilon`$. For $`A=\{t_0<\dots<t_k\}`$ with gaps $`g_i=t_i-t_{i-1}`$,

```math
\varphi_f(A)=\sum_{S\subset A}(-1)^{|S|}P(S\subset\widetilde R)=\epsilon^TB\,D^{g_1}B\,D^{g_2}B\cdots D^{g_k}B\,\epsilon , \tag{14}
```

since $`P(S\subset\widetilde R)=m\prod u_{\text{gaps of }S}`$ for $`S\ne\emptyset`$. As $`|b|^2=2`$, the matrix $`B`$ is a reflection. Put $`n_1=b/\sqrt2`$ and let $`n_2`$ be a unit vector orthogonal to $`n_1`$. Then $`Bn_1=-n_1`$ and $`Bn_2=n_2`$.

Let $`\mathcal S`$ be the space of symmetric tensors in $`\mathbb R^2\otimes\mathbb R^2`$. It has the orthonormal basis $`n_1\otimes n_1`$, $`n_2\otimes n_2`$, $`(n_1\otimes n_2+n_2\otimes n_1)/\sqrt2`$. On these vectors $`B\otimes B`$ acts as $`1,1,-1`$. With $`b'=n_1\otimes n_2+n_2\otimes n_1`$, $`|b'|^2=2`$, this says

```math
(B\otimes B)|_{\mathcal S}=I-b'b'^T .
```

So $`B\otimes B`$ is again the identity minus a rank-one matrix. Squaring (14) gives (14) with $`\epsilon\otimes\epsilon`$, $`(D\otimes D)|_{\mathcal S}`$, $`b'`$ in place of $`\epsilon`$, $`D`$, $`b`$. Expanding again,

```math
\varphi_f(A)^2=1+\sum_{\emptyset\ne S\subset A}(-1)^{|S|}m'\prod u'_{\text{gaps of }S},\qquad u'_n=b'^T(D\otimes D)^nb',\quad m'=\langle\epsilon\otimes\epsilon,b'\rangle^2 . \tag{15}
```

We may take $`n_1=(\sqrt{(1-q)/2},\sqrt{(1+q)/2})`$ and $`n_2=(\sqrt{(1+q)/2},-\sqrt{(1-q)/2})`$. In the orthonormal basis $`\epsilon_1\otimes\epsilon_1`$, $`(\epsilon_1\otimes\epsilon_2+\epsilon_2\otimes\epsilon_1)/\sqrt2`$, $`\epsilon_2\otimes\epsilon_2`$ of $`\mathcal S`$, on which $`D\otimes D`$ acts as $`1,s,s^2`$, the vector $`b'`$ has the coordinates $`\sqrt{1-q^2}`$, $`\sqrt2\,q`$, $`-\sqrt{1-q^2}`$. Therefore

```math
m'=1-q^2,\qquad u'_n=1-q^2+2q^2s^n+(1-q^2)s^{2n}\quad(n\ge1).
```

The left side of (15) is the avoidance function of the union $`R'`$ of two independent copies of $`\widetilde R`$. Möbius inversion of (15) gives $`P(S\subset R')=m'\prod u'_{\text{gaps of }S}`$ for every nonempty finite $`S`$. This is the characteristic property of a stationary renewal set. Its return law $`g`$ is that of $`R'`$, and its renewal sequence is $`u'`$. So $`\varphi_f^2=\varphi_g`$ and (5) holds with $`N=2M`$.

It remains to pass from the stationary sets to walkers that start at $`o`$ at time $`0`$. Let $`\Pi`$ be the law on subsets of $`\{0,1,\dots\}`$ of the union of $`2M`$ independent copies of $`\widetilde R`$. By (5) it is also the law of the union of $`M`$ independent stationary renewal sets of $`g`$. Let $`E`$ be the event that $`R\cap\{0,1,2\}=\{0\}`$.

**Claim.** $`\Pi(E)>0`$, and both $`P_{f,2M}(\mathcal N)=0`$ and $`P_{g,M}(\mathcal N)=0`$ imply $`\Pi(\mathcal N\cap E)=0`$, for every measurable $`\mathcal N`$.

Let $`h`$ be $`f`$ or $`g`$, and $`L`$ the corresponding number of copies. We have $`h(n)>0`$ for all $`n\ge3`$. For $`f`$ this is Lemma 1. For $`g`$ it holds since with positive probability one copy of $`\widetilde R`$ has consecutive points $`0`$ and $`n`$ and the other one avoids $`\{0,\dots,n\}`$. Clearly $`\Pi(E)>0`$. Take $`L`$ independent stationary renewal sets of $`h`$ on $`\{0,1,\dots\}`$ whose union $`R`$ satisfies $`E`$, and add the point $`0`$ to each of them. This does not change $`R`$. Each new set starts at $`0`$, its next point is at some place $`n\ge3`$, and afterwards it is a renewal process of $`h`$. As $`h(n)>0`$ for $`n\ge3`$, the joint law of the new sets is absolutely continuous with respect to $`L`$ independent renewal sets of $`h`$ started at $`0`$. This proves the claim.

If $`P_{f,2M}`$ and $`P_{g,M}`$ were mutually singular, there would be $`\mathcal N`$ with $`P_{f,2M}(\mathcal N)=0`$ and $`P_{g,M}(\mathcal N^c)=0`$. The claim would give $`\Pi(\mathcal N\cap E)=\Pi(\mathcal N^c\cap E)=0`$, against $`\Pi(E)>0`$. This completes the proof of Theorem 3. ∎

## 7. What is quoted

The renewal theorem, the ergodic theorem for positive recurrent chains, the Hewitt–Savage zero–one law, the Abel–Dini theorem, the Paley–Zygmund inequality and the Lusin–Souslin theorem. Nothing else is used.
