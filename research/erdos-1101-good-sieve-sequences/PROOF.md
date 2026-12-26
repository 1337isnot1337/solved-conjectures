# Erdős #1101: any super-polynomial growth admits a good sequence (partial result)

> **Archive update, 26 December 2026.** [Both questions are resolved externally](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-1101-good-sieve-sequences/README.md). Statements about open problems and proof status below describe this earlier investigation. The fixed-tolerance corollary uses the construction for tolerance one when $`\epsilon>1`$.

**Status: PARTIAL.** Q1 of [Erdős #1101](https://www.erdosproblems.com/1101) (is there a good sequence with $`u_n<n^{O(1)}`$?) stays open. Q2 (is there a good sequence with $`u_n\le e^{o(n)}`$?) was answered before this note.

- **Prior work.** Peter Li answered Q2 on 27 Apr 2026, on the [forum thread](https://www.erdosproblems.com/forum/thread/1101) with a [PDF on Google Drive](https://drive.google.com/file/d/1rRfKzo0JMjUYlzgJ0kGvj_HUVXiit9-M/view).
  His good sequence of random primes has $`\log u_n=\sqrt n+O(n^{-1/2})`$.
- **What is new here.** The results below push Li's certificate method down to the polynomial threshold.
  - Theorem 1: any super-polynomial growth allows a good sequence.
  - Theorem 2: polynomial growth allows sequences that are "$`\epsilon`$-good" for any prescribed $`\epsilon`$.
- **Method.** Sections 3 and 4 reuse Li's idea: exclude "certificates" by a first-moment argument plus Borel–Cantelli, then turn a long
  gap into a certificate. Three technical changes are new:
  1. dyadic blocks with random subsets, which needs only the PNT for dyadic intervals and no short intervals;
  2. a subset-inclusion bound;
  3. a "$`\theta`$-trick" in place of Li's saddle point.

## 1. Statements

Let $`u_1<u_2<\cdots`$ be pairwise coprime integers $`>1`$ with $`\sum 1/u_i<\infty`$. Write:

- $`D=\prod_i(1-1/u_i)>0`$;
- $`P_s=u_1\cdots u_s`$;
- $`a_1<a_2<\cdots`$ for the integers divisible by no $`u_i`$;
- $`t_x`$ for the integer with $`P_{t_x}\le x<P_{t_x+1}`$;
- $`G(x)=\max_{a_k<x}(a_{k+1}-a_k)`$.

The sequence is *good* if for every $`\epsilon>0`$ we have $`G(x)<(1+\epsilon)t_xD^{-1}`$ for all large $`x`$.

**Theorem 1.** Let $`\psi:\mathbb N\to\mathbb R`$ satisfy $`\psi(n)\to\infty`$. Then there is a good sequence of primes $`u_1<u_2<\cdots`$ with $`u_n\le n^{\psi(n)}`$ for all sufficiently large $`n`$.

**Theorem 2.** Let $`C>90`$ be real. Then there is a sequence of primes $`u_1<u_2<\cdots`$ with $`n^C\le u_n<4(n+1)^C`$ for all large $`n`$ and

```math
\limsup_{x\to\infty}\frac{G(x)}{t_x D^{-1}}\le 1+\frac{90}{C}.
```

Every such sequence satisfies $`G(x)>(1+o(1))t_xD^{-1}`$ (the easy sieve bound quoted on the problem page). So the sequences in Theorem 2 are within the factor $`1+90/C`$ of good.

**Consequences.**
- Theorem 1 implies the positive answer to Q2: $`\psi(n)=\sqrt n/\log n`$ gives $`u_n\le e^{\sqrt n}`$. (Li's theorem is sharper about the exact growth, $`\log u_n=\sqrt n+O(n^{-1/2})`$.) Theorem 1 also gives quasi-polynomial good sequences, for example $`u_n\le n^{\log\log n}`$.
- If Erdős's expected answer "no" to Q1 is right, then polynomial growth is exactly the threshold.
- Theorem 2 shows that any proof of "no" for Q1 must use the requirement "for every $`\epsilon`$". For each fixed $`\epsilon>0`$ some sequence
  with $`u_n=O(n^{91/\min(\epsilon,1)})`$ satisfies $`G(x)<(1+\epsilon)t_xD^{-1}`$ for all large $`x`$.

## 2. The random block construction

For $`k\ge1`$ let $`\Pi_k`$ be the set of primes in $`[2^k,2^{k+1})`$ and let $`\pi_k=|\Pi_k|`$. By the prime number theorem, $`\pi_k\sim 2^k/(k\log 2)`$.

**Choosing $`k_0`$ and $`\varphi`$.** Fix $`k_0\ge 4`$ so large that $`\pi_k\ge 2^k/k`$ and $`2^{k/2}\le 2^k/k`$ for all $`k\ge k_0`$.
Let $`\varphi:\{k_0,k_0+1,\dots\}\to[2,\infty)`$ satisfy:

- (A1) $`\varphi`$ is nondecreasing;
- (A2) $`\varphi(k)/k`$ is nonincreasing;
- (A3) $`\varphi(k)\le\sqrt k`$.

For instance $`\varphi\equiv C`$ with $`k_0\ge C^2`$.

**Block sizes.** Put $`T(k_0-1)=0`$ and $`T(k)=\lfloor 2^{k/\varphi(k)}\rfloor`$ for $`k\ge k_0`$. By (A2), $`T`$ is nondecreasing. By (A3), $`T(k)\to\infty`$. Put $`m_k=T(k)-T(k-1)\ge0`$.
Then $`m_k\le T(k)\le 2^{k/2}\le\pi_k`$.

**Random choice.** Independently for each $`k\ge k_0`$, let $`U_k`$ be a uniformly random $`m_k`$-element subset of $`\Pi_k`$. Let $`u_1<u_2<\cdots`$ enumerate $`U=\bigcup_k U_k`$.
The blocks occupy disjoint dyadic ranges, so the elements of $`U_k`$ are exactly $`u_i`$ for $`T(k-1)<i\le T(k)`$. Hence $`u_i\in U_{k(i)}`$, where the block index

```math
k(i)=\min\{k\ge k_0:\ T(k)\ge i\}
```

is **deterministic**. Every outcome is a strictly increasing sequence of distinct primes, so the terms are pairwise coprime. Also $`\sum_i 1/u_i\le\sum_k m_k2^{-k}\le\sum_k 2^{-k/2}<\infty`$.

**Facts (deterministic).** Let $`K_0=T(k_0)`$.

- (F1) $`T(k+1)\le 2T(k)+1`$ for $`k\ge k_0`$.
  *Proof.* By (A1) and $`\varphi\ge2`$, $`(k+1)/\varphi(k+1)\le k/\varphi(k)+1/2`$. So $`T(k+1)\le\sqrt2\,2^{k/\varphi(k)}<\sqrt2(T(k)+1)<2T(k)+2`$.
- (F2) $`\gamma_k:=(T(k)+1)2^{-k}`$ is nonincreasing for $`k\ge k_0`$. This follows from (F1).
- (F3) For $`i>K_0`$ we have $`T(k(i))\le 2i-1`$ and $`\sqrt{k(i)-1}<\log_2(i+1)`$.
  *Proof.* $`k(i)>k_0`$ and $`T(k(i)-1)\le i-1`$, so (F1) gives the first claim. For the second, $`2^{(k(i)-1)/\varphi(k(i)-1)}<T(k(i)-1)+1\le i`$, and $`\varphi(k)\le\sqrt k`$.
- (F4) $`i^{\varphi(k(i))}\le u_i`$, and $`u_i<4(i+1)^{\varphi(k(i))}`$ for $`i>K_0`$. Also $`k(i)\log 2\ge\varphi(k(i))\log i`$.
  *Proof.* $`i\le T(k(i))\le 2^{k(i)/\varphi(k(i))}`$ and $`u_i\ge 2^{k(i)}`$. Conversely, $`i>T(k(i)-1)>2^{(k(i)-1)/\varphi(k(i)-1)}-1`$ and $`u_i<2^{k(i)+1}`$.

Since $`u_i<2^{k(i)+1}`$,

```math
\log P_s\le\Lambda(s):=\log 2\sum_{i\le s}(k(i)+1)\qquad\text{for every outcome}.
```

Put $`N_t:=e^{\Lambda(t+1)}\ge P_{t+1}`$.

## 3. Certificate exclusion

A **certificate** at level $`t`$ (for parameters $`C'\in\mathbb Z_{\ge1}`$, $`\eta\in(0,1]`$) consists of:

- integers $`0\le n<N_t`$;
- indices $`K_0<i_1<\cdots<i_M`$, where $`M=\lceil(1+\eta)t\rceil`$;
- positions $`1\le j_1,\dots,j_M\le C't`$, with $`u_{i_r}\mid n+j_r`$ for every $`r`$.

The positions need not be distinct.

**Lemma 3.** Let $`C'\ge1`$ be an integer and $`\eta\in(0,1]`$, and assume $`\liminf_{k\to\infty}\varphi(k)>18/\eta`$. Then almost surely there is no certificate at level $`t`$ for all sufficiently large $`t`$.

*Proof.* Let $`X_t`$ be the number of certificates at level $`t`$. Put $`\theta=\eta/3`$ and

```math
\Lambda'_t=\frac{\Lambda(t+1)}{\log 2}+1,\qquad b_i=\min\{1,\ \Lambda'_t\,\gamma_{k(i)}\}.
```

Note that $`b_i`$ is nonincreasing in $`i`$, by (F2).

*Step 1: one certificate.* Fix $`t`$ large, $`n<N_t`$, positions $`(j_r)`$ and indices $`(i_r)`$. Let $`E`$ be the event $`u_{i_r}\mid n+j_r`$ for all $`r`$.

- For a block $`k`$ let $`R_k=\{r:k(i_r)=k\}`$ and $`s_k=|R_k|`$. On $`E`$, the set $`U_k`$ contains the distinct primes $`u_{i_r}`$ ($`r\in R_k`$), with $`u_{i_r}\mid n+j_r`$.
- Let $`\omega_k(N)`$ be the number of primes of $`\Pi_k`$ dividing $`N`$. A fixed $`s`$-set lies in $`U_k`$ with probability $`(m_k)_s/(\pi_k)_s\le(m_k/\pi_k)^s`$.
- A union bound over the choices of these primes, and independence of the blocks, give

```math
\Pr(E)\le\prod_{k}\prod_{r\in R_k}\omega_k(n+j_r)\frac{m_k}{\pi_k}=\prod_{r=1}^M\omega_{k(i_r)}(n+j_r)\,\frac{m_{k(i_r)}}{\pi_{k(i_r)}} .
```

- The same bound holds for the larger event in which only the $`r`$ in a subset $`R'\subset[M]`$ are required. So each factor may be replaced by $`\min\{1,\cdot\}`$.
- Now $`n+j_r<N_t+C't\le 2N_t`$, and every prime in $`\Pi_k`$ is at least $`2^k`$. Hence $`\omega_k(n+j_r)\le\log(2N_t)/(k\log2)=\Lambda'_t/k`$.
  Also $`m_k/\pi_k\le(T(k)+1)k2^{-k}=k\gamma_k`$. Therefore $`\Pr(E)\le\prod_r b_{i_r}`$.

*Step 2: summing.* There are at most $`N_t+1`$ choices of $`n`$ and at most $`(C't)^M`$ choices of positions. Hence

```math
\mathbb E X_t\le (N_t+1)(C't)^M S_t,\qquad S_t=\sum_{K_0\lt i_1<\cdots\lt i_M}\ \prod_{r=1}^M b_{i_r}.
```

*Step 3: the $`\theta`$-trick.*
- Since $`i_r\ge K_0+r`$ and $`b`$ is nonincreasing, $`b_{i_r}\le b_{K_0+r}`$. So $`\prod_r b_{i_r}\le\prod_r b_{K_0+r}^{1-\theta}\prod_r b_{i_r}^{\theta}`$.
- Summing, and using $`\sum_{i_1<\cdots<i_M}\prod_r x_{i_r}\le\prod_i(1+x_i)\le\exp(\sum_i x_i)`$, gives

```math
\log S_t\le(1-\theta)\sum_{r=1}^M\log b_{K_0+r}+\sum_{i>K_0}b_i^{\theta}.
```

*Step 4: the two sums.*

(i) For $`i>K_0`$, (F3) gives $`\log b_i\le\log\Lambda'_t+\log(T(k(i))+1)-k(i)\log2\le\log\Lambda'_t+\log(2i)-k(i)\log 2`$. Also $`k(K_0+r)\ge k(r)`$. Hence

```math
\sum_{r=1}^M\log b_{K_0+r}\le-\log2\sum_{r=1}^M k(r)+M\log(2(K_0+M))+M\log\Lambda'_t .
```

(ii) Since block $`k>k_0`$ holds $`m_k`$ indices, we have $`\sum_{i>K_0}b_i^\theta\le\Lambda_t'^{\theta}\sum_{k>k_0}m_k\gamma_k^\theta`$. Moreover

```math
m_k\gamma_k^\theta\le(T(k)+1)^{1+\theta}2^{-k\theta}\le 2^{1+\theta}\,2^{-k(\theta-(1+\theta)/\varphi(k))}.
```

For large $`k`$ we have $`\varphi(k)>18/\eta\ge 2(1+\theta)/\theta`$, so the exponent is at most $`-k\theta/2`$. Hence $`A:=\sum_{k>k_0}m_k\gamma_k^\theta<\infty`$, with $`A`$ independent of $`t`$, and $`\sum_{i>K_0}b_i^\theta\le A\Lambda_t'^{\theta}`$.

*Step 5: combining.*
- We have $`\log(N_t+1)\le\Lambda(t+1)+1`$. For $`\eta t\ge1`$ we have $`M\ge t+1`$.
- Also $`k(i)\le k(t+1)`$ for $`i\le t+1`$ and $`k(r)\ge k(t+1)`$ for $`r>t+1`$. So

```math
\sum_{i\le t+1}k(i)-(1-\theta)\sum_{r\le M}k(r)\le k(t+1)\big[\theta(t+1)-(1-\theta)(\eta t-1)\big]\le k(t+1)\Big(1-\frac{\eta t}{3}\Big).
```

Here we used $`\theta-(1-\theta)\eta=-\eta(2-\eta)/3\le-\eta/3`$. Collecting Steps 2–4 (and bounding the factor $`1-\theta`$ on nonnegative terms by $`1`$),

```math
\log\mathbb E X_t\le-\log 2\cdot k(t+1)\Big(\frac{\eta t}{3}-1\Big)+(t+1)\log2+1+M\big[\log(C't)+\log(2(K_0+M))+\log\Lambda'_t\big]+A\Lambda_t'^{\theta}.
```

*Step 6: asymptotics.* Choose $`\delta>0`$ with $`\varphi(k)\ge(1+\delta)18/\eta`$ for all large $`k`$. Since $`k(t+1)\to\infty`$, (F4) gives, for large $`t`$,
$`\log2\cdot k(t+1)\ge\varphi(k(t+1))\log(t+1)\ge(1+\delta)(18/\eta)\log(t+1)`$. So the first term is at most $`-6(1+\delta)t\log t+\log2\cdot k(t+1)=-6(1+\delta)t\log t+O(\log^2t)`$.
For the error terms:
- $`M\le 2t+1`$ (as $`\eta\le1`$);
- by (F3), $`k(t+1)\le\log_2^2(t+2)+1`$;
- hence $`\Lambda'_t\le(t+2)(k(t+1)+1)`$ and $`\log\Lambda'_t\le\log t+O(\log\log t)`$;
- the bracket is at most $`3\log t+O(\log\log t)`$, so $`M[\cdots]\le 6t\log t+O(t\log\log t)`$;
- $`A\Lambda_t'^\theta=O(t^{\theta}\log^{2}t)=o(t)`$, and $`(t+1)\log2+1=O(t)`$.

Therefore $`\log\mathbb EX_t\le-6\delta t\log t+O(t\log\log t)\le-5\delta t\log t`$ for large $`t`$. So $`\sum_t\Pr(X_t>0)\le\sum_t\mathbb EX_t<\infty`$, and Borel–Cantelli gives the claim. $`\square`$

## 4. From a long gap to a certificate (Li's argument)

**Proposition 4.** Fix one outcome of the construction. Let $`\epsilon\in(0,1]`$, let $`C'>2/D`$ be an integer, and let $`\eta\in(0,\epsilon/5)`$. Suppose that for all large $`t`$ there is no certificate at level $`t`$ for $`(C',\eta)`$. Then $`G(x)<(1+\epsilon)t_xD^{-1}`$ for all large $`x`$.

*Proof.* Choose $`K\ge K_0`$ with $`\sigma_K:=\sum_{i>K}1/u_i<\epsilon D/16`$, and put $`D_K=\prod_{i\le K}(1-1/u_i)\ge D`$.

1. **Set-up.** Suppose that $`G(x)\ge(1+\epsilon)t D^{-1}`$ with $`t=t_x`$ and $`x`$ arbitrarily large, so $`t`$ is arbitrarily large. Take $`a_k<x`$ with $`a_{k+1}-a_k\ge(1+\epsilon)tD^{-1}`$ and set $`n=a_k`$.
   Then $`n<x<P_{t+1}\le N_t`$.
2. **The window.** Let $`L=\lfloor(1+\epsilon/2)tD^{-1}\rfloor`$. For large $`t`$ we have $`L\le a_{k+1}-a_k-1`$, so each of $`n+1,\dots,n+L`$ is divisible by some $`u_i`$. Also $`L\le C't`$.
3. **Positions left by the first $`K`$ moduli.** The integers divisible by none of $`u_1,\dots,u_K`$ form a periodic set mod $`u_1\cdots u_K`$ of density $`D_K`$ (CRT).
   So the number $`R`$ of $`j\le L`$ with $`n+j`$ divisible by none of $`u_1,\dots,u_K`$ is $`D_KL+O_K(1)\ge(1+\epsilon/3)t`$ for large $`t`$.
4. **Many covering indices.** Let $`S`$ be the set of $`i>K`$ dividing $`n+j`$ for at least one of these $`j`$. Each $`u_i`$ divides at most $`1+L/u_i`$ of the numbers $`n+1,\dots,n+L`$, which gives the display below.

```math
R\le|S|+L\sigma_K\le|S|+\tfrac32 tD^{-1}\cdot\tfrac{\epsilon D}{16},\qquad\text{hence}\qquad |S|\ge\Big(1+\frac{23\epsilon}{96}\Big)t\ge\lceil(1+\eta)t\rceil=M
```

The last inequality holds for large $`t`$, because $`\eta<\epsilon/5<23\epsilon/96`$.

5. **Contradiction.** Choosing $`M`$ indices of $`S`$ in increasing order, each with a position $`j_r\le L\le C't`$, gives a certificate at level $`t`$ with all indices $`>K\ge K_0`$. That is a contradiction for large $`t`$. $`\square`$

## 5. Proofs of Theorems 1 and 2

**Theorem 2.** Take $`\varphi\equiv C>90`$ and $`k_0\ge C^2`$, so that (A1)–(A3) hold.

1. Lemma 3 applies to every rational $`\eta\in(18/C,1]`$ and every integer $`C'\ge1`$. These are countably many almost-sure events, so some outcome lies in all of them; fix it.
2. For $`\epsilon\in(90/C,1]`$, pick a rational $`\eta\in(18/C,\epsilon/5)`$ and an integer $`C'>2/D`$. Proposition 4 gives $`G(x)<(1+\epsilon)t_xD^{-1}`$ for large $`x`$.
3. The growth bound $`n^C\le u_n<4(n+1)^C`$ for large $`n`$ is (F4). $`\square`$

**Theorem 1.**

1. **Normalising $`\psi`$.** We may assume $`\psi(n)\le\log n`$, since lowering $`\psi`$ strengthens the claim. Let $`\psi^*(n)=\inf_{m\ge n}\psi(m)`$; it is nondecreasing, at most $`\psi`$, and tends to infinity.
2. **The envelope $`h`$.** For $`k\ge4`$ set $`h(k)=\max\{2,\min\{\psi^*(\lfloor 2^{\sqrt k}/4\rfloor)-1,\sqrt k\}\}`$. Then $`h`$ is nondecreasing, $`2\le h(k)\le\sqrt k`$, and $`h\to\infty`$.
3. **Defining $`\varphi`$.** Put $`\varphi(k_0)=h(k_0)`$ and $`\varphi(k)=\min\{h(k),\varphi(k-1)\,k/(k-1)\}`$ for $`k>k_0`$.
   - (A2) and (A3) are immediate.
   - (A1) holds because $`h(k)\ge h(k-1)\ge\varphi(k-1)`$.
   - $`\varphi\ge2`$ by induction.
   - $`\varphi\to\infty`$: if $`\varphi(k)<h(k)`$ for all $`k\ge k_3`$, then $`\varphi(k)=\varphi(k_3)k/k_3`$ for $`k\ge k_3`$, contradicting $`\varphi(k)\le\sqrt k`$. So $`\varphi(k)=h(k)`$ for infinitely many $`k`$, and since $`\varphi`$ is nondecreasing and $`h\to\infty`$, $`\varphi\to\infty`$.
4. **Goodness.** Because $`\varphi\to\infty`$, Lemma 3 applies to every rational $`\eta\in(0,1]`$ and every $`C'`$. Fix an outcome lying in all these countably many almost-sure events. Proposition 4 then gives goodness for every $`\epsilon\in(0,1]`$, hence for every $`\epsilon>0`$.
5. **Growth.**
   - By (F3), $`\sqrt{k(n)}<\log_2(n+1)+1`$, so $`\lfloor2^{\sqrt{k(n)}}/4\rfloor\le n`$.
   - Hence $`\varphi(k(n))\le h(k(n))\le\psi(n)-1`$ once $`\psi(n)\ge3`$.
   - By (F4), $`u_n<4(n+1)^{\psi(n)-1}\le 4e\,n^{\psi(n)-1}\le n^{\psi(n)}`$ for large $`n`$, using $`\psi(n)\le\log n\le n`$. $`\square`$

## 6. Scope and what remains open

- **Probabilistic construction.** As in Li's note, the sequences are random. I did not try to derandomise (for example by conditional expectations), and no explicit closed-form good sequence is claimed.
- **Q1 is untouched.**
  - For $`\varphi\equiv C`$ the method loses $`O(t\log t)`$ in Lemma 3, which is of the same order as the main term $`\asymp Ct\log t`$. That is why only $`1+O(1/C)`$ is obtained.
  - There are three sources of loss: the positions factor $`(C't)^M`$, the factor $`\log N`$ in $`\omega_k(N)`$, and the choice of indices.
  - The first-moment heuristic predicts that for random sequences with $`u_n\approx n^C`$, $`G(x)\approx\frac{C}{C-1}t_xD^{-1}`$. The heuristic counts $`n\le x`$ against $`r!\,e_r(1/u_i)`$, where the factor $`r!`$ comes from matching moduli to positions.
  - If that heuristic is right, such sequences are not good, in line with Erdős's expectation. Compare X. Jiang, arXiv:2609.09221, for $`u_i=p_i^r`$, and G. R. Grimmett, Math. Proc. Cambridge Philos. Soc. 121 (1997).
- **Why "no" for Q1 is hard.** A "no" would in particular show that the prime squares are not good. That means squarefree gaps exceed $`(1+c)\frac{\pi^2}{12}\frac{\log x}{\log\log x}`$ infinitely often.
  - This beats the Chinese-remainder constant $`\pi^2/12`$.
  - By Jiang (2026, §5 and Question 5.3), it is not known even with $`\pi^2/6`$, and no argument that bounds the first solution by the covering modulus can do it.
- **Numerical check.** A sanity check of the explicit inequality chain of Lemma 3 is in `scripts/cert_bound.py`.
  - For $`\varphi\equiv60`$, $`\eta=1/2`$ the bound on $`\log\mathbb EX_t`$ is about $`-35\,t\log t`$ at $`t=3\cdot10^6`$.
  - For $`\varphi\equiv10`$ it is positive, as expected, since the method fails there.
