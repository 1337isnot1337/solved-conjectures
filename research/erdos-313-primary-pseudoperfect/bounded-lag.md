# A bounded number of recent prime factors can remain exceptional forever

Fix a reduced arithmetic progression and a lower bound. The final section gives the range $1<\alpha<17/12$ by excluding at most one candidate at each step. First, for every real $1<\alpha<42/37$, there is an increasing sequence of primes $p_i$ in that progression, above the lower bound, with the properties below. Put $D_k=\prod_{i\le k}p_i$ and $A(D)=D(1-\sum_{p\mid D}1/p)$.

* The prime reciprocals sum to one, and no finite subset solves Erdős problem 313.
* The sequence satisfies $\log p_{k+1}/\log p_k\to\alpha$ and $A(D_k)/D_k=D_k^{-(\alpha-1)+o(1)}$ at every sufficiently late prefix.
* For an integer $L$ depending only on $\alpha$, every sufficiently late prefix satisfies $A(D_k)\equiv1\pmod{D_{k-L}}$. The only possible exceptional primes are among the last $L$ factors, even as the total number of prime factors grows without bound.

This construction keeps the congruences almost complete at every step while keeping consecutive primes increasingly far apart. The earlier construction achieved one exceptional prime at selected stopping points. [Earlier one-exception result](infinite-support.md)

## Uniform availability of the next prime

Write $\theta=2-\alpha$, so $32/37<\theta<1$. There are constants $\delta>0$ and $x_0$ depending only on $\theta$ such that for $x\ge x_0$, $Q\le x^\delta$, and every reduced class modulo $Q$, there is a prime $v$ in that class with

```math
 x+x^\theta \lt v\le x+2x^\theta .
```

Here are the details of the uniformity. Apply Thorner and Zaman's Theorem 1.1 at $u=x+2x^\theta$ with $h=x^\theta$. Their exponent is at most $32/37$ even with an exceptional real zero. Their (1.2) with exponent $1/2$ and (1.7) give $\lambda\gg Q^{-1/2}$, where $\lambda=1$ without such a zero. Thus $\lambda h/\varphi(Q)\gg x^{\theta-3\delta/2}$. First fix $0<\epsilon<(\theta-32/37)/3$, then take $\delta$ sufficiently small so that the theorem's lower bound $u^{32/37+\epsilon}$ holds. In its relative error the denominator of the exponent is at most $\delta\log x+o(\log x)$, since all the displayed terms other than $\log Q$ are $o(\log x)$ at this $h$. Decrease $\delta$ further in terms of the theorem's constants for this $\epsilon$ to make the relative error less than $1/2$ for large $x$. The main term is positive. For $Q=1$ the fixed class modulo 2 suffices. [Thorner–Zaman, Theorem 1.1 and (1.2), (1.7)](https://arxiv.org/pdf/2108.10878#page=2)

## Initialization and successive repairs

Write the chosen class as $c\pmod m$. Start with a prime $s>2$ of this class above the lower bound. In the reduced simultaneous class $v\equiv1\pmod s$, $v\equiv c\pmod m$, inspect the primes in increasing order beyond $s$ and an arbitrarily large threshold. Append them in order until just before the first one that would make the remaining deficit nonpositive. Such a prime exists by divergence of the reciprocal sum in a reduced class. The resulting finite product $D$ has $x=D/A(D)$ at least as large as the rejected prime, and exceeding the last prime used. Throughout initialization the residual stays $-1\pmod s$, by the update $A(Dv)=vA(D)-D$. Thus no initial prefix has residual one. Choose the threshold large enough for the uniform interval result, $m\le x^\delta$, and for the elementary growth estimates below.

At a subsequent product $D_k$ put $x_k=D_k/A(D_k)$ and let $j\le k$ be the largest nonnegative index with $mD_j\le x_k^\delta$, taking $D_0=1$. Prescribe the next prime by

```math
 v\equiv A(D_k)^{-1}\pmod{D_j},\qquad v\equiv c\pmod m.
```

The inverse exists since $A(D_k)\equiv-D_k/p\pmod p$ for every $p\mid D_k$, and all the selected primes are coprime to $m$. The uniform interval result gives $v$ in these classes just above $x_k+x_k^\theta$. The residual at the new prefix is one modulo $D_j$ and is $A(D_k)(v-x_k)>1$ as an integer. Its reciprocal normalized deficit satisfies

```math
 x_{k+1}=\frac{x_kv}{v-x_k},\qquad
 \log x_{k+1}=\alpha\log x_k+O(1),\qquad
 \log p_{k+1}=\log x_k+o(1).
```

In particular $x_{k+1}>v$ and $x_k$ tends to infinity, so the sequence continues in strictly increasing order. The reciprocal sum tends to one. If a finite subset with product $N$ were exact, the omitted reciprocals would sum to $1/N$. Every omitted prime would then exceed $N$, since infinitely many positive terms are omitted. The subset would be a prefix, all of which have residual different from one.

## How long a factor remains uncorrected

Set $t_k=\log x_k$. Summing $t_{i+1}-t_i=(\alpha-1)t_i+O(1)$ shows

```math
 \log D_k=\frac{t_k}{\alpha-1}+O(k).
```

The initial finite segment affects only the constant. Since $t_k$ grows geometrically, $k=o(t_k)$, which proves both claimed growth laws. For each fixed nonnegative $r$,

```math
 \frac{\log(mD_{k-r})}{t_k}\longrightarrow
       \frac{\alpha^{-r}}{\alpha-1}.
```

Choose $r$ with the limit strictly below $\delta$. The chosen modulus therefore contains $D_{k-r}$ at every sufficiently late step, and the update gives the asserted congruence with $L=r+1$. In particular, for each individual prime, its required congruence holds at every sufficiently late prefix.

The last exception cannot be removed by this argument. In fact, for any sequence with reciprocal sum one and these prime growth laws, $1-\sum_{i\le k}1/p_i=(1+o(1))/p_{k+1}<1/p_k$ eventually. The tail estimate follows from $p_{i+1}/p_i\to\infty$. More generally put $E=D_k/\gcd(D_k,A(D_k)-1)$, the product of the exceptional primes. If $A(D_k)>1$, its congruence modulo $D_k/E$ gives $A(D_k)\ge1+D_k/E$, so $E>x_k$. Since $x_k>p_k$ eventually, at least two of our last $L$ primes must be exceptional. Forcing at most one exception of any size along infinitely many such prefixes would prove the original infinitude assertion. [Full question](https://www.erdosproblems.com/313)

## Avoiding exceptional characters as the support grows

In fact the same conclusions hold for every $1<\alpha<17/12$. There are continuum many such supports in the prescribed progression. The extra ingredient is to preserve a condition on the full product while choosing each new prime. It excludes at most one otherwise admissible choice at each step.

Call $W\ge3$ good if every nonprincipal primitive real Dirichlet character of conductor dividing $W$ has no real zero in $(1-c_0/\log W,1)$. Fix an absolute $c_0>0$ less than one quarter of the Landau–Page constant. For all sufficiently large $x$, among the primes $v\in(x+x^\theta,x+2x^\theta]$ coprime to $W$, at most one introduces a primitive character of conductor dividing $Wv$ but not dividing $W$ that violates the condition for $Wv$. Indeed put $U=2Wx$. Since $Wx<Wv\le U$ and $\log U/\log(Wv)<2$, the Landau–Page theorem allows at most one offending primitive conductor $b\le U$ over this whole interval. If $b$ does not divide $W$, the integer $b/\gcd(b,W)>1$ must divide $v$, which specifies at most one prime. A character already satisfying the condition at $W$ satisfies it at $Wv$ since the forbidden interval shrinks. [Ford–Green–Konyagin–Maynard–Tao, Lemma 7.1](https://www.ams.org/journals/jams/2018-31-01/S0894-0347-2017-00876-2/S0894-0347-2017-00876-2.pdf#page=32)

Let $B$ be $m$ times the product at the end of initialization. At each subsequent step exclude the one possible newly offending prime. Induction shows that for all subsequent full moduli $W=mD_k$, any violating character must already have conductor dividing $B$. There are only finitely many such characters and their real zeros stay a positive distance below one by nonvanishing at one. Thus every sufficiently late **full** modulus is good. This argument controls a chosen sequence of moduli and assumes no uniform zero-free assertion for general moduli.

For $\theta=2-\alpha>7/12$, Thorner and Zaman's Remark 1.3 permits $\lambda=1$ and exponent $7/12$ at a good modulus. Its zero-free hypothesis holds with the same absolute constant $c_0$ on this family. Choose $\epsilon,\delta>0$ as in the first interval argument with $7/12$ in place of $32/37$ and $\delta<\theta-7/12-2\epsilon$. Uniformly for good $Q\le x^\delta$, their weighted prime count is $\gg x^{\theta-\delta}$. Dividing by $\log(2x)$ leaves more than two candidates after the one-prime exclusion for all sufficiently large $x$. The same holds for the single fixed modulus $m$ by their Remark 1.2 and §1.2, with the starting threshold allowed to depend on $m$. [Thorner–Zaman, Remarks 1.2 and 1.3](https://arxiv.org/pdf/2108.10878#page=2)

Use the largest $j\le k$ with $mD_j\le x_k^\delta$ and $mD_j$ good, or just the fixed class modulo $m$ if none is available. Apply the one-prime exclusion using the **full** $W=mD_k$ even at steps when the congruence is prescribed only modulo a smaller product. Thus the existence of sufficiently many choices at this step depends only on the current repairing modulus, and produces the good full moduli needed later. The growth argument above then guarantees $j\ge k-r$ eventually, since $mD_{k-r}$ is both small enough and good. It gives all three conclusions with $L$ depending only on $\alpha$. At every step one can retain two different prime choices. The resulting infinite binary tree gives continuum many distinct increasing prime sequences. Each still has at least two exceptional primes at every sufficiently late prefix.
