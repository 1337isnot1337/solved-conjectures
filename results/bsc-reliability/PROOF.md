# When the pair bound gives the decoding exponent

**Partial theorem for [ProofAtlas 189](https://www.proofatlas.ai/open-problems/#problem-binary-symmetric-channel-low-rate-reliability).** Logarithms are to base two except $\ln$. Write $h$ for binary entropy, $D$ for relative entropy in bits, and $d$ for Hamming distance. For the binary symmetric channel of crossover $`0\lt p\lt 1/2`$, put

```math
\begin{gathered}
z=2\sqrt{p(1-p)},\quad t=\frac{\sqrt p}{\sqrt p+\sqrt{1-p}},
\quad q=\frac{z}{1+z}=2t(1-t), \\[3pt]
a=1-\log(1+z),\quad R_c=1-h(t),\quad E_c=D(t\Vert p)=a-R_c.
\end{gathered}
```

For a binary code $C$ of $M\ge 2$ distinct words of length $n$, let $P$ be the average block error and $P_m$ the largest conditional block error for equiprobable messages under a fixed deterministic maximum-likelihood decoder. Use **ordered** pairs in

```math
S(C)=\frac1M\sum_{x\in C}\sum_{x'\in C\setminus\{x\}} z^{d(x,x')}.
```

**Theorem 1.** Fix $p$ and $\eta>0$. For all sufficiently large $n$, every such code with $`P_m\le 2^{-n(E_c+\eta)}`$ satisfies

```math
c_1 S(C)/\sqrt n\le P\le c_2 S(C)/\sqrt n,
```

where $c_1,c_2>0$ depend only on $p,\eta$. There is no linearity or rate hypothesis.

**Theorem 2.** For $`0\lt R\le R_c`$, put $`M_n=\lceil 2^{nR}\rceil`$. Minimize $P$ and $S$ separately over codes of size $M_n$ to obtain $`P_n^*`$ and $`S_n^*`$. For each fixed $R\lt R_c$, there are constants $c_3,c_4>0$ depending only on $p,R$ such that for all sufficiently large $n$,

```math
c_3 S_n^*/\sqrt n\le P_n^*\le c_4 S_n^*/\sqrt n.
```

Throughout $0\lt R\le R_c$,

```math
\limsup_{n\to\infty}\frac{-\log P_n^*}{n}
=\limsup_{n\to\infty}\frac{-\log S_n^*}{n},
```

and the same identity holds with both limsups replaced by liminfs. For a channel of crossover $q$, let $`U_n^*`$ minimize the probability that the output itself is a different codeword (pure error detection). Its two exponents equal the corresponding decoding exponents at $p$ **plus** $`\log(1+z)`$.

Thus optimizing the pair bound is exponentially exact throughout the subcritical regime. Evaluating that optimum at all low rates remains open.

[Section 6](#6-sharp-order-on-a-subcritical-interval) proves a third unconditional theorem, determining the polynomial factor in the optimal error on an explicit interval. Section 7 gives a separate conditional application.

## 1. A one-bit inequality

Use the constants

```math
c=\tfrac12-p,\qquad L=\log\frac{1-p}{p},\qquad \lambda=\frac{c L(1-q)}{q}.
```

For $`0\le v\le1`$, put $r=p+cv$ and $`B(v)=v^2/(4r(1-r))-v/2`$. We claim

```math
D(r\Vert p)\le E_c+\lambda B(v). \tag{1}
```

Indeed $`p=t^2/(1-q)`$, $`c=(1-2t)/(2(1-q))`$ and $t=p+cq$. Expanding the relative entropy at $t$ gives

```math
D(r\Vert p)=E_c+\tfrac{L}{2}(r-t)+D(r\Vert t).
```

We have $B(q)=0$, $B'(q)=q/(2(1-q))$. The exact remainder is

```math
B(v)-\frac{q}{2(1-q)}(v-q)
=\frac{(r-t)^2}{(1-2t)^2}
\left(\frac{t^2}{r}+\frac{(1-t)^2}{1-r}\right).
```

To verify it, expand $`(r-p)^2/(r(1-r))=p^2/r+(1-p)^2/(1-r)-1`$ around $t$. The parenthesis is at least one by Cauchy–Schwarz. Also

```math
\frac{\lambda}{(1-2t)^2}
=\frac{\log((1-t)/t)}{q(1-2t)}
\ge \frac{1}{t(1-t)\ln 2},
```

using $`\ln((1-t)/t)\ge 2(1-2t)`$. Finally $`D(r\Vert t)\le(r-t)^2/(t(1-t)\ln 2)`$ by $\ln u\le u-1$. Multiplying the remainder identity by $\lambda$ proves (1).

## 2. Why ties suffice

Write $W_x$ for the channel output law given $x$. The usual pair bound $P\le S(C)/2$ follows by summing over outputs. Every likelihood except the largest is at most its geometric mean with the largest, and $`\sum_y\sqrt{W_x(y)W_{x'}(y)}=z^{d(x,x')}`$.

First consider a code all of whose pair distances are even. Allow any deterministic decoder satisfying the maximum error hypothesis. Form a probability law $Q_0$ on ordered **distinct** words $X,X'$ and an output $Y$ by

```math
Q_0(x,x',y)=\frac{\sqrt{W_x(y)W_{x'}(y)}}{M S(C)}\qquad(x\ne x').
```

Given the pair, the bits of $Y$ are independent. On agreeing coordinates they follow the original channel and on differing coordinates they are fair. Condition $Q_0$ on the event $`d(X,Y)=d(X',Y)`$ to get $Q$. For distance $2j$ this event has probability $`4^{-j}\binom{2j}j\ge 1/(2\sqrt j)`$, by induction from $j=1$ using the successive ratio $`(2j+1)/(2j+2)`$. It follows that

```math
T:=\frac1M\sum_{x\ne x'}\sum_{y:\ d(x,y)=d(x',y)}W_x(y)
\ge S(C)/\sqrt{2n},\qquad
D(Q\Vert Q_0)=\log(S(C)/T)\le \tfrac12\log(2n)=:b_n.
```

Given $Y=y$ and the common distance, the pair under $Q$ is uniform over ordered distinct members of the corresponding shell of codewords. Let $k$ be its size and $`\alpha=\mathbb E_Q[1/k]`$. The decoder can choose at most one shell member, so the probability under $Q$ of an error on $X$ is at least $1-\alpha$. Moreover

```math
P\ge T\alpha. \tag{2}
```

Indeed, a shell of size $k\ge 2$ and common likelihood $w$ contributes $k(k-1)w/M$ to $T$ and at least $(k-1)w/M$ to $P$. This counts even ties below the maximum likelihood.

Under $Q$, given $X,Y$, independently resample the second word as $X''$. Both draws are uniform among the other $k-1$ members. Conditional on the shell, $X',X''$ coincide with probability $1/(k-1)$ and the distinct outcomes have equal mass by symmetry. Thus

```math
\mathbb E_Q[d(X,X')-d(X',X'')]
=\mathbb E_Q\frac{d(X,X')}{k-1}\le 2n\alpha. \tag{3}
```

## 3. Revealing the output in order

The tie constraint makes the bits dependent. We will charge its entire cost to $b_n$.

Write $`A_i=\mathbf1\{X'_i\ne X_i\}`$ and $`F_i=\mathbf1\{Y_i\ne X_i\}`$. For history $`H_i=(X,Y_{\lt i})`$, let $`v_i=Q(A_i=1\mid H_i)`$. Compare the actual conditional law $J_i$ of $`(A_i,F_i)`$ given $H_i$ to a law $`\widehat J_i`$ using the same $v_i$ but flipping with probability $p$ on agreement and $1/2$ on disagreement. Put $`r_i=p+cv_i`$, the latter law's flip probability, and write $s_i$ for the actual flip probability. Define

```math
e_i=D(J_i\Vert\widehat J_i),\qquad
\delta_i=\tfrac12\lVert J_i-\widehat J_i\rVert_1.
```

By the chain rule with $X,X'$ revealed first,

```math
\sum_i\mathbb E_Q e_i\le D(Q\Vert Q_0)\le b_n,\qquad
\sum_i\mathbb E_Q\delta_i\le \sqrt{n b_n(\ln 2)/2}=:u_n. \tag{4}
```

For the first inequality, at each history compare the joint laws that both draw $X'$ from its actual conditional distribution and then draw $F_i$ respectively from the actual conditional channel and from the $Q_0$ channel given the pair. Projecting $X'$ to $A_i$ can only reduce divergence. The initial pair divergence is nonnegative. The second estimate follows by Pinsker's inequality in bits and Cauchy–Schwarz.

For a law $J$ of these two bits let $`f(J)=\mathbb E_J[J(A=1\mid F)^2]`$. The contribution of each value of $F$ is $`a_1^2/(a_1+a_0)`$, where $a_j$ are its joint masses with $A=j$, with zero contribution at zero mass. Both partial derivatives have absolute value at most one, so $`|f(J_i)-f(\widehat J_i)|\le 2\delta_i`$ by continuity. Bayes' rule gives

```math
f(\widehat J_i)=\frac{v_i^2}{4r_i(1-r_i)}.
```

Let $`w_i=Q(A_i=1\mid X,Y)`$. Conditional Jensen gives $`\mathbb E_Q f(J_i)\le\mathbb E_Q w_i^2`$. Since $X',X''$ are conditionally independent given $X,Y$, the probability that their bits differ given this information is $`2w_i(1-w_i)`$. By (3) and (4),

```math
\begin{aligned}
\sum_i\mathbb E_Q B(v_i)
&\le \sum_i\mathbb E_Q[w_i^2-w_i/2]+2u_n \\[3pt]
&=\tfrac12\mathbb E_Q[d(X,X')-d(X',X'')]+2u_n\le n\alpha+2u_n.
\end{aligned}
```

## 4. A lower bound for the average reciprocal shell size

Compare $`Q_{X,Y}`$ to the law $Q_X W$ that keeps the same first-word marginal but uses the true channel. Since $`p\le r_i\le 1/2`$ and $`|s_i-r_i|\le\delta_i`$, we have

```math
D(s_i\Vert p)=D(r_i\Vert p)+D(s_i\Vert r_i)
 +(s_i-r_i)\log\frac{r_i(1-p)}{p(1-r_i)}
\le D(r_i\Vert p)+e_i+L\delta_i.
```

Here $`D(s_i\Vert r_i)\le e_i`$ by projection to $F_i$. The chain rule, (1) and the preceding bounds give

```math
D(Q_{X,Y}\Vert Q_X W)=\sum_i\mathbb E_Q D(s_i\Vert p)
\le n E_c+\lambda n\alpha+b_n+(2\lambda+L)u_n.
```

Under $Q_X W$ the error probability is at most $P_m$, even if $Q_X$ is far from uniform. Data processing to the error event bounds this divergence below by $`(1-\alpha)\log(1/P_m)-1`$. As $b_n+u_n=o(n)$, the maximum error hypothesis gives, for all sufficiently large $n$,

```math
\alpha\ge\frac{\eta}{2(E_c+\eta+\lambda)}.
```

Equation (2) now gives the lower bound in Theorem 1 for even distances. For arbitrary codes append one parity bit to every word. This makes all distances even and reduces $S$ by at most a factor $1/z$. Ignore the extra output bit when decoding, so both error probabilities stay unchanged. For large $n$ the extended code satisfies the hypothesis at length $n+1$ with margin $\eta/2$. This proves the general lower bound.

For the upper bound take an ML decoder. Any two words at distance $l$ have sum of conditional errors at least the sum of their pointwise minimum likelihoods, hence at least $p^l$ by considering outputs agreeing with the first word on the differing positions. Thus $`p^l\le 2P_m`$ and all pair distances grow at least linearly in $n$. The chance that the second word is at least as likely as the transmitted first is $`\Pr(\mathrm{Bin}(l,p)\ge l/2)`$. Its tail is at most the first term times $`(1-p)/(1-2p)`$ by the successive ratio bound. That term is $`O(z^l/\sqrt l)`$ by the central binomial coefficient estimate. Summing over competitors and averaging proves Theorem 1.

## 5. Optimization at exact rate

Taking more than $M_n$ words cannot improve the optimum average error. Retain the $M_n$ smallest conditional errors and keep the old decoding decisions where possible. The restricted ML rule can attain at least this average success. A duplicate word, if allowed, can be replaced by an unused word without decreasing the sum of maximum likelihoods.

For a uniformly random subset of size $M_n$ of the cube, each other word given the first is uniform among all words other than the first. Thus

```math
P_n^*\le S_n^*/2,\qquad
S_n^*\le (M_n-1)\frac{(1+z)^n-1}{2^n-1}
\le 2^{-n(a-R)+O(1)}.
```

Suppose first $R\lt R_c$. Write $`\eta=(R_c-R)/2`$, so $`a-R=E_c+2\eta`$. For any set of at most $M_n-1$ existing words, a uniformly chosen unused word adds in expectation at most

```math
B_n:=\frac{M_n(1+z)^n}{2^n-M_n}=O(2^{-n(a-R)})
```

to the **unordered, unnormalized** pair sum. Indeed, the sum of the kernel over the entire cube against one fixed word is $`(1+z)^n`$. We will use this estimate twice.

First take an energy minimizer. Each word's sum of weights to its competitors is at most $B_n$. Otherwise replacing that word by a uniform choice outside the remaining code would improve the objective in expectation. Its conditional ML error is at most its weight sum, by the pairwise geometric-mean bound. Theorem 1 therefore applies with margin $\eta$, giving $`P_n^*\le c_2 S_n^*/\sqrt n`$.

Conversely, in an optimal ML code discard the words with conditional error greater than $`2^{-n(E_c+\eta)}`$. Their fraction $\beta$ is at most $`2^{n(E_c+\eta)}P_n^*=O(2^{-n\eta})`$ by the random subset bound. Resolve ML ties consistently with old decisions whenever they survive. For large $n$ the remaining code $C'$ has at least two words, maximum error at most the threshold and average error at most $`P_n^*/(1-\beta)`$. Hence

```math
(1-\beta) S(C')\le \sqrt n\,P_n^*/c_1.
```

Replace the discarded words successively by uniformly sampled unused words. The conditional expected increment at each insertion is bounded by $B_n$. After restoring the ordered normalization, some completion satisfies

```math
S_n^*\le (1-\beta)S(C')+2\beta B_n
\le \left(\sqrt n/c_1+O(2^{-n\eta})\right)P_n^*.
```

This gives both constant factors at the **same** length and message count. Taking normalized logarithms proves both limit identities below critical.


At $R=R_c$, take any fixed $t\lt s\lt 1/2$ and condition the noise on weight $`\lfloor ns\rfloor`$. At most $2^n$ of the $`M_n\binom n{\lfloor ns\rfloor}`$ equally likely input and noise pairs can decode correctly. Their fraction tends to zero. The shell has probability $`2^{-n(D(s\Vert p)+o(1))}`$ by the binomial formula and Stirling's estimate. Let $s$ decrease to $t$. This caps the error exponent at $E_c$, and the random subset and pair bounds squeeze both exponents to $E_c$.

Finally the probability of receiving a particular other word under crossover $q$ equals $`(1-q)^n z^{d(x,x')}`$. Summation gives $`U_n^*=(1+z)^{-n}S_n^*`$, proving the detection statement.

## 6. Sharp order on a subcritical interval

**Theorem 3.** Let $`\tau=1/2-\sqrt z/(1+z)=1/2-\sqrt{q(1-q)}`$ and $R_1=h(\tau)$. For $`0\lt R\lt1`$ and $`M=\lceil 2^{nR}\rceil`$, use the minima from Theorem 2 with this size and define the energy ratio

```math
B_n(R)=\frac{S_n^*}{M\,2^{-na}}=\frac{U_n^*}{M\,2^{-n}}.
```

For every fixed $`R_1\lt R\lt 1`$, $`1-e^{-\Omega(n)}\le B_n(R)\le 1`$. At $R=R_1$ the liminf of this ratio is at least $1/2$. In particular, whenever $`R_1\le R\lt R_c`$, Theorem 2 gives

```math
P_n^*=\Theta_{p,R}\left(n^{-1/2}2^{-n(a-R)}\right).
```

The interval can be empty. For example, at $p=1/10$ it is nonempty since $z=3/5$, $R_1$ is about $0.118$ and $R_c$ about $0.189$. The exponent on this interval is classical. Here we obtain the order including the power of $n$.

### A lower bound by stopping twice

Use the continuous-time random walk $X_s$ on the binary cube starting at zero, flipping each coordinate independently at rate one. In this section $T=-(\ln z)/2$ and $|u|$ denotes Hamming weight. For a fixed vertex $v$ of weight $j$ let

```math
b_s(j)=\Pr(X_s=v)=
\left(\frac{1-e^{-2s}}2\right)^j
\left(\frac{1+e^{-2s}}2\right)^{n-j}.
```

In particular $`b_T(0)=2^{-na}`$. For $`\chi_v(u)=(-1)^{v\cdot u}`$ the characteristic function is $`F_s(u)=\mathbb E\chi_{X_s}(u)=e^{-2s|u|}`$. Our desired kernel is $F_T$.

Fix an integer $`1\le k\le n/2`$. Write $H$ for the first time the walk has weight $k$, $\mu$ for its law, and $K(u)$ for the average of $\chi_v(u)$ over vertices of weight $k$. By symmetry the hitting vertex is uniform there conditional on the hitting time. Put $`A_s(u)=\mathbb E[\chi_{X_s}(u)\mathbf1_{\{H\gt s\}}]`$. The strong Markov property and multiplication of characters give

```math
F_s=A_s+K\int_0^s F_{s-r}\,d\mu(r).
```

Substitute this identity once in the integral at time $T$. Then

```math
\begin{aligned}
f&=A_T+K\int_0^T A_{T-r}\,d\mu(r),\\[3pt]
F_T-f&=K^2\int_{r+s\le T} F_{T-r-s}\,d\mu(r)\,d\mu(s)\ge 0
\end{aligned}
```

pointwise. The second stop measures displacement **from the first hitting vertex**. The two waiting times are independent copies of $H$. Every character coefficient of $f$ is nonnegative, since products of characters are characters. Its constant coefficient is $`\widehat f(0)=\Pr(X_T=0,H\gt T)`$. The second term of $f$ has zero constant coefficient because the weights $k$ and strictly less than $k$ cannot cancel. Therefore

```math
S(C)\ge\frac1M\sum_{x,x'\in C}f(x+x')-f(0)
\ge M\widehat f(0)-f(0).
```

Addition here is modulo two. The last step drops nonnegative multiples of squared character sums.

Write $`V=\sum_{j=0}^{k-1}\binom nj`$. The first term of $f(0)$ is at most $Vb_T(0)$. The hitting density at time $s$ is at most $`n\binom n{k-1}b_s(k-1)`$ by counting all jumps from weight $k-1$ to weight $k$. Since $b_s$ is decreasing in its weight argument,

```math
b_s(k-1)A_{T-s}(0)
\le\sum_{j=0}^{k-1}\binom nj b_s(j)b_{T-s}(j)
\le b_T(0).
```

The last bound uses convolution at the origin. Thus for every code,

```math
\frac{S(C)}{M b_T(0)}
\ge \Pr\left(\max_{0\le s\le T}|X_s|\lt k\,\middle|\,X_T=0\right)
-\frac{(1+nT)V}{M}. \tag{5}
```

### Maximum weight under the return condition

Condition on $X_T=0$. The coordinates are still independent as processes. At each time $s$ the weight $W_s=|X_s|$ has binomial law with parameter

```math
m(s)=\frac{(1-e^{-2s})(1-e^{-2(T-s)})}{2(1+e^{-2T})}.
```

The unique maximum of $m$ occurs at $s_0=T/2$ and equals $\tau$. Under the conditioning, a zero bit flips at rate $\tanh(T-s)$ and a one bit flips at rate $\coth(T-s)$ for $s\lt T$. These follow by multiplying the original rate by the ratio of the two return probabilities after and before a jump.

For $R\gt R_1$ choose $`\tau\lt\kappa\lt 1/2`$ with $h(\kappa)\lt R$ and take $`k=\lfloor n\kappa\rfloor`$. The probability of reaching $k$ is bounded by the expected number of upward crossings, at most $`nT\Pr(\mathrm{Bin}(n,\tau)\ge k-1)`$ since the upward rate is at most $n$. This is exponentially small by the binomial tail bound. The volume term in (5) is also exponentially small by $`V\le 2^{nh(k/n)}`$. The random subset estimate in Section 5 gives $B_n(R)\le1$.

For $R=R_1$ take $`k=\lfloor n\tau-n^{1/3}\rfloor`$. The volume term still tends to zero because $h'(\tau)>0$. We show that under the conditioning

```math
\frac{\max_s W_s-n\tau}{\sqrt n}
\ \longrightarrow\ \mathcal N(0,\tau(1-\tau))
\quad\text{in distribution}.
```

Here are details for passing from the midpoint to the maximum. On $`[0,3T/4]`$, the two rates per bit are bounded. Subtract the mean from the weight and divide by $\sqrt n$ to get $Z_s$. The compensated jump process gives

```math
Z_s=N_s-\int_0^s(\tanh(T-r)+\coth(T-r))Z_r\,dr.
```

Indeed the drift of the unscaled weight is $`(n-W_s)\tanh(T-s)-W_s\coth(T-s)`$, and the mean satisfies the averaged drift equation. The martingale $N$ starts at zero and has expected squared increments at most $C|s-r|$ since the squared jump size is $1/n$ and the total rate at most $Cn$. Doob's squared maximal inequality followed by Gronwall's inequality gives $`\mathbb E\sup_s |Z_s|^2=O(1)`$ on this interval. Time reversal of the conditioned walk preserves its law by symmetry of transition probabilities, so this bound holds on the entire interval. On $`[s_0-\delta,s_0+\delta]`$ for $`0\lt\delta\lt T/4`$, applying the same maximal inequality to increments from the left endpoint and bounding the drift integral by $`O(\delta)\sup_s|Z_s|`$ gives

```math
\mathbb E\sup_{|s-s_0|\le\delta}|Z_s-Z_{s_0}|^2=O(\delta+\delta^2).
```

For fixed $\delta$ the deterministic mean outside that neighborhood is below the maximum by a positive multiple of $n$, so with probability tending to one the maximum lies inside it. There the mean is at most $n\tau$. Letting $\delta$ decrease to zero shows that the maximum exceeds $W_{s_0}$ by $`o_{\Pr}(\sqrt n)`$. The binomial central limit theorem at $s_0$ proves the assertion. The probability in (5) consequently tends to $1/2$, as required.

More generally, for fixed real $b$ and $`R_n=R_1+b/\sqrt n`$, take $`k=\lfloor n\tau+b\sqrt n/h'(\tau)-n^{1/3}\rfloor`$. Concavity of $h$ gives $`nh(k/n)\le nR_n-h'(\tau)n^{1/3}`$, so (5) gives

```math
\liminf_{n\to\infty}B_n(R_n)
\ge\Phi\left(\frac{b}{h'(\tau)\sqrt{\tau(1-\tau)}}\right)
```

with $\Phi$ the standard normal distribution function. This is a one-sided estimate in a shrinking rate interval.


## 7. Conditional consequence for the known linear interval

This section alone uses an external, unverified result. Assume the energy formula in [Agentic Information Theory, 12 December 2026, Claim 2](https://github.com/gokhanmergen/agentic-information-theory/blob/c47d6eab75d1b6cc0be94bf94e6717323bde902e/attempts/bsc-reliability-function/2026-12-12-codex-parallel-r1-b.md). It uses the function $J$ of [Salmon, equation (1.1)](https://arxiv.org/pdf/2610.21263v1), the asymptotic rate of the binary Delsarte linear program for minimum distance. Put

```math
G(x)=1-h(x)-x\log z,\qquad d_R=J^{-1}(R).
```

The assumed result gives $`G(\max\{q,d_R\})-R`$ as the exponent of the minimum of $`\tfrac12\sum_{i>0}A_i z^i`$ over Delsarte-feasible distance distributions of mass $M_n$. Every code supplies such a distribution. Take $A_i$ to be the number of ordered pairs at distance $i$ divided by $M_n$, including $A_0=1$. The degree-$`j`$ Krawtchouk constraint follows by summing the squares of the code's character sums over all $j$-subsets of the coordinates and dividing by $M_n$.

The relaxed minimum is at most $`S_n^*/2`$. By Theorem 2, for every $`0\lt p\lt 1/2`$ and $`0\lt R\le R_c`$ we therefore have the conditional bound

```math
E(R,p)\le G(\max\{q,d_R\})-R.
```

Since $J$ is decreasing and $G(q)=a$, the random subset lower bound in Section 5 matches this throughout $`J(q)\le R\le R_c`$. The limit exists there and equals $a-R$. This implication dispenses with the additional noise condition in Claim 3 of the linked note. It does not assert that the relaxed optimum comes from codes below $J(q)$.

For scale, taking modulus $0.7$ on Salmon's minus branch gives approximately $q=0.311580$, $p=0.054144$, $J(q)=0.226062$ and $R_c=0.292164$. [Burnashev, equations (11)–(15) and (18)](https://arxiv.org/pdf/1603.04564) starts the line at about $0.227709$ here. These rounded values illustrate the comparison only. The three unconditional theorems use neither the linear program nor these numerical estimates.
