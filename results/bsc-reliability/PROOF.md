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
\frac{\epsilon}{2}\,2^{-K\sqrt n} S(C)\le P\le S(C)/2,
```

where $\epsilon>0$ and $K$ depend only on $p,\eta$. There is no linearity or rate hypothesis.

**Theorem 2.** For $`0\lt R\le R_c`$, put $`M_n=\lceil 2^{nR}\rceil`$. Minimize $P$ and $S$ separately over codes of size $M_n$ to obtain $`P_n^*`$ and $`S_n^*`$. Then

```math
\limsup_{n\to\infty}\frac{-\log P_n^*}{n}
=\limsup_{n\to\infty}\frac{-\log S_n^*}{n},
```

and the same identity holds with both limsups replaced by liminfs. For a channel of crossover $q$, let $`U_n^*`$ minimize the probability that the output itself is a different codeword (pure error detection). Its two exponents equal the corresponding decoding exponents at $p$ **plus** $`\log(1+z)`$.

Thus optimizing the pair bound is exponentially exact throughout the subcritical regime. Evaluating that optimum at all low rates remains open.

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

## 2. A pair and an output

Let $W_x(y)$ be the channel probability of $y$ given $x$, and $g(y)$ the decoder. The usual upper bound follows by summing over outputs. Each likelihood except the largest is bounded by its geometric mean with the largest, and $`\sum_y\sqrt{W_x(y)W_{x'}(y)}=z^{d(x,x')}`$.

For the lower bound, define a probability law $Q$ on ordered **distinct** words $X,X'$ and an output $Y$ by

```math
Q(x,x',y)=\frac{\sqrt{W_x(y)W_{x'}(y)}}{M S(C)}\qquad(x\ne x').
```

Given the pair, the bits of $Y$ are independent. On agreeing coordinates they follow the original channel, and on differing coordinates they are fair. Let $`\alpha=Q(g(Y)=X)`$. We will show that small $\alpha$ forces the actual maximum error to be large.

For fixed $y$, normalize the weights $`\sqrt{W_x(y)}`$ over the code to probabilities $u_x$, and write $`m=\max_x u_x`$. The pair given $y$ consists of independent draws from $u$ conditioned to differ. Hence

```math
Q(X=g(y)\mid Y=y)=\frac{m(1-m)}{1-\sum_x u_x^2}
\ge \frac{m}{1+m}\ge m/2. \tag{2}
```

Conditional on $X,Y$, draw $X''$ independently with the same law as $X'$. At fixed $y$, the law of $`(X',X'')`$ differs from $`u\otimes u`$ in total variation by at most $2m$. Indeed, given $X=x$, each draw omits $x$, at cost $u_x$ in total variation. The law of $`(X,X')`$ given $y$ differs from $`u\otimes u`$ by $`\sum_x u_x^2\le m`$. Applying these bounds to $d/n$ and averaging (2) yields

```math
\mathbb E_Q d(X',X'')\ge \mathbb E_Q d(X,X')-6n\alpha. \tag{3}
```

This comparison includes highly uneven likelihoods and arbitrary ties.

## 3. Revealing the output in order

For bit $i$, define three conditional probabilities under $Q$ of the same event $`X'_i\ne X_i`$. Denote them by $v_i$ given $`(X,Y_{\lt i})`$, by $w_i$ given $`(X,Y_{\le i})`$, and by $`u_i^*`$ given $`(X,Y)`$. Put $r_i=p+cv_i$. The conditional probability of $`Y_i\ne X_i`$ before revealing bit $i$ is $r_i$. Bayes' rule gives $`w_i=v_i/(2r_i)`$ on a flip and $`w_i=v_i/(2(1-r_i))`$ otherwise. Consequently

```math
\mathbb E_Q[w_i^2\mid X,Y_{\lt i}]=\frac{v_i^2}{4r_i(1-r_i)}.
```

Conditional Jensen gives $`\mathbb E_Q w_i^2\le\mathbb E_Q (u_i^*)^2`$. Since $X',X''$ are conditionally independent given $X,Y$, the probability that their bits differ given this information is $`2u_i^*(1-u_i^*)`$. Thus (3) implies

```math
\begin{aligned}
\sum_i\mathbb E_Q B(v_i)
&\le \sum_i\mathbb E_Q[(u_i^*)^2-u_i^*/2] \\[3pt]
&=\tfrac12\mathbb E_Q[d(X,X')-d(X',X'')]\le 3n\alpha.
\end{aligned}
```

Compare $`Q_{X,Y}`$ to the law $Q_X W$ that keeps the same first-word marginal but uses the true channel. The chain rule for relative entropy and (1) give

```math
D(Q_{X,Y}\Vert Q_X W)=\sum_i\mathbb E_Q D(r_i\Vert p)
\le n E_c+3n\lambda\alpha.
```

Under $Q_X W$ the error probability is at most $P_m$, even if $Q_X$ is very far from uniform. Data processing to the error event bounds this divergence below by $`(1-\alpha)\log(1/P_m)-1`$. Under the hypothesis of Theorem 1, for $n\ge2/\eta$ this gives

```math
\alpha\ge\epsilon:=\frac{\eta}{2(E_c+\eta+3\lambda)}.
```

## 4. Returning to ordinary decoding

Given the pair under $Q$, the log likelihood ratio $`\log(W_X(Y)/W_{X'}(Y))`$ is a sum of $d(X,X')$ independent fair signs times $L$. Its variance is at most $nL^2$. With $`K=L/\sqrt\epsilon`$, the event that the decoder chooses $X$ and this ratio in log units is at most $`2K\sqrt n`$ has probability at least $\epsilon/2$ by Chebyshev's inequality. On that event

```math
\sqrt{W_x(y)W_{x'}(y)}\le 2^{K\sqrt n} W_{x'}(y).
```

For each $y$ only $x=g(y)$ contributes, and each $x'\ne x$ incurs an error. Summing gives $`\epsilon/2\le 2^{K\sqrt n} P/S(C)`$, proving Theorem 1.

## 5. Optimization at exact rate

Taking more than $M_n$ words cannot improve the optimum average error. Retain the $M_n$ smallest conditional errors and keep the old decoding decisions where possible. The restricted ML rule can attain at least this average success. A duplicate word, if allowed, can be replaced by an unused word without decreasing the sum of maximum likelihoods.

For a uniformly random subset of size $M_n$ of the cube, each other word given the first is uniform among all words other than the first. Thus

```math
P_n^*\le S_n^*/2,\qquad
S_n^*\le (M_n-1)\frac{(1+z)^n-1}{2^n-1}
\le 2^{-n(a-R)+O(1)}.
```

Suppose first $R\lt R_c$, so $a-R>E_c$. In an optimal ML code at length $n$ retain at least half the words with conditional error at most $`2P_n^*`$. Resolve ML ties consistently with the old decisions whenever they survive. The new maximum error is at most $`2P_n^*`$. Apply Theorem 1 with $`\eta=(R_c-R)/2`$ for all large $n$. The retained code has energy at most $`2^{O(\sqrt n)}P_n^*`$.

Fix an integer $k$ with $`2^{-kR}\lt 1/4`$. Delete the first $k$ coordinates. Before removing duplicates the ordered energy, still counting distinct indices, increases by at most a factor $`z^{-k}`$. It is exponentially small. A group of $l$ identical punctured words contributes $l(l-1)$ to the unnormalized sum, so discarding all but one from each group removes an exponentially small fraction. Renormalization costs a factor $1+o(1)$. For large $n$ there are at least $M_{n-k}$ survivors. Uniform subsampling to that size cannot increase the expected energy per word. Therefore

```math
S_{n-k}^*\le 2^{O(\sqrt n)} P_n^*.
```

The fixed shift preserves each limit convention, and both exponent sequences are bounded (even one distinct pair gives a lower bound exponential in $-n$). Together with the opposite inequality at length $n$ this proves the asserted identities for $R\lt R_c$.

At $R=R_c$, take any fixed $t\lt s\lt 1/2$ and condition the noise on weight $`\lfloor ns\rfloor`$. At most $2^n$ of the $`M_n\binom n{\lfloor ns\rfloor}`$ equally likely input and noise pairs can decode correctly. Their fraction tends to zero. The shell has probability $`2^{-n(D(s\Vert p)+o(1))}`$ by the binomial formula and Stirling's estimate. Let $s$ decrease to $t$. This caps the error exponent at $E_c$, and the random subset and pair bounds squeeze both exponents to $E_c$.

Finally the probability of receiving a particular other word under crossover $q$ equals $`(1-q)^n z^{d(x,x')}`$. Summation gives $`U_n^*=(1+z)^{-n}S_n^*`$, proving the detection statement.
