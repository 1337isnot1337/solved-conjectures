# An exponential converse with both relay auxiliaries

## Result

Consider the [finite strictly causal model](EXPONENT.md) without an extra pipe. The source transmits $`X^n(M)`$, the relay chooses $`A_i=a_i(Z^{i-1})`$, and the channel is $`K(y,z\mid x,a)`$. A uniform message has rate $`r`$ bits per use. The decoder sees $`Y^n`$.

We use [El Gamal, Gohari and Nair, Theorem 1 and Remark 2](https://arxiv.org/pdf/2101.11139). To match their notation here, $`U`$ denotes the auxiliary built from past destination and future relay observations. Their $`V`$ is the single auxiliary called $`U`$ in the [first exponent proof](EXPONENT.md).

Use a law $`P_{XA}K`$ with two auxiliaries satisfying

```math
V\to(X,A,Z)\to Y,\qquad U\to(X,A,Z)\to Y.
```

When there is **no self-interference**, meaning $`K_Z(z\mid x,a)`$ is independent of $`a`$, require the stronger condition $`U\to(X,A)\to(Y,Z)`$. Set

```math
\begin{aligned}
G(U)&=I(X;Y,Z\mid A)-I(U;Y\mid A,Z),
\\ F(V)&=I(X;Y,Z\mid A)-I(V;Y\mid A,Z)-I(X;Z\mid A,Y,V),
\\ B(V)&=I(X,A;Y)-I(V;Z\mid X,A,Y),
\\ d(S)&=I(S;Z)-I(S;Y).
\end{aligned}
```

Define $`T`$ by maximizing $`\min\{G(U),F(V),B(V)\}`$ subject to the stated conditions and

```math
d(U)=d(V,A). \tag{1}
```

The expression without self-interference is their Theorem 1. With self-interference we retain conditional independence of $`U`$ and $`Y`$ given $`(X,A,Z)`$, so the bound is at least as tight as the version dropping the entire Markov constraint on $`U`$ in Remark 2. Only separate marginals with each auxiliary enter. For example, with $`m=|\mathcal X||\mathcal A||\mathcal Y||\mathcal Z|`$, Carathéodory's theorem allows $`m+3`$ values each. For each auxiliary preserve the base marginal and the at most three averages of conditional entropy expressions giving its rate terms and its side of (1). Each retained conditional distribution still respects the required Markov condition. Couple the reduced auxiliaries independently given the base variables. This also gives compactness.

For an alphabet of size $`k`$, let $`f_k(t)`$ be the maximum entropy in bits of a letter with probability at most $`t`$ of being nonzero, after numbering the alphabet starting at zero. For $`k=1`$ it is zero. Otherwise it equals $`h_2(s)+s\log_2(k-1)`$ at $`s=\min(t,1-1/k)`$.

**Theorem.** For any code with success probability $`P_{\mathrm c}>0`$, put $`e=-n^{-1}\log_2 P_{\mathrm c}`$. Then

```math
r\le T+e+
 2 f_{|\mathcal Z|}\big(\sqrt{e\ln(2)/2}\big)
 +f_{|\mathcal Y|}\big(\sqrt{e\ln(2)}\big). \tag{2}
```

Consequently every fixed positive rate gap above $`T`$ forces success to decay exponentially in $`n`$. The same claim holds for randomized codes by fixing randomization for at least average success. The theorem does not assert achievability of $`T`$.

## Restoring the channel after conditioning

Work under the law conditioned on correct decoding. Then $`H(M\mid Y^n)=0`$. Its divergence in bits from the original experiment is $`ne`$. Expand this divergence in the order $`M,Z^n,Y^n`$. In the original law the relay observations use $`K_Z`$ given the current inputs and the direct observations then use independent draws from $`K_{Y\mid XAZ}`$. Thus

```math
ne=nr-H(M)+n b_Z+n b_Y, \tag{3}
```

where $`b_Z,b_Y`$ are the average conditional divergences per coordinate in these two chains.

Construct new observations $`\bar Z^n,\bar Y^n`$ alongside the conditioned ones. Keep the **same actions** $`A_i=a_i(Z^{i-1})`$. A bar denotes a coupled observation, never a change to the message or the actions.

1. Given the message and both relay histories, maximally couple the next conditioned relay observation, with distribution given $`(M,Z^{i-1})`$, to a draw from $`K_Z(\cdot\mid X_i,A_i)`$.
2. Given the message, both complete relay histories and both direct pasts, maximally couple the next conditioned direct observation, with distribution given $`(M,Z^n,Y^{i-1})`$, to a draw from $`K_{Y\mid XAZ}(\cdot\mid X_i,A_i,\bar Z_i)`$.

Each coupling preserves the stated marginal on either side. In particular, conditional on the message and both relay sequences the barred direct observations have the product channel law. For a uniform independent coordinate $`I`$, Pinsker's inequality and Jensen's inequality give

```math
\begin{aligned}
\Pr[Z_I\ne\bar Z_I]&\le\sqrt{b_Z\ln(2)/2},
\\ \Pr[Y_I\ne\bar Y_I]&\le\sqrt{b_Z\ln(2)/2}+\sqrt{b_Y\ln(2)/2}
\le\sqrt{e\ln(2)}.
\end{aligned}
```

Indeed, in the second coupling charge a relay disagreement in full and use the conditional divergence bound on agreements. Define $`E=Z^n-\bar Z^n`$ with subtraction coordinatewise modulo the alphabet size. Subadditivity and concavity bound $`H(E)/n`$ by half the first entropy term in (2). The same argument for the direct difference bounds $`h=H(Y^n\mid\bar Y^n)/n`$ by the second. In particular $`H(M\mid\bar Y^n)\le nh`$.

## The two time directions

Use the single-letter variables $`(X,A,Y,Z)=(X_I,A_I,\bar Y_I,\bar Z_I)`$ in all rate expressions below. They have law $`P_{XA}K`$. Choose

```math
V=(I,E,\bar Z^{I-1},\bar Y_{I+1}^n),\qquad
U=(I,\bar Y^{I-1},\bar Z_{I+1}^n).
```

The first auxiliary displayed determines $`A`$ because the correction string recovers the original relay past. The product law of the barred direct observations given the message and both relay sequences gives both Markov conditions through $`(X,A,Z)`$.

In the absence of self-interference, given the message and the two relay pasts up to time $`i-1`$, the barred relay suffix starting at $`i`$ has product law $`\prod_{j=i}^n K_Z(\cdot\mid X_j)`$ by the first sequential coupling. The conditional law of the barred direct past uses only the message and the two relay pasts. Hence even given $`M,A_i,\bar Y^{i-1},\bar Z_{i+1}^n`$, the law of $`\bar Z_i`$ is $`K_Z(\cdot\mid X_i)`$. This proves the stronger condition for $`U`$. It is important that $`E`$ is absent from $`U`$.

The two telescoping identities for $`(\bar Z^i,\bar Y_{i+1}^n)`$ given $`E`$ and $`(\bar Y^i,\bar Z_{i+1}^n)`$ without conditioning give

```math
\begin{aligned}
n[H(Y\mid V)-H(Z\mid V)]&=H(\bar Y^n\mid E)-H(\bar Z^n\mid E),
\\ n[H(Y\mid U)-H(Z\mid U)]&=H(\bar Y^n)-H(\bar Z^n).
\end{aligned}
```

Write $`c_Z=H(E\mid\bar Z^n)/n`$ and $`c_Y=H(E\mid\bar Y^n)/n`$. As $`V`$ determines $`A`$, subtraction yields

```math
d(V,A)-d(U)=c_Y-c_Z. \tag{4}
```

## Entropy bounds and exact matching

Put $`s=H(M)/n-h`$. The sequential construction implies

```math
H(\bar Y^n,\bar Z^n\mid M)\ge nH(Y,Z\mid X,A).
```

Indeed, expand the barred relay sequence forward, adding the original relay past to the conditioning at each step, then condition the barred direct sequence additionally on the complete original relay sequence. Both conditional laws are the prescribed channels.

Since $`ns\le I(M;\bar Y^n)`$, the joint entropy of both outputs gives one bound on $`s`$. Using $`E`$ to reconstruct the actions gives

```math
\begin{aligned}
H(\bar Y^n,\bar Z^n)&\le H(\bar Z^n,E)+H(\bar Y^n\mid\bar Z^n,E),
\\ H(\bar Z^n,E)&\le nH(Z\mid A)+H(E),
\\ H(\bar Y^n\mid\bar Z^n,E)&\le nH(Y\mid A,Z,U).
\end{aligned}
```

The middle line simply expands $`H(\bar Z^n\mid E)`$ forward, using that the past and $`E`$ give the action. The last line expands in forward order as well. Consequently $`s\le G(U)+H(E)/n`$.

For the other two bounds we use

```math
\begin{aligned}
ns+nH(Y,Z\mid X,A)
&\le H(\bar Y^n)+H(\bar Z^n\mid M,\bar Y^n)
\\ &\le H(\bar Y^n,E)+H(\bar Z^n\mid M,\bar Y^n,E)
\\ &\le H(\bar Y^n,E)+nH(Z\mid X,A,Y,V).
\end{aligned}
```

Taking $`H(\bar Y^n,E)\le n[H(Y)+c_Y]`$ yields $`s\le B(V)+c_Y`$. Another bound follows by the first telescope,

```math
H(\bar Y^n,E)=H(\bar Z^n,E)+n[H(Y\mid V)-H(Z\mid V)].
```

Substitute the earlier bound on $`H(\bar Z^n,E)`$. By the entropy identity for $`F`$ in the [one-auxiliary proof](EXPONENT.md) this gives $`s\le F(V)+H(E)/n`$.

Finally, to impose (1) exactly take

```math
d_*=\max\{d(A),\min\{d(U),d(V,A)\}\}.
```

This lies between $`d(A)`$ and each of the two differences to be matched. Independently for each auxiliary, use a tagged independent coin to retain it or replace it by $`A`$, choosing probabilities to give difference $`d_*`$ by linear interpolation. For $`V`$ keep $`A`$ available throughout. The Markov constraints persist. The new $`G`$ and $`B`$ cannot decrease, since discarding an auxiliary decreases their subtracted terms. To control $`F`$, use the chain rule identity

```math
F(V)=B(V)+d(V,A)-I(A;Z).
```

It loses at most $`|c_Y-c_Z|\le H(E)/n`$ by (4). Thus $`s\le T+2H(E)/n`$. Combining with (3) and the two entropy costs proves (2).

[Sources and author audit](AUDIT.md)
