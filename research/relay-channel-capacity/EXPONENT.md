# Exponential converse for finite relay channels

## Statement

Consider any finite channel $`K(y,z\mid x,a)`$. A uniform message $`M`$ selects a codeword $`X^n`$. The relay chooses $`A_i`$ from $`Z^{i-1}`$, the channel draws $`(Y_i,Z_i)`$ from the indicated row independently of the past, and the destination decodes from $`Y^n`$. Allow arbitrary dependence of the relay observation on the relay input. This is the strictly causal model of [ProofAtlas 129](https://www.proofatlas.ai/open-problems/#problem-capacity-of-the-general-discrete-memoryless-relay-channel).

We also treat the primitive version with a constant $`A`$ and an extra index $`J=f(Z^n)`$ of at most $`nR`$ bits delivered to the destination. Take $`J`$ constant and $`R=0`$ for the general channel without this extra pipe. Write $`r=n^{-1}\log_2|\mathcal M|`$ for the communication rate. All entropies below are in bits.

For a joint law $`Q`$ of $`(X,A,Y,Z,U)`$, define

```math
\begin{aligned}
D_K &= D(Q_{YZ\mid XA}\Vert K\mid Q_{XA}),
\\ L &= I(U;Y\mid X,A,Z),
\\ F &= I(X;Y,Z\mid A)-I(U;Y\mid A,Z)-I(X;Z\mid A,Y,U),
\\ B &= I(X,A;Y)-I(U;Z\mid X,A,Y).
\end{aligned}
```

The divergence averages over the input pair. In the optimization the channel law and auxiliary Markov condition can both be violated at a cost.

**Theorem.** The average probability of correct decoding satisfies

```math
P_{\mathrm c}\le 2^{-n E_K(r,R)},\qquad
E_K(r,R)=\min_Q \big[D_K+\max\{L,r-F,r-R-B\}\big]. \tag{1}
```

One may take $`|\mathcal U|\le|\mathcal X||\mathcal A||\mathcal Y||\mathcal Z|+3`$. In particular, the exponent bound is strictly positive exactly when

```math
r>\max_{Q:\,D_K=L=0}\min\{F,B+R\}. \tag{2}
```

For the general channel the threshold on the right is the auxiliary bound of [El Gamal, Gohari and Nair, Remark 4, using (5) and (6)](https://arxiv.org/pdf/2101.11139). Indeed the constraints impose the specified channel and $`U\to(X,A,Z)\to Y`$, under which $`F=I(X;Y,U\mid A)-I(U;X\mid A,Z)`$. Their auxiliary is called $`V`$. In the primitive case the threshold is the two-inequality version of their Proposition 1. The result here bounds success at every block length, even when the rate is below the cut-set upper bound but above (2). Whether the threshold is achievable in general remains open.

## Proof

It suffices to consider deterministic codes by fixing any randomization for at least average success. Assume positive success probability. Condition the whole experiment on successful decoding, writing $`\widetilde P`$ for the conditioned law. In this proof all entropies are under that law or its single-coordinate marginal. Set $`e=-n^{-1}\log_2 P_{\mathrm c}`$. The log density ratio of the conditioned experiment to the original is constant $`ne`$ on the success event. The original joint probability of a consistent message and transcript is $`2^{-nr}\prod_i K(y_i,z_i\mid x_i,a_i)`$. Consequently

```math
ne=nr-H(M)-H(Y^n,Z^n\mid M)+n\big[H(Y,Z\mid X,A)+D_K\big]. \tag{3}
```

Here use a uniform independent time $`I`$, select $`(X,A,Y,Z)=(X_I,A_I,Y_I,Z_I)`$, and set $`U=(I,J,Z^{I-1},Y_{I+1}^n)`$. In particular $`A`$ is a function of $`U`$. We have used no conditional independence under $`\widetilde P`$.

First expand $`H(Y^n,Z^n\mid M)`$ by taking all relay symbols in order, then all direct symbols in reverse order. Conditioning reduces entropy, giving

```math
H(Y^n,Z^n\mid M)\le
n\big[H(Z\mid X,A)+H(Y\mid X,A,Z,U)\big].
```

Indeed $`(M,Z^{i-1})`$ specifies both inputs at time $`i`$, while $`(M,Z^n,Y_{i+1}^n)`$ also specifies $`J`$. As $`H(M)\le nr`$, (3) yields $`e\ge D_K+L`$.

Second, $`M`$ is a function of $`(Y^n,J)`$ under the conditioned law. Since $`J`$ is a function of the relay transcript,

```math
\begin{aligned}
H(M)+H(Y^n,Z^n\mid M)
&=H(Y^n,J)+H(Z^n\mid M,Y^n,J)
\\ &\le H(Y^n,J)+nH(Z\mid X,A,Y,U).
\end{aligned}
```

The last step expands the remaining relay symbols in order. We can bound $`H(Y^n,J)`$ by $`n[H(Y)+R]`$. Substitution in (3) gives $`e\ge D_K+r-R-B`$.

Alternatively use $`H(Y^n,J)=H(Z^n)+H(Y^n\mid J)-H(Z^n\mid J)`$. The first term is at most $`nH(Z\mid A)`$ by strict causality. In the difference telescope the entropies of $`(Z^i,Y_{i+1}^n)`$ given $`J`$. This gives

```math
H(Y^n,J)\le n\big[H(Z\mid A)+H(Y\mid U,A)-H(Z\mid U,A)\big].
```

Using

```math
F=H(Z\mid A)+H(Y\mid U,A)-H(Z\mid U,A)
+H(Z\mid X,A,Y,U)-H(Y,Z\mid X,A)
```

in (3) now yields $`e\ge D_K+r-F`$. This last identity holds for arbitrary joint laws by the entropy chain rule. All three bounds hold for the same law, proving (1).

To bound auxiliary size, preserve the marginal on $`(X,A,Y,Z)`$ and three averages over $`U`$ giving

```math
H(Y\mid X,A,Z,U),\quad H(Z\mid X,A,Y,U),\quad
H(Y\mid A,U)-H(Z\mid A,U).
```

The displayed entropy formulas show these suffice. Carathéodory's theorem gives the asserted bound. Restrict to the closed face with no mass on impossible channel transitions. On this compact set the objective is continuous. It vanishes precisely if some feasible law has $`D_K=L=0`$, $`r\le F`$ and $`r\le B+R`$, proving (2). For rational channels this finite minimum admits certified approximation, for instance by rational grids on that face and uniform continuity of finite entropy. The cross-entropy cost is linear with computable coefficients on the allowed entries.

## Consequence for the slope theorem

For the [primitive model](PROOF.md), the strict linear upper bounds there also hold as **exponential** converses. To verify this, take any law in (2). Write $`K(y,z\mid x)=W(y\mid x)V(z\mid x)`$. The conditioning variable $`U`$ now satisfies $`U\to (X,Z)\to Y`$. Thus

```math
B=I(X;Y)-I(U;Z\mid X),\qquad
F=B+I(U;Z)-I(U;Y).
```

Use (6) of the slope proof conditional on $`U`$ within each common component. Call its finite comparison constant $`L_0`$, taking the maximum over components. The direct conditional law is induced by the conditional input. By the log-sum inequality the averaged perturbation divergence on the relay side is at most $`I(U;Z\mid X)`$ within the component. Expanding the two divergences against their respective references, dropping the nonnegative unconditional relay divergence and using the row identity gives

```math
I(U;Z)-I(U;Y)\le C-I(X;Y)+L_0 I(U;Z\mid X).
```

For multiple components, the component term cancels in the difference on the left since both outputs reveal it. The average of the direct deficits within components is at most the total deficit by the divergence chain rule, and the component is determined by $`X`$. This gives the same inequality for the full law.

Therefore $`F\le C+(L_0-1)I(U;Z\mid X)`$, whereas $`B+R\le C+R-I(U;Z\mid X)`$. Their convex combination with weights $`1/L_0`$ and $`1-1/L_0`$ is at most $`C+(1-1/L_0)R`$. This bounds the threshold in (2). In the binary weak-relay case every fixed communication rate above $`1-h_2(p_1)+\rho^2 R`$ thus forces exponentially vanishing success.

[Exponential converse with both auxiliaries](TWO-AUXILIARIES.md) · [Sources and author audit](AUDIT.md)
