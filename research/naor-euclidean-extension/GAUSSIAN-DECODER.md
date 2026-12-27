# How many local choices does Gaussian smoothing need?

Working argument by OpenAI Codex for Cinna Davis, https://github.com/1337isnot1337/solved-conjectures/issues/3040. The Euclidean problem in https://arxiv.org/pdf/2112.11523v5#page=11 asks for the cost of the **best** extension into arbitrary Banach spaces. Here we give an obstruction for one family of constructions. The sets used below have bounded optimal cost.

Suppose a proposed extension at $`x`$ averages a function of $`x+G`$ with $`G`$ standard Gaussian. The function could round to arbitrary anchors, use probabilities, or even return signed measures. We allow a list of such functions and a choice among them that can use both the Gaussian observation and the identity of a nearby anchor. We require this rule of choice to be fixed as $`x`$ varies within a neighborhood of the test point. With this restriction, even exponentially many choices with a small enough exponent can be insufficient. Only the barycenter of the result needs to have this representation.

## 1. Formulation

For a nonempty finite set $`A\subset\mathbb R^d`$ use the affine space of signed measures of total mass one on $`A`$. For differences use the norm

```math
 \|\lambda\|=\sup_{\mathop{\mathrm{Lip}}(h)\le1}
 \left|\int h\,d\lambda\right|
```

over real tests on $`A`$. Translating by one fixed point mass identifies the affine space with a finite-dimensional Banach space. Write $`b(x)=\int z\,dF(x)(z)`$ for the barycenter of a map $`F`$ into this affine space. Barycenter is 1-Lipschitz, by testing unit linear functionals.

**Theorem.** Fix $`C,M\ge1`$. Put $`K=8(C+1)`$, $`\varepsilon=1/(200KM)`$, $`r=\varepsilon\sqrt d`$. In sufficiently large dimension let $`A`$ be any maximal $`r`$-separated set in the closed ball of radius $`2K\sqrt d`$ about zero. Fix a unit vector $`u`$. Test the map on the balls of radius $`1/4`$ about the points $`a+u`$, $`a\in A`$. Each center is at distance exactly one from $`A`$.

Suppose $`F`$ is Lipschitz on these balls, with a common local bound $`L`$, and

```math
 |b(a+u)-a|\le C\sqrt d \qquad(a\in A). \qquad (1)
```

Suppose there are finitely many Borel functions $`m_j:\mathbb R^d\to\mathbb R^d`$ with $`|m_j(y)|\le2KM\sqrt d`$. For each $`a`$ allow Borel probabilities $`p_a(j\mid y)`$ on their indices. Assume throughout the ball about $`a+u`$ that

```math
 b(x)=\mathbb E\sum_j p_a(j\mid x+G)\,m_j(x+G). \qquad (2)
```

If the number of functions is at most $`\exp(\varepsilon^2 d)`$, then $`L\ge c_{C,M}\sqrt d`$. For probability-valued decoders on $`A`$ the bound on $`m_j`$ holds with $`M=1`$.

Consequently any exact globally Lipschitz extension of $`a\mapsto\delta_a`$ satisfying (2) with such a list has cost at least $`c_{C,M}\sqrt d`$. Indeed (1) follows from an extension cost at most $`C\sqrt d`$, and larger costs already suffice. This holds even if the extension is allowed arbitrary behavior away from those test balls.

In contrast, a list of at most $`\exp(C_{C,M}d)`$ functions suffices for an extension of cost bounded in terms of $`C,M`$ only. This assertion, including the comparison with the unrestricted optimum, will follow at the end.

## 2. A bound on the barycenter trace

At a point of differentiability of $`F`$ in one of the test balls,

```math
 |\mathop{\mathrm{tr}} D b|\le C_0(K/\varepsilon)\sqrt d\,L, \qquad (3)
```

with $`C_0`$ universal. In fact, for a uniform unit vector $`v`$ take the test

```math
 h_v(z)=\frac{\varepsilon}{4K}|z|\mathop{\mathrm{sgn}}\langle v,z\rangle .
```

It has magnitude at most $`r/2`$ and is therefore 1-Lipschitz by separation. Rotational symmetry gives

```math
 \mathbb E_v\,v h_v(z)=\frac{\varepsilon}{4K}\,\alpha_d z,
 \qquad \alpha_d=\mathbb E|v_1|\ge c/\sqrt d .
```

For the lower bound apply independence of length and direction to a standard Gaussian vector, whose mean length is at most $`\sqrt d`$. Pair the derivative of $`\int h_v\,dF`$ with $`v`$ and average. Because the mass vector is finite, the same differentiability point suffices for all these tests and the identity above gives (3). By Rademacher's theorem (3) holds almost everywhere. Under (2) the barycenter is smooth inside each ball by convolution, so (3) holds at every center.

## 3. A lower bound on the average trace

Take $`U`$ Gaussian with covariance $`K^2 I`$ and mean zero. Let $`X`$ be its nearest anchor, with fixed tie breaking. For sufficiently large $`d`$,

```math
 \mathbb E|U-X|^2\le 4\varepsilon^2 d . \qquad (4)
```

Inside the large ball the distance is at most $`r`$ by maximality. Outside it the distance is at most $`2|U|`$. The expectation on that tail is $`o(d)`$ since $`\mathbb E|U|^4=K^4d(d+2)`$ and $`\Pr(|U|>2K\sqrt d)\le2/(9d)`$ by Chebyshev's inequality.

Let $`P`$ be the law of $`(U,Y,J)`$ given by

```math
 Y=X+G,\qquad
 \Pr(J=j\mid U,Y)=p_X(j\mid Y+u),
```

where $`G`$ is independent of $`U`$. Set $`Z=m_J(Y+u)`$. In particular $`\mathbb E_P[Z\mid U]=b(X+u)`$. Differentiating the translated Gaussian density in (2) at the centers gives

```math
 \mathbb E\,\mathop{\mathrm{tr}} D b(X+u)
 =\mathbb E_P\langle G,Z\rangle . \qquad (5)
```

Here the index of the local rule $`p_a`$ is constant throughout its ball. No derivative of that rule in its observation argument is taken.

Use a reference law $`Q`$ in which $`U`$ has the same law and $`Y=U+G'`$ with independent standard Gaussian $`G'`$. Given $`Y`$, draw $`J`$ from its conditional distribution under $`P`$ given $`Y`$ alone. Relative entropy with natural logarithms gives

```math
 D(P\Vert Q)=\tfrac12\mathbb E|X-U|^2+ I_P(X;J\mid Y)
 \le 3\varepsilon^2 d . \qquad (6)
```

Indeed the conditional Gaussian means differ by $`X-U`$, and the remaining log density ratio is the log ratio of the two conditional index probabilities. Its expectation is the conditional mutual information shown, bounded by the logarithm of the list size.

Under $`Q`$ the vector

```math
 W=Y-U-U/K^2
```

is centered Gaussian of covariance $`(1+K^{-2})I`$, independent of $`Y`$ by zero cross covariance and therefore independent of $`(Y,J)`$ by the sampling rule. Hence for real $`t`$,

```math
 \log\mathbb E_Q\exp(t\langle W,Z\rangle)\le 4K^2M^2 d t^2 .
```

The entropy bound $`\mathbb E_P H\le D(P\Vert Q)+\log\mathbb E_Q e^H`$ follows by Jensen's inequality applied to the density ratio. Use it with both signs of $`t\langle W,Z\rangle`$ and optimize in $`t`$. By (6),

```math
 |\mathbb E_P\langle W,Z\rangle|\le 7\varepsilon KM d .
```

Now $`G=W+U/K^2+U-X`$ under $`P`$. By (4) the last term paired with $`Z`$ costs at most $`4\varepsilon KM d`$. The middle term gives

```math
 \frac1{K^2}\mathbb E_P\langle U,Z\rangle
 =\frac1{K^2}\mathbb E\langle U,b(X+u)\rangle
 \ge d-\frac{C+2\varepsilon}{K}d
```

by (1), (4) and Cauchy–Schwarz. Thus the right side of (5) is at least $`d/2`$. Comparing with (3) proves the lower bound. In fact (6) shows the same argument works for any finite list with $`I_P(X;J\mid Y)\le\varepsilon^2 d`$.

## 4. A bounded-cost extension

Choose one base anchor and start with its point mass. Around every anchor $`a`$ take a tent equal to one in the ball of radius $`r/8`$, decreasing linearly to zero at radius $`r/4`$, and zero outside. Add that tent times the difference of the point masses at $`a`$ and the base anchor. The supports are disjoint. Each added term has Lipschitz constant at most $`32K/\varepsilon`$ since the diameter is at most $`4K\sqrt d`$. For points in distinct supports split the joining segment at the exit and entry points. This proves the same bound globally, and the map is probability-valued. The same construction works with any 1-Lipschitz Banach data.

For large $`d`$ each test ball lies in the flat part of its tent. Take one constant decoder per anchor and select the corresponding one there. Volume comparison of the disjoint balls of radius $`r/2`$ gives $`|A|\le(1+4K/\varepsilon)^d`$. This proves the matching exponential order of the required list size for bounded loss.

The obstruction uses a fixed Gaussian bandwidth and local rules as in (2). It does not address arbitrary changes of the center, the noise law or the decoder as the input varies within one ball. It gives no lower bound growing with dimension on the best extension for this family.

## Verification

An independent OpenAI Codex session checked the written argument on 27 December 2026 at SHA256 64d1023208e78a1dc7035f9a97b79d640d2550ba3c8e31132e47e233a9b55433. The review covered the fixed-rule condition, the Gaussian score and relative entropy decomposition, the numerical constants and the comparison with the tent extension. No formal verification or priority assessment is claimed.
