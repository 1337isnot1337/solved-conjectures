# A carry distribution with a sparse Fourier approximation

This part of the [two-factor argument](README.md) proves an entropy estimate by a finite inequality. [The verifier](verify.py) uses Arb interval arithmetic for that inequality. All entropies in a section about base $p$ are measured in units of $\log p$.

## The digit law

Take $p=3$ or $5$. Let $`d=(d_1,\ldots,d_N)`$ be independent uniform target digits, most significant first. Write $`x=(x_1,\ldots,x_N)`$ for a second word. An integer and its padded word will be identified. Define

```math
s_{N+1}=0,\qquad s_i=1_{\{x_i+s_{i+1}>d_i\}}.
```

Thus $s_i$ detects whether the suffix of $x$ starting at $i$ is strictly greater than the corresponding suffix of $d$. Any subsequent digits appended to the two words preserve a strict comparison. Let $`H_d(x)=N^{-1}\sum_i s_i`$.

We choose the digits of $x$ from right to left. If the incoming state is $b$ and the target digit is $d_i$, exactly $`m=p-1-d_i+b`$ digits give state 1. Give those digits total probability $r_m$, and the others $1-r_m$, uniformly within each nonempty class. Denote this probability of digit $x_i$ by $`P_{d_i}(x_i\mid b)`$. Use $r_0=0$, $r_p=1$ and the following exact decimals.

| Base | Interior values of $r$ in order | $\mu$ | Entropy bound $h_p$ |
| --- | --- | --- | --- |
| 3 | 0.7140, 0.8714 | 0.7927 | 0.2988 |
| 5 | 0.2720, 0.5010, 0.6960, 0.8550 | 0.5810 | 0.0324 |

Write $W_d$ for the resulting probability on words. After averaging the current target digit, an incoming probability $v$ of state 1 becomes

```math
\frac{\sum_{j=1}^{p-1}r_j+v}{p}.
```

Its fixed point $`\mu=\sum_{j=1}^{p-1}r_j/(p-1)`$ is in the table. In particular

```math
\mathbb E_d\sum_x W_d(x)H_d(x)=\mu+O(1/N),
\qquad \mu>\frac{\log_2 p}{p-1}. \tag{E1}
```

The strict inequalities also follow by integer exponentiation. For example for $p=3$ compare $2^{15854}$ with $3^{10000}$.

## Fourier entropy

Write $`e(t)=\exp(2\pi i t)`$. The distribution of interest on $`\mathbb Z/p^N\mathbb Z`$ is

```math
Q_d(k)=\left|p^{-N/2}\sum_{x=0}^{p^N-1}\sqrt{W_d(x)}\,e(-kx/p^N)\right|^2.
```

By Parseval this has mass one. We will prove

```math
\mathbb E_d\left[-\sum_k Q_d(k)\log_p Q_d(k)\right]\le h_p N+O(1). \tag{E2}
```

As usual $0\log 0=0$. The square root is important. The later construction approximates an amplitude in mean square and then uses its squared modulus as a density.

### A matrix expression for one digit of the frequency

Use labels $`q_1,\ldots,q_N`$ from $0$ to $p-1$ for the **least significant first** balanced digits of $k$. Thus, writing $`q'_i=q_i-(p-1)/2`$,

```math
k=\sum_{i=1}^N q'_i p^{i-1}\pmod{p^N},
\qquad u_0=0,\qquad u_i=(u_{i-1}+q'_i)/p.
```

All $u_i$ lie in $[-1/2,1/2]$. For a target digit $a$ define the two by two matrix

```math
B_a(v)_{sb}=\sum_{x=0}^{p-1}
1_{\{s=1_{\{x+b>a\}}\}}\sqrt{P_a(x\mid b)/p}\ e(-xv).
```

Here $`s,b\in\{0,1\}`$, the top row indexed by zero. With $\mathbf1$ the all-ones column and $e_b$ a coordinate vector, the amplitude defining $Q_d(k)$ is

```math
\mathbf1^* B_{d_1}(u_1)\cdots B_{d_N}(u_N)e_0.
```

Indeed $u_i$ equals $k/p^i$ modulo one and multiplication enforces the carry recursion.

Let $`M_a(s,b)=\sum_{x:\,1_{\{x+b>a\}}=s}P_a(x\mid b)`$. For any column $w$ and fixed $u$, let $`v_q=(u+q-(p-1)/2)/p`$. Orthogonality of the $p$ roots of unity gives

```math
\sum_q B_a(v_q)\mathop{\mathrm{diag}}(w) B_a(v_q)^*
=\mathop{\mathrm{diag}}(M_aw).
\tag{E3}
```

Only equal digits survive and they give the same row for a given incoming state. Set $`w_*=(1-\mu,\mu)^{\mathsf T}`$ and $`D=\mathop{\mathrm{diag}}(w_*)`$. On Hermitian matrix functions use the positive linear map

```math
(\mathcal L F)(u)=\frac1p\sum_{a,q}B_a(v_q)F(v_q)B_a(v_q)^*.
```

By (E3), $`\mathcal L D=D`$.

### Predicting a frequency digit

The integer tables [for 3](https://github.com/1337isnot1337/solved-conjectures/blob/2a072e9972af/research/erdos-400-factorial-excess/two-factors/code3.txt) and [for 5](code5.txt) specify probability vectors by normalizing each row by its sum. Any positive integer rows giving the inequalities below would suffice. No assumption about optimal prediction is used.

Use $a=b=2$ for $p=3$ and $a=b=1$ for $p=5$ in the rest of this section, now denoting history and lookahead lengths. For a position $j$ with these digits available, the row indices in lexicographic order, with the last varying fastest, are
```math
(d_{j-a},q_{j-a},\ldots,d_{j-1},q_{j-1},d_j,d_{j+1},\ldots,d_{j+b}).
```
The columns are indexed by $q_j$. With $c$ the negative base-$`p`$ logarithm of the normalized entry, the expected cost of predicting $q_j$ is an upper bound on its entropy conditional on the full target word and all preceding labels. This follows from nonnegativity of relative entropy at each conditioning value. The verifier checks $0\le c\lt8$.

For clarity define the local cost matrix $F$ at incoming frequency coordinate $u$ by the following finite sum.

1. Take independent uniform digits $d_{j-a},\ldots,d_{j+b}$. Put $`w=M_{d_{j+1}}\cdots M_{d_{j+b}}w_*`$.
2. For each string of labels $q_{j-a},\ldots,q_j$, start with $u_{j-a-1}=u$ and form $`A=B_{d_{j-a}}(u_{j-a})\cdots B_{d_j}(u_j)`$.
3. Sum $`c A\mathop{\mathrm{diag}}(w)A^*`$ over these label strings, then take the expectation over the target digits. This defines $F(u)$.

For $n=j-a-1$ and $j+b\le N$, the actual expected cost is

```math
\mathbf1^*(\mathcal L^n F)(0)\mathbf1+O(p^{-(N-j-b)}). \tag{E4}
```

To see this, sum over labels after $j$ using (E3), starting from the actual state $e_0$ at the right end. Average the target digits beyond $j+b$. The resulting incoming distribution differs from $`w_*`$ by at most $p^{-(N-j-b)}$ in total variation by the contraction in (E1). The conditional expected cost for either incoming state is between zero and eight, by Parseval. This gives the error term. Summing over the earlier $n$ positions is exactly the iteration of $\mathcal L$.

We claim the matrix inequality

```math
(\mathcal L^{16}F)(u)\ \preceq\ h_p D\qquad(-1/2\le u\le1/2). \tag{E5}
```

Here $\preceq$ is positive semidefinite order. Positivity and the invariance of $D$ extend it to every $n\ge16$. In (E4), $`\mathbf1^*D\mathbf1=1`$. The errors sum to a constant. At the bounded number of boundary positions one can use a uniform predictor with cost one. The entropy chain rule proves (E2) once (E5) is established.


## Certification of the uniform matrix bound

We give the error argument so that checking values at finitely many real arguments suffices. For Hermitian matrices use
```math
\|G\|_D=\sup_{z\ne0}\frac{|z^*Gz|}{z^*Dz}.
```
For matrix functions take the supremum over the interval as well. Then $\mathcal L$ is a contraction in this norm.

**Derivative bound.** For any $n\ge0$, write $`F_n=\mathcal L^nF`$. For all integers $s\ge0$ we have
```math
\|F_n^{(s)}\|_D\le8(2\pi)^s. \tag{E6}
```

Indeed, fix the target digits and the incoming carry on the right. Put $m=n+a+1$, the number of frequency digits summed over. In the expression for $`z^*F_n(u)z`$, the vector of amplitudes before squaring is the unitary discrete Fourier transform of the following vector on the $p^m$ words $x$:
```math
\overline{z_{s_1(x)}}\sqrt{W(x)}\,e(-ux/p^m).
```
Here $W$ is the word law for that incoming carry. The phase follows by starting the frequency recursion at $u$ instead of zero. The vector can be multiplied by $e(u/2)$ without changing the quadratic form. Its derivative of order $i$ therefore has Euclidean norm at most $\pi^i$ times the original norm, using this centered phase. The cost is a diagonal operator of norm at most 8 on the transformed vector. Leibniz's formula gives the factor $8(2\pi)^s$ times the original squared norm. Its expectation over digits and incoming state is $`z^*Dz`$ by stationarity, giving (E6).

**Interpolation.** Set $m=32$ in this paragraph, $`\theta_i=(2i+1)\pi/(2m)`$, $`u_i=\cos(\theta_i)/2`$, $0\le i\lt m$. Let $I$ interpolate at these nodes by degree at most $m-1$. The uniform error for the true $F_n$ is bounded in the $D$ norm by

```math
E=16(\pi/2)^m/m!.
```

Apply the real interpolation remainder to each quadratic form in (E6). The monic node polynomial $`2^{1-2m}T_m(2u)`$, with $T_m$ the Chebyshev polynomial, has supremum $2^{1-2m}$. The cardinal polynomials are
```math
\ell_i(u)=\frac{1+2\sum_{k=1}^{m-1}\cos(k\theta_i)T_k(2u)}m .
```
Discrete cosine orthogonality gives $`\sum_i\ell_i(u)^2\le(2m-1)/m`$. By Cauchy–Schwarz the sum of absolute values is less than 8.

The finite calculation takes $`G_0=IF`$ and $`G_{j+1}=I\mathcal L G_j`$. Thus $`\|G_{16}-F_{16}\|_D\le E\sum_{j=0}^{16}8^j\lt10^{-10}`$. For the operator step, the verifier evaluates the interpolant at $v_q$ by the displayed cardinal polynomials. It requires the following entrywise residual at every node, using complex modulus:
```math
\max_{i,s,t}|(G_{16}(u_i)-c_p D)_{st}|\lt2\cdot10^{-6},
\quad c_3=0.298510,\qquad c_5=0.032157.
```

The passage from entrywise bound to operator norm costs at most a factor 2. Since $D\succeq I_2/5$, conversion to the $D$ norm costs at most 5. Extending from nodes to the interval costs at most 8. Hence

```math
F_{16}(u)\preceq (c_p+8\cdot2\cdot5\cdot2\cdot10^{-6}+10^{-10})D\preceq h_pD.
```

This proves (E5) with the [finite verification](verify.py). The checks, including the interpolation allowance, give the following outward upper bounds.

| Base | Maximum node residual | Bound on the coefficient in (E5) |
| --- | --- | --- |
| 3 | $`5.721\cdot10^{-7}`$ | 0.298556 |
| 5 | $`3.509\cdot10^{-7}`$ | 0.032186 |

The tables were selected by numerical approximation to the conditional label frequencies. That selection procedure plays no role in the certification. The verifier reads the positive integer weights, reconstructs every loss and certifies the resulting inequalities. The check has no stochastic step.
