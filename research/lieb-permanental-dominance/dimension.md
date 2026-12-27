# A dimension bound for Marcus's inequality on triples

Research note by OpenAI Codex and Cinna Davis, 27 December 2026. Partial work on <https://github.com/1337isnot1337/solved-conjectures/issues/351>.

**Theorem.** Let $`A`$ be a complex positive semidefinite matrix with $`n\ge1`$ blocks of size three. Write $`G_{ij}=\operatorname{per} A_{ij}`$ and take the entrywise modulus $`|G|`$. If

```math
 \operatorname{rank} A\le \frac{31n}{80},
```

then $`\operatorname{per} A\ge\operatorname{per}|G|\ge\operatorname{per}G`$. The first inequality is strict when the diagonal of $`A`$ is positive. There are no restrictions on the correlations within triples.

Here is a more detailed bound which can apply at higher rank. A zero diagonal entry makes all three permanents zero. Otherwise normalize the Gram vectors $`u_{i\ell}`$ to unit length. This multiplies the three permanents by the same positive factor. In this normalization put

```math
 P_i=G_{ii},\quad g_{ij}=\frac{|G_{ij}|}{\sqrt{P_iP_j}},
 \quad R=\frac{\operatorname{per} A}{\prod_i P_i},\quad Z=\operatorname{per}g .
```

We have $`1\le P_i\le6`$ by Lieb's product inequality and expansion. The matrix $`G`$ is the Gram of the symmetrized triples multiplied by $`6`$. Thus $`0\le g_{ij}\le1`$ and $`\operatorname{per}|G|\ge\operatorname{per}G`$.

On the span of the vectors choose the positive definite $`M`$ solving

```math
 M=\frac13\sum_{i,\ell}\frac{u_{i\ell}u_{i\ell}^*}{u_{i\ell}^* M u_{i\ell}},
 \qquad \mu=\frac{\operatorname{tr}M}{n}.
 \tag{1}
```

This equation only uses the combined list of vectors. In particular neither $`M`$ nor $`\mu`$ depends on how the vectors were grouped. Write

```math
 c=0.5588,\quad
 \phi(x)=\int_0^1\log(1-t+tx)\,dt,\quad
 L(b)=\log b+\phi(b^2), \qquad x,b>0 .
```

We will prove

```math
 \frac1n\log(R/Z)\ \ge\
 \frac32\log c-L(\mu)+\frac1{3n}\sum_i\log(6/P_i).
 \tag{2}
```

In fact $`\operatorname{tr} M^2=n`$, so $`\mu^2\le(\operatorname{rank}A)/n`$ by Cauchy–Schwarz. The numerical rank threshold will follow from (2).

## A scaled permanent estimate

Let $`g`$ be any nonnegative square matrix with entries at most one and positive permanent. Suppose positive numbers $`b_i`$ satisfy

```math
 \sum_j b_i b_j g_{ij}\le 1
 \qquad\text{for every }i .
```

Then

```math
 \log\operatorname{per} g\le \sum_i\left[-2\log b_i+\phi(b_i^2)\right].
 \tag{3}
```

To prove this set $`D_{ij}=b_i b_j g_{ij}`$ and give a permutation $`\pi`$ probability $`\prod_i D_{i,\pi(i)}/\operatorname{per}D`$. Use natural logarithms for entropy. Reveal rows in a uniformly random order, obtained by assigning independent uniform times in $`[0,1]`$ independently of the permutation. Given the row order and all previously revealed choices, let $`B`$ be the available columns and $`p`$ the conditional distribution of the next chosen column in row $`i`$. The log-sum inequality gives

```math
 H(p)+\sum_{j\in B}p_j\log D_{ij}\le\log\sum_{j\in B} D_{ij}
```

with zero mass terms omitted. By the entropy chain rule the expected sum of the left sides is $`\log\operatorname{per}D`$. To bound the right side, fix the entire permutation and the time $`t`$ of row $`i`$. Its own column stays available and each other column is still available with probability $`1-t`$. Conditional Jensen and the row bound therefore give an upper bound $`\log(1-t+t b_i b_{\pi(i)})`$. Integrate in $`t`$. Since $`s\mapsto\phi(e^s)`$ is convex by the integrand,

```math
 \sum_i\phi(b_i b_{\pi(i)})
 \le\frac12\sum_i\big(\phi(b_i^2)+\phi(b_{\pi(i)}^2)\big)
 =\sum_i\phi(b_i^2).
```

Rescaling back from $`D`$ proves (3). This is the random row order argument for the permanent, with a separate entry bound at each end of an edge.

## Using the fixed-list lower bound

We use the fixed-list covariance argument in <https://github.com/1337isnot1337/solved-conjectures/blob/c35d3e94e887c4e04a186c231a25c755a44497dc/research/lieb-permanental-dominance/cubic-field.md>. In its notation let $`\beta=3/2`$, $`S=\sqrt\beta\,M`$. The maximizer of

```math
 \sum_{i,\ell}\log(u_{i\ell}^* S u_{i\ell})-\operatorname{tr} S^2
```

exists in the interior of the positive cone on the span, as shown there. Strict concavity makes it unique. Its stationary equation is (1), and taking the trace after multiplication of (1) by $`M`$ gives $`\operatorname{tr} M^2=n`$. Define

```math
 s_i=(6/P_i)^{1/3}\left(\prod_\ell u_{i\ell}^* S u_{i\ell}\right)^{1/3},\quad
 b_i=\sqrt\beta/s_i,\quad
 C_i=\frac{s_i}3\sum_{\ell=1}^3
 \frac{u_{i\ell}u_{i\ell}^*}{u_{i\ell}^* S u_{i\ell}} .
```

The lower bound (1) in that note and its comparison of the rescaled cross Gram matrices give

```math
 \log R\ge\frac32\sum_i\log(c/b_i^2),\qquad
 \operatorname{tr}(C_i C_j)\ge g_{ij}^{2/3}\ge g_{ij}.
```

Also $`M=\sum_i b_i C_i`$ and $`\operatorname{tr}(M C_i)=1/b_i`$. Hence the row hypotheses of (3) hold. Subtracting (3) gives

```math
 \log(R/Z)\ge\frac32 n\log c-\sum_i L(b_i).
```

By the arithmetic and geometric mean inequality $`\operatorname{tr} C_i\ge (6/P_i)^{1/3}=a_i\ge1`$, so $`\sum_i b_i a_i\le\operatorname{tr}M`$. Now $`L`$ is increasing and concave. Indeed for a fixed $`t`$ put $`p=tb^2/(1-t+tb^2)`$. The second derivative of $`\log b+\log(1-t+tb^2)`$ times $`b^2`$ is $`-1+2p-4p^2\le-3/4`$. Since $`\phi`$ is increasing, $`L(b_i)\le L(b_i a_i)-\log a_i`$. Jensen gives (2).

For $`r=31/80`$ we have $`L(\sqrt r)=-1-(13/98)\log r\lt(3/2)\log c`$. For instance $`-\log r\lt0.949`$ and $`-\log c\lt0.5825`$. Both bounds follow on substituting $`v=(1-x)/(1+x)`$ into

```math
 -\log x \le 2\left(v+\frac{v^3}3+\frac{v^5}5+
                   \frac{v^7}{7(1-v^2)}\right),\qquad 0\lt x\le1.
```

This proves the rank claim. Equation (2) also shows explicitly how a lower average internal permanent helps. The comparison for arbitrary rank in the [subgroup reduction](https://doi.org/10.5281/zenodo.25438560) remains open here.
