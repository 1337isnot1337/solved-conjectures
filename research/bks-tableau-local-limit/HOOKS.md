# When all hooks are short compared with the diagram size

We prove estimate (6) of the [main proof](PROOF.md) if $`L/n\to0`$. In particular $`\max h\le 2L=o(n)`$. We make no assumption about the number of distinct hook lengths. For the arc $`\delta/n\le\theta\le\pi`$, fixed $`0\lt T\le1`$, define

```math
 R_j=\tfrac12\log\left(1+\frac{\sin^2(j\theta/2)}{\sinh^2(Tj/(2n))}\right).
```

Using the normalized hook quotient,

```math
 \log Q_\lambda(\theta)=\sum_{j=1}^n R_j-\sum_{h\in\lambda}R_h.
 \tag{9}
```

We prove an upper bound of $`-c_\delta n`$ with $`c_\delta\gt0`$ independent of fixed $`T`$ for all sufficiently large indices of the sequence. It suffices to test sequences of frequencies, passing further to subsequences on which $`n\theta`$ stays bounded or tends to infinity.

## Bounded $`n\theta`$

Write $`v=n\theta\ge\delta`$ and $`B=\tfrac12\log(1+(v/T)^2)`$. Each numerator term is at most $`B`$, by $`|\sin x|\le x\le\sinh x`$ for $`x\ge0`$. For $`j\ge n/2`$ use

```math
 \rho=\sup_{x\ge\delta/4}\frac{|\sin x|}{x}\lt1.
```

Then

```math
 B-R_j\ge\frac12\log\frac{1+(v/T)^2}{1+\rho^2(v/T)^2}
 \ge\frac12\log\frac{1+\delta^2}{1+\rho^2\delta^2}\gt0.
```

For every hook $`h`$ the arguments $`h\theta/2,Th/(2n)`$ tend uniformly to zero since $`v`$ stays bounded. Thus $`R_h=B+o(1)`$ uniformly for the fixed $`T`$. These estimates give the desired negative bound in (9).

## A hook and content identity

For a cell $`(i,j)`$ the content is $`j-i`$. Let $`C(q)=\sum_{(i,j)\in\lambda} q^{j-i}`$. We use the identity

```math
 \sum_{h\in\lambda}(q^h+q^{-h})=
 C(q)+C(q^{-1})+(q+q^{-1}-2)C(q)C(q^{-1}).
 \tag{10}
```

Here is a derivation. For $`|q|\gt1`$ let

```math
 P(q)=\sum_{i\ge1} q^{\lambda_i-i},
 \qquad U(q)=\sum_{j\ge1}q^{\lambda'_j-j+1}.
```

Subtracting the empty partition sums and telescoping through each row and column gives

```math
 P(q)=\frac1{q-1}+(1-q^{-1})C(q),
 \qquad
 U(q)=q\left(\frac1{q-1}+(1-q^{-1})C(q^{-1})\right).
```

It follows that $`P(q)U(q)-q/(q-1)^2`$ is the right side of (10). In the expansion at infinity the exponent from $`(i,j)`$ in the product is $`\lambda_i-j+\lambda'_j-i+1`$. It is the positive hook length for a cell and strictly negative for a noncell. The subtracted empty product has only strictly negative powers. Thus the positive powers are exactly the hook sum, the constant term is zero, and symmetry under inversion supplies the negative powers. This proves the Laurent polynomial identity everywhere off zero.

At $`q=e^{\mathrm i\theta}`$ it gives

```math
 \sum_{h\in\lambda}\cos(h\theta)
 =\Re C(q)-2\sin^2(\theta/2)|C(q)|^2.
 \tag{11}
```

## Diverging $`n\theta`$

We claim that

```math
 n^{-1}\sum_{h\in\lambda}R_h\longrightarrow\infty.
```

Suppose instead that the average stays bounded on a subsequence. Since $`\max_h\sinh(Th/(2n))=o(1)`$, for each fixed $`b\gt0`$ the fraction of hooks with $`|\sin(h\theta/2)|\ge b`$ tends to zero. On such hooks $`R_h`$ would tend uniformly to infinity. Thus $`\sum_h\cos(h\theta)=n-o(n)`$. By (11) and $`\Re C(q)\le n`$,

```math
 \Re C(q)=n-o(n),\qquad
 \sum_{(i,j)\in\lambda}\big(1-\cos((j-i)\theta)\big)=o(n).
 \tag{12}
```

Also $`2\sin^2(\theta/2)|C(q)|^2=o(n)`$. In particular $`\theta\to0`$.

Consider any row of length $`s`$ with $`s\theta\ge1/2`$. Its contents are consecutive. Since $`s\ge1/(2\theta)\to\infty`$, [the uniform phase bound (7)](ROWS.md) with $`d=1/2`$ shows that its contribution to the sum in (12) is at least $`(1-\rho_{1/2})s`$. Thus such rows cover only $`o(n)`$ cells. The identical conclusion holds for columns by reversing the order of the contents.

For all but $`o(n)`$ cells, therefore, both the row and column lengths are below $`1/(2\theta)`$. Their hook lengths satisfy $`h\theta\le1`$. Consequently

```math
 \frac{|\sin(h\theta/2)|}{\sinh(Th/(2n))}
 \ge c\, n\theta/T\longrightarrow\infty
```

on all those cells. This contradicts the bounded average and proves the claim.

Finally $`R_j\le\log(4n/(Tj))`$ as in the [first-row proof](ROWS.md), so the numerator sum in (9) is $`O_T(n)`$, for instance by integral comparison. The difference divided by $`n`$ tends to minus infinity. Together with the bounded-frequency case, this proves the uniform exponential bound on the translated arc. Integrating it and using $`m\le n`$ gives (6) after decreasing the exponent constant.
