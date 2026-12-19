# The exceptional pair and the bounded comparisons

We use the notation and coefficients of [the scale criterion](SCALES.md). All statements below are sufficient conditions for finiteness with bounded diameter at fixed parameters. Assume $`r=k-1\gt a\gt c`$ by the [initial reductions](HARMONIC.md). For $`c=2`$ we may take $`a\ge4`$ by [the result at three](TWO.md).

## 1. Four steps, three choices

**Theorem.** Every connected $`(4,3,a,k)`$-graph is finite if

```math
                  (a-3)^2\le8(k-1)
           \quad\text{or}\quad k\le770.
```

This treats part of the exception in [Chen’s Theorem 1.10](https://arxiv.org/pdf/2610.36620v2#page=6). [Proposition 5.3](https://arxiv.org/pdf/2610.36620v2#page=39) there gives a reference curvature estimate involving $`2k+4-a(a-3)`$. [Theorem 5.4](https://arxiv.org/pdf/2610.36620v2#page=54) treats $`k\ge5000`$, $`a^3\ge6k^2`$ by a separate spectral bound. For example, $`a=200`$, $`k=10000`$ meets our first comparison and neither of those two tests. The example compares parameter conditions and does not assert existence.

Take $`p=a-3`$. Suppose $`p^2\le8r`$. Use (5)–(6) of [the projection calculation](SCALES.md#2-projection-at-the-middle). We have

```math
 \begin{aligned}
 K_1 &\ge 2b_4^2+a b_3^2/r,
 \\ K_2 &=
 \frac{3(r b_3-p b_2/2)^2}{r(r+p^2/4)}
      -b_3^2+p b_2^2/r
 \\ &\ge (b_3-p b_2/(2r))^2-b_3^2+p b_2^2/r
 \ge -p b_2/r^3,
 \\ K_3&=-b_2^2+p/r,\qquad K_4=-1.
 \end{aligned}
```

Here $`b_3-b_2=r^{-2}`$. The sum is positive since $`2b_4^2\gt b_2^2+1`$ and $`p/r\ge p b_2/r^3`$. The [sign test](HARMONIC.md#3-a-sign-test-for-the-variances) suffices.

For the second condition we check the full coefficients without weakening them. The [exact comparison program](check_scales.py) verifies positivity in (3) of the scale criterion for every $`5\le r\le769`$, $`4\le a\lt r`$, a total of 292,995 pairs. The denominator-cleared expression in `four` multiplies (3) by

```math
 r(r^3)^2(r^2-1)[r^2(k-c)-par-a^2](4r+p^2),
```

which is positive. This part uses the finite check.

## 2. The other bounded comparisons

Here $`c=2`$. We complete the proof at the small scales left by [the general estimates](SCALES.md#4-consequences). The [same program](check_scales.py) checks the following ranges using (3), with exact integers or fractions. All comparisons in this section are part of the proof.

* At $`s=4`$, the full (5)–(6) work through $`k=43`$, covering 741 pairs.
* At $`s=5,7,9,11,13,15,17`$, use $`5\le r\le3s^2/2`$ and $`4\le a\lt r`$. For $`L=(s-2)(a-1)+3`$, $`X=(11a^2-16a+9)/8`$ and $`Y_0=2a^2-2a+1`$ omit pairs with $`L\ge X`$ or $`L(r+Y_0)\ge rY_0`$, already proved by the odd criterion. Use [the odd coefficients](ODD.md#3-summing-the-coefficients) with (5) of that proof at $`u=r/(r+X)`$. At these intermediate values of $`u`$ the program computes $`M,N`$ individually and checks the order of signs. It handles respectively 63, 103, 132, 124, 100, 49 and 3 additional pairs.
* At $`s=3`$, take $`5\le r\le18`$, $`4\le a\lt r`$. Of these 105 pairs, (5) works directly except at $`a=4`$, $`14\le r\le18`$ and $`a=5`$, $`16\le r\le18`$. Use the next argument for these eight pairs.

## 3. A second test at scale three

Use [the harmonic notation](HARMONIC.md), with $`T=E_1 z=b_2D_1`$ and $`g=z-T=D_2`$. The operator $`F`$ has spectrum in $`[-a,a]`$. We have $`\langle T,FT\rangle=e\|T\|^2`$ with $`e=-a/r`$ and

```math
 RT=K(F)T,\qquad K(x)=r-1+(a-2)x-x^2.
```

Put $`y(x)=k-1/b_2-x`$ and $`h(x)=y(x)-K(x)`$. Then $`w=Pv=y(F)T+(kI-F)g`$, since the parent values are $`T/b_2`$. As in [the small-count proof](TWO.md#1-all-scales-from-three-onward),

```math
 2\|v\|^2\ge4\langle w,T\rangle-2\langle T,RT\rangle+
                  \frac{\|w-RT\|^2}{r-a}.
```

Adding $`a\|z\|^2-r m_3`$ to both sides gives zero on the left. On the right we obtain the quadratic form on $`(T,g)`$ of the following matrix polynomial at $`F`$, minus $`r d_3`$,

```math
 \begin{aligned}
 Q_{11}(x)&=4y(x)-2K(x)+h(x)^2/(r-a)+a-r(b_3/b_2)^2,
 \\ Q_{12}(x)&=(k-x)(2+h(x)/(r-a)),
 \\ Q_{22}(x)&=(k-x)^2/(r-a)+a-r b_2^2 .
 \end{aligned}
```

For the eight pairs set

```math
 C=-3(a-2),\qquad
 A=(1-r^{-2})(r-C)/b_2^2+1/10,\qquad B=4-3a .
```

The program verifies on the whole interval that

```math
 Q(x)\succeq
 \begin{pmatrix}
 A+B(x-e)&Q_{12}(a)+2a
 \\ Q_{12}(a)+2a&C
 \end{pmatrix}.
```

Indeed $`Q_{22}(x)-C\gt0`$ since $`Q_{22}(a)=1/(r-a)-1/r`$. The determinant of the difference has degree at most six. On each interval of length $`1/8`$ write $`x=(i+t)/8`$, $`0\le t\le1`$. The routine `bernstein_positive` obtains the exact power coefficients $`p_l`$ of the determinant by Newton interpolation at $`t=j/6`$, $`j=0,\ldots,6`$. It checks that all seven numbers

```math
 \sum_{l=0}^j p_l\binom jl\big/\binom6l
 \qquad(0\le j\le6)
```

are positive. These are the coefficients in the nonnegative Bernstein basis $`\binom6j t^j(1-t)^{6-j}`$, by binomial expansion.

Since $`T\perp g`$ and $`\langle T,(F-eI)T\rangle=0`$, we conclude $`0\ge A b_2^2 d_1+C d_2-rd_3`$. The coefficient signs are in the required order and $`A b_2^2/(1-r^{-2})+C-r\gt0`$ by construction. This is the contradiction.

## Reproduction

Run `python3 check_scales.py` in this directory, with assertions enabled. The program uses only the standard library. The analytic comparisons outside the specified finite ranges are separate from the computation.

[Main theorem](SCALES.md) · [Sources and author checks](REVIEW.md)
