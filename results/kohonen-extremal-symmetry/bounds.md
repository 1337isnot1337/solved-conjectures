# Two elementary trigonometric inequalities

We give details for the [sign argument](README.md). Every terminating decimal denotes a rational number. Angles are in radians. Put

```math
 a=4.5,\qquad \epsilon=0.00008,\qquad
 R(t)=0.194+0.806\frac{\sin t}{t},\qquad
 F(t)=R(t)-0.019(t/a)^2
```

and

```math
 G(x)=\cos(13.5x)+\frac{22}{15}\cos(6x)-\frac34\cos(9x) .
```

## Finite calculations

For $`p=0,1`$ and rational $`0\le x\le13.5`$, set

```math
 T_p(x)=\sum_{\substack{0\le j\le60\\j\equiv p\pmod2}}
     (-1)^{\lfloor j/2\rfloor}\frac{x^j}{j!},
 \qquad E(x)=\frac{x^{61}}{61!}.
```

By Taylor's theorem the cosine for $`p=0`$ and sine for $`p=1`$ lie between $`T_p-E`$ and $`T_p+E`$, since every derivative has magnitude at most one. Substituting the indicated endpoints gives the following rational comparisons.

| Expression | Endpoint used | Comparison |
| --- | --- | --- |
| $`\sin(9/4)`$ | lower | $`\gt0.75`$ |
| $`R(4.5)+\epsilon`$ | upper | $`\lt0.019`$ |
| $`R(3)+\epsilon`$ | upper | $`\lt1/4`$ |
| $`R(9)+\epsilon`$ | upper | $`\lt0.481^2`$ |
| $`F(6)`$ | lower | $`\gt0.350^2`$ |
| $`F(13.5)`$ | lower | $`\gt0.266^2`$ |
| $`F(i/4),\ 24\le i\le54`$ | lower | all $`\gt0.005`$ |
| $`G(j/100),\ 0\le j\le50`$ | lower | all $`\gt-0.402`$ |

The grid indices are integers. For the lower comparison of $`G`$, use the upper endpoint for the cosine with negative coefficient and lower endpoints for the other two. To reproduce the last two rows, loop over the 31 and 51 indices respectively and take the smallest of the computed lower bounds. These occur at $`i=45`$ and $`j=50`$. The [short exact script](verify.py) implements the same sums using fractions.

## Filling the intervals

For a twice differentiable function with second derivative bounded in magnitude by $`M`$ on a segment of length $`h`$, linear interpolation has error at most $`Mh^2/8`$. Indeed the deviation from the chord is bounded above and below by the two parabolas vanishing at the endpoints with second derivatives $`-M`$ and $`M`$, by convexity and concavity.

Use $`\sin t/t=\int_0^1\cos(tu)\,du`$ to see that

```math
 |F''(t)|\le0.806/3+2\cdot0.019/a^2\lt0.28 .
```

Thus $`F(t)\gt0.005-0.28/(8\cdot4^2)\gt0`$ throughout $`[6,13.5]`$. Also

```math
 |G''(x)|\le13.5^2+(22/15)6^2+(3/4)9^2\lt300.
```

Consequently $`G(x)\gt-0.402-300/(8\cdot100^2)\gt-0.41`$ throughout $`[0,1/2]`$. Evenness supplies the other half.
