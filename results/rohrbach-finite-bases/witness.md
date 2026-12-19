# A rational witness above two fifths

The initial square-root density from the [proof](README.md) gives range coefficient $`\pi/8`$. A piecewise constant density together with one atom does strictly better.

Let $`L=648`$, take an atom of mass $`a=538647`$ at zero, and assign constant density $`w_i`$ to $`[i,i+1)`$ for $`0\le i\lt L`$. All the nonnegative integer heights, in increasing order of index, are in [certificate.py](certificate.py). Define

```math
 M=a+\sum_i w_i,\qquad c_{-1}=0,\qquad c_i=\sum_{j=0}^i w_jw_{i-j}.
```

At $`i+t`$ for $`0\lt t\lt1`$ the density of the continuous part of the self-convolution is

```math
 2a w_i+(1-t)c_{i-1}+t c_i .
```

Indeed the atom contributes the two cross terms. The intervals convolve in triangles, with lengths $`1-t`$ and $`t`$ for the two possible index sums. Thus it suffices to check the two one-sided values in every cell. The extra atom of the convolution at zero is harmless for measure domination.

The integer totals are

```math
 M=28348599,\qquad
 b=\min_{0\le i\lt L}\big(2a w_i+\min(c_{i-1},c_i)\big)=999998310262.
```

After making this a probability measure and dividing locations by $`L`$, the density bound becomes $`Lb/M^2`$ on $`[0,1]`$ almost everywhere. The [variational formula](README.md) therefore gives

```math
 \lim_{k\to\infty}\frac{n(k)}{k^2}
 =\frac{\beta}{2}\ge\frac{Lb}{2M^2}=\frac{35999939169432}{89293673918089}\gt0.40316\gt\frac25 .
```

I found the heights by constrained numerical optimization of the two endpoint inequalities per cell, then subdividing cells, optimizing again and rounding. The final numerical search reached its iteration limit. The inputs to the proof are the displayed atom and the list of integers. From the repository root run

```sh
python3 -I -B results/rohrbach-finite-bases/certificate.py
```

For the research copy substitute `research/` for `results/`. The script uses exact integer and rational arithmetic to check all the inequalities. It makes no optimality assumption.
