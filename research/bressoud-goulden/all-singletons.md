# A bound for singleton tournaments of every orientation

**Partial theorem for [issue 1263](https://github.com/1337isnot1337/solved-conjectures/issues/1263).** Let $`F_T(q)`$ count orders of a tournament on $`n`$ vertices by their number of forward arcs. For any integer $`h\ge0`$,

```math
 n+2h\ge10^{100}\quad\Longrightarrow\quad
 (1+q)^h F_T(q)\ \text{is symmetric unimodal}.
```

For the [Bressoud–Goulden major index, §3, pp. 215–216](https://uwaterloo.ca/math/sites/default/files/uploads/documents/bresgtams1985.pdf#page=14), each two-letter projection of a singleton word contributes one when its later letter beats its earlier letter. Reversal therefore gives $`F_T`$ for $`h=0`$. This theorem applies to every orientation, leaving a large finite range open. The separate [two-vertex result](two-exceptions.md) applies at all orders within its structural class.

## Prior bounds and contribution

Caleshu's [angular singleton argument](https://github.com/Caleshu/math-conjectures/blob/72d7d59d546bd1a7238e563f8fdd4f74b6ffd17c/ResearchNotes/SwarmCheckpoints/2026-12-13/BressoudGoulden/AngularSingletons.md) gives the same implication with $`10^{900}`$. The quantitative gain here is to reduce that sufficient threshold to $`10^{100}`$. We use the earlier angular sign, score energy, blocking, spherical integral and pair descent. We sharpen the energy estimate and control the block scores by a covariance calculation. Conditioning on the signs and magnitudes of uniform clocks separately gives a scalar variance estimate in place of Gaussian process approximation. Two spherical caps use the actual shift in pair descent to improve the radial bound.

See also Caleshu's [singleton local limit](https://github.com/Caleshu/math-conjectures/blob/72d7d59d546bd1a7238e563f8fdd4f74b6ffd17c/ResearchNotes/BressoudGoulden/SingletonLocalLimit.md) and Cinna Davis's [eventual theorem](eventual.md) for unrestricted multiplicities. Caleshu's [shorter unrestricted reduction](https://github.com/Caleshu/math-conjectures/blob/72d7d59d546bd1a7238e563f8fdd4f74b6ffd17c/ResearchNotes/SwarmCheckpoints/2026-12-13/BressoudGoulden/ShortReduction.md) gives a larger explicit cutoff for all profiles. The present estimate is specific to singletons. These comparisons build on the [bounded source search](two-exceptions.md#scope-and-prior-work) for the same issue.

This is a written proof without Lean verification. The [optional arithmetic audit](check_all_singletons.py) checks the numerical inequalities with rational bounds. It also compares the conditional-sign representation and the variance with direct enumeration for all 1098 labelled tournaments of orders two through five. Run `python3 -I -B check_all_singletons.py` with Python 3.10 or later. Clear1nsight developed the proof and checker with OpenAI Codex. A separate Codex review checked the bounds and constants. Human review is pending.

## Target integral

Take $`A_{ij}=1`$ if $`i`$ beats $`j`$, $`-1`$ for the reverse, and zero on the diagonal. Put

```math
 d=A\mathbf1,\quad H=\sum d_i^2,\quad D=\binom n2,\quad
 W=D+H,\quad \lambda=(H+3h)/n^2 .
```

Let $`\phi(t)`$ be the centered characteristic function of the forward count. Reversal gives symmetry and its variance is $`W/12`$ as in the angular note. Include $`h`$ independent fair coins. Work on the scale $`n`$, writing

```math
 \psi(y)=\phi(y/n)\cos(y/(2n))^h,\qquad \mu=(D+h)/2.
```

Induct on $`n`$ at fixed $`n+2h`$. The cases $`n\le1`$ are immediate. For $`n\ge2`$ condition on the unordered first two vertices $`i,j`$. Their mutual edge gives one additional fair coin, and the midpoint of the conditional count is displaced by $`(d_i+d_j)/2`$. For the right-hand bond from $`k`$ to $`k+1`$ let $`x=k+1/2-\mu\gt0`$. The induction hypothesis gives the required sign for all pairs if $`x\ge\max_{i\ne j}|d_i+d_j|/2`$. Otherwise, with $`a=x/n\le1`$, it suffices to show

```math
 I=\int_0^{\pi n} y^2 \mathop{\mathrm{sinc}}(ay)
 \mathop{\mathrm{sinc}}(y/(2n))\psi(y)\,dy \gt0 .
 \tag{1}
```

Here $`\mathop{\mathrm{sinc}}(u)=\sin(u)/u`$, with value 1 at zero. By Fourier inversion the difference of the two masses is $`xI/(\pi n^3)`$.

Write $`U=10^4`$. We prove the following two estimates in the next sections.

1. If $`\lambda\ge1000`$ then $`I\gt0`$. Otherwise $`n\ge3\cdot10^{48}`$ and the absolute contribution beyond $`U`$ is below $`10^{-25}`$.
2. In the second case we approximate the integral to $`U`$ within $`3\cdot10^{-7}`$ by a mixture of explicit radial integrals. Their average exceeds $`5\cdot10^{-7}`$.

## Frequency bounds

By the angular sign in Caleshu's note, also [proved here](two-exceptions.md#two-bounds-for-the-characteristic-function), $`\phi(t)\ge0`$ on $`[0,2\pi/n]`$. On this interval we have the stronger upper bound

```math
 \phi(t)\le \exp(-Wt^2/250).
 \tag{2}
```

Averaging first- and last-vertex deletion gives $`n\phi(t)=\sum_i\cos(td_i/2)\phi_{T-i}(t)`$. Let $`\Delta_i=W-W(T-i)`$, $`c_i=\max(0,\cos(td_i/2))`$ and $`z=t^2/250`$. The identities in the angular note give

```math
 \Delta_i=d_i^2-2(Ad)_i,\quad
 \sum_i\Delta_i=3H,\quad \sum_i\Delta_i^2\le9n^2H,\quad
 -2n^2\le\Delta_i\le3n^2.
```

For example, the square bound follows by the norm triangle inequality and $`\|A\|\le n`$. As $`1-c_i\ge t^2d_i^2/40`$, Taylor's inequality yields

```math
 \sum_i c_i e^{z\Delta_i}
 \le n+t^2H\left(\frac{3}{250}
      +\frac{180 e^{120/250}}{250^2}
      -\frac{e^{-80/250}}{40}\right)\le n .
```

This proves (2) by induction because child characteristic functions are nonnegative on that interval.

For $`2\pi\lt y\le n/100`$ put $`t=y/n`$, $`b=\lfloor2\pi/t\rfloor`$, $`K=\lceil n/b\rceil`$. Condition on the unordered sets in $`K`$ consecutive blocks with sizes as equal as possible. Here $`K\ge2`$, $`n/K\ge300`$, all block sizes are at most $`b`$ and

```math
 (2\pi-0.01)(K-1)\lt y\le 2\pi K.
```

The cross score is fixed, so (2) bounds the modulus by the expected product of block bounds. The block edge counts sum to at least $`0.49 n^2/K`$. Also $`\cos(t/2)^h\le\exp(-ht^2/8)`$. In particular for $`K\ge10`$, $`y\ge5.64K`$ and

```math
 |\psi(y)|\le e^{-K/18}\le e^{-y/114}.
 \tag{3}
```

For the high-energy case we estimate the alignment of the block scores with the original scores. Let $`I_{ij}`$ indicate that $`i,j`$ share a block, and let $`d_i^{B(i)}`$ denote the score inside the block containing $`i`$. Write

```math
 G=\sum_i d_i d_i^{B(i)}
  =\sum_{i\lt j}(d_i-d_j)A_{ij}I_{ij}.
```

Then $`\mathbb E G=pH`$ with $`p=\mathbb E I_{ij}\ge0.99/K`$. Indeed each block size is at least $`n/K-1`$. The covariance matrix of the indicators has absolute row sums at most 10. To see this, fix an edge. Its diagonal entry is at most one. For each of the $`2(n-2)`$ overlapping edges the covariance has magnitude at most $`2/(n-2)`$. Conditional on the fixed edge sharing a block of size $`l`$, the third vertex belongs to it with probability $`(l-2)/(n-2)`$, within $`2/(n-2)`$ of $`p`$ since block sizes differ by at most one. Disjoint edge entries are constant by symmetry and every row sums to zero because the total number of within-block edges is fixed. This proves the row bound. Consequently

```math
 \mathrm{Var}(G)\le10\sum_{i\lt j}(d_i-d_j)^2=10nH .
```

If $`H/n^2\ge\lambda/2\gt0`$, the probability of $`G\lt0.9H/K`$ is at most $`2500 K^2/(n\lambda)`$ by Chebyshev. On the complementary event Cauchy–Schwarz gives $`\sum_i (d_i^{B(i)})^2\ge0.81H/K^2`$. Applying (2) in each block and including the coin factor gives

```math
 |\psi(y)|\le
 \begin{cases}
 e^{-\lambda/35}+2500K^2/(n\lambda),&2\le K\le9,
 \\ e^{-y/114}\left(e^{-\lambda/10}+2500K^2/(n\lambda)\right),& K\ge10 .
 \end{cases}
 \tag{4}
```

Indeed $`0.81(y/K)^2/250`$ is at least $`1/35`$ for $`y/K\ge3`$, and at least $`1/10`$ for $`y/K\ge5.64`$. For $`y\ge n/100`$ the independent orientations of adjacent disjoint position pairs give

```math
 |\psi(y)|\le|\cos(t/2)|^{\lfloor n/2\rfloor+h}
 \le e^{-(n+h)/250000}.
 \tag{5}
```

If $`\lambda\ge1000`$, the portion of (1) through $`\pi`$ is nonnegative, and through $`1/\sqrt\lambda`$ it contributes at least $`1/(10\lambda^{3/2})`$. This follows from $`\psi(y)\ge1-y^2(\lambda+1/2)/24`$ and $`\mathop{\mathrm{sinc}}(u)\ge1-u^2/6`$ there. If $`3h/n^2\ge\lambda/2`$ the remaining absolute integral is bounded by $`\int_{\pi}^\infty y^2 e^{-\lambda y^2/48}\,dy`$, which suffices. Otherwise $`\lambda\le2n`$, $`h\le n^3/3`$ and the hypothesis forces $`n\gt10^{33}`$. On $`[\pi,2\pi]`$, (2) and the coin bound give $`|\psi(y)|\le e^{-\lambda y^2/250}\le e^{-\lambda/35}`$. Using (4), (5) and $`K\le y/5`$ for $`K\ge10`$, the remaining absolute integral is at most

```math
 60^3 e^{-\lambda/35}
 +2\cdot114^3 e^{-\lambda/10}
 +\frac{2500}{n\lambda}(81\cdot60^3+24\cdot114^5/25)
 +(\pi n)^3 e^{-n/250000}
 \lt\frac{1}{10\lambda^{3/2}}.
```

For the first two terms multiply by $`\lambda^{3/2}`$ and check $`\lambda=1000`$, after which both decrease. For the other two use $`\lambda\le2n`$ and $`n\gt10^{33}`$.

If $`\lambda\lt1000`$, then $`n+2h\le n+(2/3)1000 n^2\le1000n^2`$, giving $`n\ge3\cdot10^{48}`$. The tail bound now follows from integrating $`y^2e^{-y/114}`$ beyond $`U`$ in (3) and using (5).

## Conditional independent signs

For the rest of the proof assume $`\lambda\lt1000`$, $`n\ge3\cdot10^{48}`$. Generate the order by sorting independent clocks $`\epsilon_i U_i`$ from largest to smallest, where the signs are fair and $`U_i`$ are independent uniforms on $`[0,1]`$. Whichever endpoint has the larger absolute clock, its sign decides the contribution of the edge. Thus the centered normalized count before the extra coins is

```math
 \sum_i\epsilon_i X_i,\qquad
 X_i=\frac1{2n}\sum_{j\ne i} A_{ij}\mathbf1_{U_j\lt U_i}.
```

Take $`\tau=10^{-8}`$, $`J=\{i:|d_i|\gt\tau n\}`$, $`R=J^c`$, $`m=|R|`$. We have $`|J|\le10^{19}`$. In $`X_i`$ replace the indicator by its conditional mean $`U_i`$ for every edge incident to $`J`$, calling the new coefficient $`Y_i`$. Conditional on $`U_i`$ the changed terms in one row are independent and centered after subtraction. Hence

```math
 \mathbb E\|X-Y\|^2\le |J|/(12n).
 \tag{6}
```

The large coefficients now give independent uniforms of half-widths $`b_i=|d_i|/(2n)`$ for $`i\in J`$, independent of the remaining coefficients. Set

```math
 V=\sum_{i\in R}Y_i^2+h/(4n^2),\qquad
 Z_i=\frac1{2n}\sum_{j\in R} A_{ij}\mathbf1_{U_j\lt U_i}\quad(i\in R).
```

Both $`X_R`$ and $`Y_R`$ are within distance $`\eta=|J|/(2\sqrt n)\le 3\cdot10^{-6}`$ of $`Z`$. We will use two bounds.

```math
 \nu=\mathbb E V=
 \frac{\binom m2+\sum_{i\in R}d_i^2+3h}{12n^2},
 \qquad \mathbb E V^2\le4\nu^2,
 \tag{7}
```

```math
 \mathbb E e^{-0.3y^2\|Z\|^2}\le1.2e^{-y/36}
 \qquad(0\le y\le 2U).
 \tag{8}
```

To prove these bounds let $`u`$ be uniform on $`[0,1]`$, let $`\xi_j`$ be fixed signs of sum $`s`$ and length $`l`$, and consider

```math
 B=c+d(u-1/2)+\sum_{j=1}^l\xi_j(\mathbf1_{U_j\lt u}-u)
```

with fresh independent uniforms $`U_j`$. Conditional on $`u`$, the sum has second, third and fourth moments $`lp,\ sp(1-2u),\ 3l^2p^2+lp(1-6p)`$ for $`p=u(1-u)`$. Expanding and integrating gives

```math
 \mathbb E B^2=c^2+d^2/12+l/6,\qquad
 \mathbb E B^4=c^4+c^2(d^2/2+l)+d^4/80+ld^2/20-ds/15+l^2/10-l/30.
```

For integer $`d`$ the fourth moment is at most $`4(\mathbb E B^2)^2`$, since $`|ds|\le ld^2`$ and $`11d^4/720+l^2/90-ld^2/180\ge0`$. Use $`2nY_i`$ with $`c=d_i/2,d=d_i,l=m-1`$, then the triangle inequality in $`L^2`$ on the sum of squares to obtain (7).

For (8), take $`y\gt0`$ and split the vertices of $`R`$ in increasing clock magnitude into successive full blocks of size $`b=\lceil5n/y\rceil`$, with a possibly shorter remainder. Condition on the unordered sets. For each full block, the earlier blocks make a fixed contribution to $`2nZ_i`$. The internal order is uniform, so the same calculation applies with $`l=b-1`$, $`d=s`$ equal to the within-block imbalance, and a constant shift absorbed into $`c`$. Thus

```math
 Q=0.3 y^2\sum_{i\ \mathrm{in\ block}} Z_i^2
 \quad\text{satisfies}\quad
 \mathbb E Q\ge\frac{y^2b(b-1)}{80 n^2}\ge0.3,\quad
 \mathbb E Q^2\le4(\mathbb E Q)^2.
```

By Cauchy–Schwarz,

```math
 1-\mathbb E e^{-Q}\ge\mathbb E\frac Q{1+Q}
 \ge \frac{(\mathbb E Q)^2}{\mathbb E Q+\mathbb E Q^2}\ge3/22.
```

Conditional block orders are independent and there are at least $`0.99y/5-1`$ full blocks. Since $`19/22\le e^{-1/7}`$, this proves (8).

## A damped replacement estimate

Define

```math
 \Psi(y)=\left(\prod_{i\in J}\mathop{\mathrm{sinc}}(b_i y)\right)
         \mathbb E e^{-Vy^2/2}.
```

For $`0\le y\le U`$,

```math
 |\psi(y)-\Psi(y)|\le
 0.5y\sqrt{|J|/n}\,e^{-y/51}+0.4\tau^2 y^2 e^{-y/36}+10^{-100}.
 \tag{9}
```

Indeed, outside a set of probability at most $`4n e^{-2n\tau^2}`$ all entries of $`X_R,Y_R`$ have magnitude at most $`\tau`$ by [Hoeffding's inequality](https://doi.org/10.1080/01621459.1963.10500830) conditional on the corresponding $`U_i`$. For a vector $`z`$ between them, $`y|z_i|\le1`$ so the product $`f(z)=\prod\cos(y z_i)`$ satisfies

```math
 |f(z)|\le e^{-y^2\|z\|^2/2},\qquad
 \|\nabla f(z)\|\le y^2\|z\| e^{U^2\tau^2/2-y^2\|z\|^2/2}
 \le 1.1y e^{-y^2\|z\|^2/3}.
```

The last bound uses $`\max_{r\ge0}r e^{-r^2/6}=\sqrt{3/e}`$. The cosine product on $`J`$ is $`y`$-Lipschitz by viewing it as the characteristic function of a sign sum and applying Cauchy–Schwarz. For every $`z`$ on the segment,

```math
 \|z\|^2\ge 0.9\|Z\|^2-9\eta^2,\qquad
 e^{-y^2\|z\|^2/3}\le1.01 e^{-0.3y^2\|Z\|^2}.
```

Combining the two gradients, replacing $`X`$ by $`Y`$ costs at most $`1.52 y\|X-Y\| e^{-0.3y^2\|Z\|^2}`$ outside the exceptional set, since $`1.01\sqrt{1+1.1^2}\lt1.52`$. Average using Cauchy–Schwarz, (6) and (8) at $`\sqrt2 y`$. This gives the first term of (9) since $`1.52\sqrt{1.2/12}\lt0.5`$ and $`72/\sqrt2\lt51`$.

For the remaining replacement, include the $`h`$ coin coefficients $`1/(2n)`$ with $`Y_R`$. Since $`0\le e^{-v^2/2}-\cos v\le v^4/8`$ for $`|v|\le1`$, telescoping the product gives a bound

```math
 \frac18 y^4\tau^2 V e^{U^2\tau^2/2-y^2V/2}
 \le 0.3 y^2\tau^2 e^{-y^2V/3}.
```

Using the previous segment estimate at $`Y_R`$ and (8) gives the second term. The exceptional event contributes at most four times its probability. Averaging the factors on $`J`$ gives the stated independent sinc product.

By (9), $`1-\mathop{\mathrm{sinc}}(v)\le v^2/6`$, and the frequency bounds, the error in replacing (1) by

```math
 I_0=\int_0^U y^2\mathop{\mathrm{sinc}}(ay)\Psi(y)\,dy
```

is bounded by

```math
 10^{-25}+3\cdot51^4\sqrt{|J|/n}
 +9.6\cdot36^5\tau^2+10^{-100}U^3+U^5/(120n^2)
 \lt3\cdot10^{-7}.
 \tag{10}
```

## A radial lower bound

By the segment estimate and (8) at $`U`$,

```math
 \Pr(V\lt 2\cdot10^{-6})
 \le e^{200/3}\mathbb E e^{-U^2 V/3}\le2e^{-200}.
```

This event costs less than $`10^{-50}`$ in $`I_0`$. On its complement extend the integral for fixed $`V=v`$ to infinity at cost at most $`\int_U^\infty y^2 e^{-10^{-6}y^2}\,dy\lt10^{-30}`$. The full integral is nonnegative. As in the angular note, by the three-dimensional Gaussian Fourier integral it equals

```math
 L(v)=\sqrt{\pi/2}\,v^{-3/2}
 \mathbb E\exp\left(-\frac{|a e+\sum_{i\in J}b_i S_i|^2}{2v}\right).
 \tag{11}
```

Here $`e`$ is a fixed unit vector and $`S_i`$ are independent uniform directions on the unit sphere. Indeed a sphere of radius $`b`$ projects onto a uniform interval of half-width $`b`$. Integrating the Gaussian Fourier transform in polar coordinates and averaging the directions gives (11).

Write $`w=\sum_{i\in J}b_i^2\le250`$. By (7), $`0.0416\le\nu\le84`$. We give two lower bounds for (11), then apply them on events of controlled probability.

### Two spherical caps

Let $`b_1,b_2`$ be the two largest half-widths, padding by zeros with independent directions. Put $`B=b_1+b_2`$. Pair descent ensures $`a\le B+\tau`$ because omitted widths are at most $`\tau/2`$. Take $`r=0.6\min(1,a/B)`$ for $`B\gt0`$, and $`r=0`$ otherwise. Condition $`S_1,S_2`$ independently on the spherical cap $`e\cdot S_i\le1-2r`$. The joint probability is $`(1-r)^2\ge4/25`$ and each conditional mean is $`-re`$. Hence the conditional mean square in (11) is

```math
 w+a^2-2arB+2r^2 b_1 b_2\le w+2\tau .
```

For $`a\le B`$ use $`2b_1b_2\le B^2/2`$. For $`a\gt B`$ first take $`a=B`$ in this estimate, then use $`a^2-B^2\le2\tau`$. Jensen's inequality now gives

```math
 L(v)\ge\frac4{25} v^{-3/2} e^{-(w+2\tau)/(2v)}.
 \tag{12}
```

### Many uniform terms

When $`w\ge4/3`$ and $`v\ge0.025`$, we show

```math
 L(v)\gt0.17 z^{-3/2},\qquad z=v+w .
 \tag{13}
```

Use the integral for $`L(v)`$ and multiply it by $`z^{3/2}`$. Up to $`\pi`$ all sinc factors are nonnegative. On $`[0,2/\sqrt z]`$ use $`\mathop{\mathrm{sinc}}(b_i y)\ge e^{-b_i^2 y^2/5}`$ and $`\mathop{\mathrm{sinc}}(ay)\ge1-y^2/6`$. The former follows from $`1-u^2/6\ge e^{-u^2/5}`$ for $`0\le u\le1`$ by differentiating the logarithms. Substituting $`r=y\sqrt z`$, this gives at least

```math
 \int_0^2 r^2(1-r^2/8)e^{-r^2/2}\,dr
 \ge468068/675675\gt0.69
```

by the degree-five lower Taylor polynomial in $`r^2/2`$.

Between $`\pi`$ and $`2\pi`$ the negative part of $`\mathop{\mathrm{sinc}}(ay)`$ is at most $`1/4`$ by $`|\sin u|\le u-\pi`$ for $`\pi\le u\le4`$ and $`|\sin u|\le1`$ thereafter. Each other sinc is at most $`e^{-b_i^2 y^2/6}`$ by Euler's product. Thus the scaled cost there is at most

```math
 \frac{z^{3/2}}4 e^{-\pi^2v/3}\int_\pi^\infty y^2 e^{-zy^2/6}\,dy
 \le \frac\pi4\left(3\sqrt z+\frac9{\pi^2\sqrt z}\right)
  e^{-\pi^2 z/6-\pi^2v/3}\lt0.34.
```

Past $`2\pi`$, use $`|\mathop{\mathrm{sinc}}(u)|\le(y/2)^{-4u^2/y^2}`$ for $`0\le u\le y/2`$, as in the angular note. This follows from the Gaussian upper bound through $`\pi`$ and the decrease of $`(\log u)/u^2`$ thereafter. Also $`e^{-vy^2/2}\le e^{-2\pi^2v}(2\pi/y)^{4\pi^2v}`$ by $`r^2\ge1+2\log r`$. Thus the scaled tail costs at most

```math
 z^{3/2}e^{-2\pi^2v}
 \int_{2\pi}^\infty (2\pi/y)^{4\pi^2v} y^2 (2/y)^{4w}\,dy
 = z^{3/2} e^{-2\pi^2v}
    \frac{(2\pi)^3\pi^{-4w}}{4w+4\pi^2v-3}
 \lt0.17 .
```

Both cost bounds decrease in each of $`v,w`$ from $`v=0.025,w=4/3`$. Subtracting them from $`0.69`$ proves (13).

### Averaging over the variance

Set $`L_*(v)=L(v)`$ for $`v\ge 2\cdot10^{-6}`$, and zero below this cutoff. By (7), the second-moment inequality and Markov give, for $`0\lt r\lt1\lt s`$,

```math
 \Pr(r\nu\le V\le s\nu)\ge (1-r)^2/4-4/s^2 .
 \tag{14}
```

If $`w\ge4/3`$, use $`r=0.61,s=15`$ for $`\nu\le0.2`$ and $`r=1/8,s=7`$ otherwise. In the first case the event in (14) has probability above $`0.02`$, with $`V\ge0.025`$ and $`V+w\le253`$ there. In the second it has probability above $`0.1`$, with $`V\ge0.025`$ and $`V+w\le838`$. Equation (13) therefore gives $`\mathbb E L_*(V)\gt6\cdot10^{-7}`$ in both cases.

Suppose $`w\le4/3`$. By (12), $`L(v)`$ is bounded below by

```math
 f(v)=0.16v^{-3/2}e^{-0.667/v}.
```

For $`\nu\ge0.2`$ take $`r=1/4,s=8`$ in (14). The probability exceeds $`0.078`$ and $`f(v)\gt9\cdot10^{-6}`$ throughout $`[0.05,672]`$ by checking the endpoints. Thus again $`\mathbb E L_*(V)\gt6\cdot10^{-7}`$.

For smaller $`\nu`$, use the linear lower bound
$`L_*(v)\ge0.0004(v-0.0375)`$ on $`[0,8]`$.
Indeed the right side is nonpositive through $`0.0375`$. From there to $`0.16`$ the function $`f`$ is convex, since $`15v^2/4-5cv+c^2\ge0`$ with $`c=0.667`$. Its tangent at $`0.04`$ has slope exceeding $`0.0004`$ and is positive at $`0.0375`$. From $`0.16`$ through 8 the minimum is at an endpoint and exceeds $`0.0064`$. Hence (7) gives

```math
 \mathbb E L_*(V)
 \ge0.0004\left(\nu-0.0375-\frac{\mathbb E V^2}{8}\right)
 \ge0.0004(\nu-0.0375-\nu^2/2)\gt10^{-6}
```

using $`0.0416\le\nu\le0.2`$. All cases yield $`I_0\gt5\cdot10^{-7}`$ after allowing for truncation. Equation (10) finishes the central comparison and the induction.
