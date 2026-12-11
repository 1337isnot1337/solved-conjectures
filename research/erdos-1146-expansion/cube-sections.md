# Binary digit changes and expansion by 3-smooth numbers

**Partial result on [Erdős #1146](https://www.erdosproblems.com/1146).** Put $`p=\log_2 3`$. For every odd $a$, the binary expansions of $`a,3a,\ldots,3^{m-1}a`$ have at least a constant times $m^p$ digit changes in total, uniformly in $a\ge1$. We prove a local version in the lowest digits. It implies a lower bound of order $k^{p-2}$ for expansion by 3-smooth numbers modulo $2^k$. The exponent $p-2$ is negative. The conjecture asks for a positive constant.

[Jessica Liu, Theorem 8](https://aixiv.online/abs/2612.03224) gives the exponent $3/2$ for $a=1$. Liu describes the triangles traced by constant runs and points out the exponent $`\log_2 3`$ in the carry-free analogue (Remark 28). Here the small residues give disjoint triangles on one plane. We use the fact that the corresponding **cubes** remain disjoint on every parallel plane. An integral of their section areas picks out exactly the exponent $`\log_2 3`$.

## The rectangle estimate

Write $`\|x\|`$ for the distance to the nearest integer. Let $b,c\ge2$ be coprime integers, $`\theta=\log_b c`$, and let $a$ be a positive integer with $`b\nmid a`$. For each integer $H\ge1$ take $`M=\lceil 512H/\theta\rceil`$. Then

```math
F=\#\left\{(h,j):1\le h\le H,\ 0\le j\lt M,\quad
\left\|\frac{ac^j}{b^h}\right\|\ge\frac{1}{4bc}\right\}
\ \ge\ \frac{190}{2+7\theta/4}\,H^p.
```

The exponent $p$ is the same for all these bases. In particular $F\ge32H^p$ for $`(b,c)=(2,3)`$.

### 1. A disjoint family of triangles

Use coordinates $x,y,z$ with $x+y+z=0$ and measure area by projection to the $xy$-plane. A grid point is $`(x,y)=(-h,j\theta)`$. Whenever the distance at a grid point in the rectangle is strictly below $1/4$, let $m$ be the unique nearest integer to $`ac^j/b^h`$ and record the rational number $`\xi=mb^h/c^j`$. Keep one copy of each distinct $\xi$.

For nonzero $\xi$, write it in lowest terms. Let $u$ be the largest integer at most $H$ such that $b^u$ divides its numerator and $v$ the least nonnegative integer such that its denominator divides $c^v$. For zero take $`(u,v)=(H,0)`$. Coprimality gives

```math
\xi c^j/b^h\in\mathbb Z
\quad\Longleftrightarrow\quad h\le u,\quad j\ge v
\qquad(1\le h\le H,\ j\ge0).
```

Here $u\ge1$ and $v\lt M$. Since $`b\nmid a`$, we have $`|a-\xi|\ge c^{-v}`$. Define

```math
A=-u,\qquad B=v\theta,\qquad C=\log_b(4|a-\xi|),\qquad
r=-A-B-C.
```

The triangle belonging to $\xi$ consists of the points with $`x\ge A,\ y\ge B,\ z\ge C`$ on our plane. The recording point satisfies $z\gt C$, so $r\gt0$. Moreover $`A+r=-B-C\le-\log_b4\lt0`$, hence $r\le H$. Every grid point of the triangle with $z\gt C$ has nearest integer $`\xi c^j/b^h`$ with error strictly below $1/4$.

The triangles have disjoint interiors. If two interiors met, taking $x$ and $y$ to be the larger of their respective lower bounds would give a grid point with $z$ strictly above both lower bounds. The two different records would give different nearest integers there.

Write $L=M\theta$ and $`D=[-H,0]\times[0,L]`$. The area in $D$ missed by the triangles is at most $\theta F$. In fact each grid point outside the count $F$ covers its whole cell $`[-h,-h+1]\times[j\theta,(j+1)\theta]`$ by its triangle. Moving across this cell multiplies $`b^{x+y}|a-\xi|`$ by at most $bc$.

We also have

```math
\sum_\xi r\le H+F.
```

Bases with $v=0$ have total length at most $H$ by disjointness. For each other triangle take the integer $x$ in $`[A,A+r)`$ on its base $y=B$. There are at least $r$ such points. Their nearest integers are indivisible by $c$, by minimality of $v$. In row $v-1$ the corresponding values have distance at least $3/(4c)$ from the integers, so are counted by $F$. No point is charged twice, by uniqueness in row $v$.

### 2. The section identity

Above each triangle put the axis-parallel cube

```math
[A,A+r]\times[B,B+r]\times[C,C+r].
```

These cubes have disjoint interiors. For two triples of lower bounds, the sum of the three coordinatewise maxima is nonnegative by disjointness of the plane interiors. Neither triple dominates the other since each sum is negative. One triple therefore exceeds the other in just one coordinate. In that coordinate the excess is at least the side length of the other cube, proving separation.

On $x+y+z=t$ for $t\ge0$, the projected section area of a cube of side $r$ is

```math
f_r(t)=\tfrac12\left((r+t)^2-3t^2+3(t-r)_+^2-(t-2r)_+^2\right),
\qquad w_+=\max(w,0).
```

This follows by inclusion-exclusion on the three upper bounds after translating the lower corner to zero. In particular $`f_r(0)=r^2/2`$ and $f_r(t)=0$ for $t\ge2r$. The key identity is

```math
\int_0^\infty (f_r(t)-f_r(0))t^{p-3}\,dt
=\frac{(2^p-3)r^p}{p(p-1)(p-2)}=0.
```

Indeed, integrate twice by parts. The difference is $O(rt)$ near zero and constant at infinity, the derivative is continuous and compactly supported, and $1\lt p\lt2$. The second derivative is $-2$ on $`(0,r)`$, $1$ on $`(r,2r)`$ and zero thereafter.

### 3. Controlling the last row

Let $`S(t)=\sum_\xi f_r(t)`$. The sections all satisfy $`-H\le x\le0,\ y\ge0`$. Write $U(t)$ for the sum of their areas above $y=L$. The areas inside $D$ sum to at most $HL$ by disjointness. At zero they sum to at least $`HL-\theta F`$. Consequently

```math
S(t)-S(0)\le\theta F+U(t)-U(0).
```

For each cube, the change in section area, even when restricted to $y\gt L$, has absolute value at most $`\min(2rt,r^2)`$. At fixed $x$ the allowed interval in $y$ from the two $z$ bounds translates by $t$ before intersecting the fixed $y$ bounds. Its symmetric difference has length at most $2t$.

Only cubes with $`B\lt L\lt B+r`$ contribute to $U$. For $s=H/2^i$ with $i\ge0$, those with $`s/2\lt r\le s`$ have disjoint original triangles of area greater than $s^2/8$ in a strip of area $2Hs$ around $y=L$. There are at most $16H/s$ of them. As $2^{1-p}=2/3$,

```math
\sum_{B\lt L\lt B+r}r^p\le48H^p.
```

Integrating the variation bound, splitting at $t=r$, gives

```math
\int_0^\infty |U(t)-U(0)|t^{p-3}\,dt
\le 96H^p\left(\frac1{p-1}+\frac1{2-p}\right).
```

### 4. The count

Sum the section identity over all records. On $`0\lt t\lt1`$ the increase is at most $`2t(H+F)`$ by the base bound. On $`1\le t\lt2H`$ use the last-row estimate. On $t\ge2H$ all sections vanish. Thus

```math
\frac{(HL-\theta F)(2H)^{p-2}}{2-p}
\le \frac{2(H+F)}{p-1}+\frac{\theta F}{2-p}
+96H^p\left(\frac1{p-1}+\frac1{2-p}\right).
```

Multiply by $2-p$. Since $`(2-p)/(p-1)\lt1`$, $2^{p-2}=3/4$, $L\ge512H$ and $H^{p-2}\le1$, we get

```math
384H^p\le194H^p+(2+7\theta/4)F.
```

This proves the rectangle estimate.

## Digit changes

In this section $b=2$, $c=3$. Number the bits from zero, insert a zero below the units bit and pad by zeros above. A change at position $h-1$ occurs exactly when the fractional part of $`a3^j/2^h`$ is in $`[1/4,3/4)`$. This also works at $h=1$ by the padding convention.

From a pair counted by $F$, double the fraction modulo one until it reaches this interval. This takes at most three doublings. Before the distance reaches $1/4$ it doubles each time. If the first hit is exactly $3/4$, one more doubling gives $1/2$, and that endpoint could first have arisen after three steps only from distance $1/32$, below $1/24$. We never have to pass the units bit since the numerator is odd. At most four pairs give the same change in the same row.

Thus in the first $M$ rows there are at least $8H^p$ changes in the lowest $H$ positions. Taking $`H=\lfloor mp/512\rfloor`$ for sufficiently large $m$ proves the claim in the introduction. Replacing $a$ by $`3^u a`$ allows any starting row $u\ge0$.

## One distribution for every nonzero frequency

Take $`q=2^k`$, $k\ge1$. Write $S_q$ for the residues of zero and all $`2^i3^j\le q`$ with $i,j\ge0$. There is a probability distribution $w$ on $S_q$ for which

```math
\sum_s w_s\bigl(1-\cos(2\pi \alpha s)\bigr)\gg k^{p-2}
```

simultaneously for every nonzero frequency $`\alpha=a/2^d`$ in lowest terms, $1\le d\le k$. In particular, every subset $X$ of the cyclic group, of density $\beta$, satisfies

```math
|X+S_q|-|X|\gg q\beta(1-\beta)k^{p-2}.
```

To see this, first assign mass one to $`2^{d-1}`$ for each $d$ with $`k-d\lt512`$. Its cost $`1-\cos(2\pi\alpha s)`$ at that denominator is 2.

Group the remaining $d$ by the largest power of two $H$ at most $`\min(d,(k-d)/512)`$. In one such group, each $d$ is in $`[H,2H)`$ or $`(k-1024H,k-512H]`$. Use every pair

```math
i\in\bigcup_{d\text{ in group}}\{d-H,\ldots,d-1\},
\qquad 0\le j\lt\lceil512H/p\rceil .
```

There are $O(H^2)$ pairs, each giving an allowed shift $`s=2^i3^j`$ because $`jp\lt512H`$. Assign mass $H^{-p}$ per pair, adding masses on coincidences. For each frequency in this group the pairs with $i=d-h$ include at least $32H^p$ of cost at least $`1-\cos(2\pi/24)`$ by the rectangle estimate. Thus each frequency gets at least a fixed positive total cost. The total mass is $`O(1+\sum_H H^{2-p})=O(k^{2-p})`$ by the geometric series. Normalize to obtain $w$.

Finally, with the Fourier transform normalized by $1/q$, Parseval gives

```math
\begin{aligned}
q^{-1}(|X+S_q|-|X|)
&\ge q^{-1}\sum_s w_s |(X+s)\setminus X|
\\ &=\sum_{\alpha\ne0}|\widehat{1_X}(\alpha)|^2
\sum_s w_s(1-\cos(2\pi\alpha s)).
\end{aligned}
```

The squared coefficients here sum to $`\beta(1-\beta)`$.

## Consequence for Schnirelmann density

Let $`A=\{0\}\cup\{2^i3^j:i,j\ge0\}`$, $`\sigma(B)=\inf_{n\ge1}|B\cap[1,n]|/n=\alpha`$ with $0\lt\alpha\lt1$, and $`C=A+(B\cup\{0\})`$. For all sufficiently large $N$ depending only on $\alpha$,

```math
\frac{|C\cap[1,N]|}{N}
\ge\alpha+c_0\alpha(1-\alpha)(\log N)^{p-2}
```

for an absolute $c_0\gt0$. Here is the transfer from the [earlier expansion note](https://github.com/1337isnot1337/solved-conjectures/blob/c68431b525b20a8c3e3fe25e4a73da8c35b051bf/docs/erdos-essential-component-research.md#a-quantitative-gain-on-every-sufficiently-long-prefix), with the new bound inserted.

Write $`E=|C\cap[1,N]|-\alpha N`$ and $`D(t)=|B\cap[1,t]|-\alpha t`$ for integers $`0\le t\le N`$. At most $E$ new points of $C$ lie outside $B$ in $`[1,N]`$. By [Tijdeman's upper gap theorem](https://www.numdam.org/item/CM_1974__28_2_159_0/), subtracting the largest 3-smooth number at most $x$ leaves $`O(x/(\log x)^\eta)`$ for some absolute $\eta\gt0$. Greedily approximate $N-t$ from below by a sum $s$ of at most a fixed $l\gt2/\eta$ elements of $A$. The remainder is $`O(N/(\log N)^2)`$, since each step while the remainder exceeds $\sqrt N$ saves a factor $`\gg(\log N)^\eta`$.

Translate $`B\cap[1,t]`$ successively by these summands, discarding points outside $B$ at each step. This loses at most $lE$ points. Combine the survivors in $`[s+1,N]`$ with the prefix up to $s$ to get

```math
0\le D(t)\le(l+1)E+O(N/(\log N)^2).
```

Choose a power of two $`N/4\lt q\le N/2`$, and identify $`X=B\cap[1,q]`$ and $`Y=(B\cap[q+1,2q])-q`$ with sets of residues. Since $q\in A$, we have $`|X\setminus Y|\le E`$. Also $`|Y|-|X|=D(2q)-2D(q)`$. A new residue of $X+S_q$ either lifts to one of the at most $E$ new points in $`[1,2q]`$ or belongs to $Y\setminus X$ by wrapping. Hence

```math
|X+S_q|-|X|\le(l+3)E+O(N/(\log N)^2).
```

If $`E\ge(1-\alpha)q/(4(l+1))`$ the result follows directly. Otherwise the bound on $D(q)$ gives $`\alpha\le|X|/q\le(1+\alpha)/2`$ for large $N$. Apply the cyclic estimate and absorb the error term. This proves the stated density gain. Its decay still allows the infimum of the prefix densities to equal $\alpha$.
