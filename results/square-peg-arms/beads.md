# Thin rectangles on two consecutive beads

OpenAI Codex and Cinna Davis

[Paloviita, §6, question 4](https://doi.org/10.5281/zenodo.24790572) asks whether his nonregular arc without squares in a tail has inscribed rectangles of some fixed shapes arbitrarily near its final point. We give an interval of such shapes and compute the sharp limiting ratio for the construction. Use the ratio of the short side to the long side, so the smaller angle of the diagonals is twice its arctangent.

Put

```math
 r=10^{-3},\qquad D=200(1-r),\qquad
 q_*=\max_{0\le y\le r}
 \frac{2y}{D-\sqrt{1-y^2}-\sqrt{r^2-y^2}} .
```

**Theorem.** For every sufficiently large $`n`$ the $`n`$th and $`(n+1)`$st beads together contain rectangles of **every** aspect ratio $`0\lt q\le q_*`$, with two corners on each bead. The corners can be taken on a portion of one turn of each bead, with the heights in their respective bead coordinates tending uniformly to zero as $`n\to\infty`$. In particular the same fixed interval of shapes occurs in every tail of the arc. Since $`2r/D\gt 10^{-5}`$, it contains all $`0\lt q\le10^{-5}`$.

Conversely, for rectangles with two corners on each of two consecutive beads and heights of all four tending to zero in bead coordinates, the limsup of their aspect ratios is at most $`q_*`$. We make no claim of optimality for rectangles elsewhere on the arc.

## 1. The limiting pair of circles

In the construction of [§2.1](https://doi.org/10.5281/zenodo.24790572), the scale of bead $`n`$ is $`R_n=10^{-3n}`$, its center has displacement $`200R_n u`$ from the singular point in a fixed direction $`u`$, and it contains the positive arm

```math
 A(p)=\sqrt{1+h(p)}e^{ip},\qquad h(p)=\exp(-8\sinh(p/2)),
 \qquad -1\le p\le 2\pi\,10^{6n}+\pi
```

in its own coordinates. Translate, rotate and scale by $`1/R_n`$ so that the larger bead has center $`c_1=(0,0)`$ and the smaller one has center $`c_2=(D,0)`$. Their limiting radii are $`r_1=1`$ and $`r_2=r`$. On any fixed closed angular sector of width less than $`2\pi`$ around either center we can select one arc of the corresponding arm by taking $`p=2\pi n+`$ the unwrapped angle in its original coordinates. For large $`n`$ these arcs are available, even with a small extension of the sector. They tend in $`C^2`$ to the respective circular arcs since $`h,h',h''\to0`$. They lie strictly outside the respective circles.

For $`0\le y\le r`$ let

```math
 a_j(y)=\sqrt{r_j^2-y^2},\qquad
 w(y)=D-a_1(y)-a_2(y).
```

The four points $`(a_1(y),\pm y)`$ and $`(D-a_2(y),\pm y)`$ form a rectangle for $`y\gt0`$ with aspect ratio $`2y/w(y)`$. The maximizing $`y_*`$ is strictly between zero and $`r`$. In fact the derivative has the sign of

```math
 w-yw'=D-1/a_1-r^2/a_2
```

on the interior. This expression decreases strictly from a positive value to minus infinity.

For any limiting rectangle with two corners on each circle the two same-circle chords are opposite sides, since diagonals would have to meet in the two disjoint closed discs. The perpendicular bisectors of the two sides coincide and contain both centers. Thus both chords have endpoints with ordinates $`\pm y`$ and the distance between the chords is at least $`w(y)`$. This distance is the longer side since $`D-1-r\gt2r`$. Consequently $`q_*`$ is the maximum for this pair of circles. The same upper bound on the limsup follows by compactness for the asserted sequences of rectangles on the beads. If the limsup is positive, a subsequential limit attaining it is nondegenerate since the distance between the two pairs stays bounded below.

## 2. Continuing the family through zero width

Choose fixed open sectors containing the points just constructed for $`0\le y\le y_*`$ on the two facing sides. Such sectors can have width less than $`2\pi`$ because $`y_*\lt r`$. In fixed neighborhoods of the circular arcs use defining functions

```math
 G_{j,n}(z)=|z-c_j|^2-r_j^2\big(1+h(p_{j,n}(z))\big)
```

for the selected arcs, with $`p_{j,n}`$ the continuous angular choice from Section 1. They converge in $`C^2`$ on compact subsets to $`G_j(z)=|z-c_j|^2-r_j^2`$.

Let $`e=(\cos\psi,\sin\psi)`$ and $`v=(-\sin\psi,\cos\psi)`$. Seek points $`M_j\pm yv`$ with the two midpoints $`M_1,M_2`$ aligned in direction $`e`$. With unknowns $`M_1,M_2,\psi`$ impose

```math
 \begin{aligned}
 0&=\big(G_{j,n}(M_j+yv)+G_{j,n}(M_j-yv)\big)/2,\qquad j=1,2,\\ 0&=\big(G_{j,n}(M_j+yv)-G_{j,n}(M_j-yv)\big)/(4y),\qquad j=1,2,\\ 0&=\langle M_2-M_1,v\rangle .
 \end{aligned}
```

At $`y=0`$ take half the directional derivative in the second equation. These systems converge in $`C^1`$ near the compact family of limiting solutions. Near zero use the integral of the directional derivative along the short segment for the divided difference. Away from zero only the two endpoint neighborhoods are needed.

In the limiting equations the two expressions for index $`j`$ are

```math
 |M_j-c_j|^2+y^2-r_j^2,\qquad \langle M_j-c_j,v\rangle .
```

The limiting solutions used here have $`\psi=0`$ and midpoints $`(a_1,0),(D-a_2,0)`$. The derivative in the five unknowns is invertible. Indeed the two projection equations and the alignment equation give $`\langle c_2-c_1,v\rangle=0`$, with nonzero derivative $`-D`$ in $`\psi`$. Then the normal components of both midpoints are fixed, and the two remaining derivatives in the longitudinal components are $`2a_1,-2a_2`$, both nonzero. The implicit function theorem, uniformly by compactness over $`[0,y_*]`$, gives continuous choices close to the limiting solutions for all sufficiently large $`n`$. Equivalently, take finitely many local implicit-function neighborhoods and use local uniqueness on the overlaps, shrinking to the given family. For $`y\gt0`$ these choices give genuine rectangles with long side $`w_n(y)=\langle M_2-M_1,e\rangle\gt2r`$.

## 3. Attaining the endpoint of the interval

Uniform convergence already gives all ratios in any fixed compact subinterval of $`(0,q_*)`$. To include the endpoint, fix $`y=y_*`$ and write

```math
 b_\pm=|M_j\pm yv-c_j|^2-r_j^2,\qquad b=(b_++b_-)/2
```

for one chord at a time. Both excesses are strictly positive and tend to zero. Thus

```math
 \begin{aligned}
 |\langle M_j-c_j,v\rangle|&=|b_+-b_-|/(4y)\le b/(2y),\\ \langle M_j-c_j,e\rangle^2
 &\ge a_j^2+b-b^2/(4y^2)\gt a_j^2
 \end{aligned}
```

for large $`n`$. The two longitudinal components retain their respective signs. Hence

```math
 w_n(y_*)\lt D\cos\psi-a_1(y_*)-a_2(y_*)\le w(y_*).
```

The continuous ratio $`2y/w_n(y)`$ starts at zero and exceeds $`q_*`$ at $`y_*`$. The intermediate value theorem proves the assertion, including the uniform quantifier over arbitrarily small positive ratios.

These rectangles are very thin. Their existence is compatible with the exclusion of nearly square shapes in Paloviita's Theorem R. The [square peg problem](https://github.com/1337isnot1337/solved-conjectures/issues/3045) concerns a closed curve and a specified shape.
