# The exceptional vertex and the cost of its common neighbors

**Partial theorem for [Erdős problem 1033](https://www.erdosproblems.com/1033).** In the [unequal endpoint reduction](witnesses.md), we locate a vertex with many exceptional neighbors. We can require it to have many such neighbors on **both** sides if its degree is below a cutoff. We bound its degree by accounting for the common neighbors on an exceptional edge. At one end of the range the bound also produces a larger independent set.

## Notation

Use $`K,B,S,H,U,Z`$ from [the witness estimates](witnesses.md). In particular $`K`$ is the maximum class, $`B`$ the class of vertices of value $`P`$ adjacent to a maximum, $`ij`$ the selected top edge with $`i\in K,j\in B`$, $`S=N(j)\cap K`$, $`U=N(S)`$ and $`H`$ the complement of $`U\cup\{Z\}`$. We use positive adjacency for support. Let
```math
 \alpha=\nu(K),\quad \beta=\nu(B),\quad
 G=P-L,\quad J=M-P,\quad t=(P+L)/2,
 \quad z_\pi=C/T,\quad \Sigma=r\delta-eM .
```
Here $`\beta`$ denotes the mass of the second class alone. Write $`D,p`$ for the ordinary degrees $`(Wx)_i,(Wx)_j`$, $`X=x_Z`$ and $`\epsilon=X-(D+p-1)`$. Recall $`x(S)\gt\epsilon`$, $`x(B)\gt\epsilon`$, $`S\subseteq H`$, $`B\subseteq U`$ and $`p-X\le x(H)\le1-D`$.

## Choosing the exceptional vertex

There is a vertex $`u\in H`$ missing $`S\cup B`$ such that
```math
 V=\{v\in H: W_{uv}\gt0,\ q_v+q_u\gt M+L\}
 \quad\text{satisfies}\quad
 \sum_{v\in V}W_{uv}x_v\gt x(B). \tag{1}
```
If $`q_u\le t`$, it must also satisfy
```math
 E=\{w\in U\setminus\{Z\}:W_{uw}\gt0,\ q_w+q_u\gt P+L\},
 \qquad \sum_{w\in E} W_{uw}x_w\gt x(S). \tag{2}
```

For the proof, take all vertices in $`H`$ missing $`B`$ with $`q\le t`$ that fail (2). Move them to the side containing $`U\setminus\{Z\}`$ before filling out the two sides with copies of $`Z`$ as in [the two-sided count](both-parts.md#proof-by-signed-counts). The remaining set $`H'`$ still contains all neighbors of $`j`$ off $`Z`$, so $`x(H')\ge p-X`$, and it contains $`S`$. The degree cap on the second side holds since $`t\lt P`$.

On that side no two moved vertices form an exceptional edge since $`2t=P+L`$. Their exceptional degrees are at most $`x(S)`$ by construction. For an old vertex in $`U\setminus\{Z\}`$, all exceptional neighbors miss a fixed neighbor in $`S`$, so their mass is at most $`1-x(H')-D\le\epsilon`$. On the first side, an element of $`H'`$ seeing some vertex in $`B`$ has exceptional degree at most $`\epsilon`$ in $`H'`$ by the top edge through that vertex and a member of $`S`$. There are no exceptional edges through $`Z`$ on either side.

If every remaining vertex missing $`B`$ has exceptional degree at most $`x(B)`$ in $`H'`$, the signed count applies unchanged. The two disjoint sets of missing pairs are from $`S`$ to the second side and from $`H'\setminus S`$ to $`B`$. Thus the mean would be at most $`1/2`$. Some remaining vertex therefore has the required property, which implies (1) even in the original $`H`$.

One consequence of (2) is
```math
 x(S)+x(B)+\frac{1+1/v}{1+\lambda}\,(\nu(S)-C)
 \lt 1-p\qquad(q_u\le t). \tag{3}
```
Here $`v=T/\lambda`$ as in the witness estimates. On each sampled triangle with maximum in $`S`$ and no $`Z`$, the other positions lie in $`U`$ and have values strictly between $`L,P`$ summing to $`P+L`$. At least one has value at most $`t`$ and so is outside $`B\cup E`$. This supplies $`\nu`$-mass at least $`\nu(S)-C`$, with $`x`$-mass as in (3) by the price bound $`T`$. All these sets fit inside $`U\setminus\{Z\}`$ of mass at most $`1-p`$.

## A bound using only degree gaps and masses

For this $`u`$ set $`g=q_u-L`$. Define
```math
 a_0=\pi(S)+e-z_\pi-2(\alpha-C)/T,\qquad
 R=\Sigma-G\alpha/T .
```
Then
```math
 R\ge0,\qquad R\ge \min(g,J)\min(a_0,\pi(B)) . \tag{4}
```
If $`g\le J`$, there is a stronger statement. The set $`S\cup V`$ is independent, and
```math
\begin{aligned}
 R&\ge g\min(a_0,\max(\pi(B),\pi(V))),
 \\ \pi(V)&\gt \frac{(1+\lambda)x(B)-1/3+\nu(S)}{\lambda},
 \\ (1+\lambda)(x(S)+x(B))
 &\lt \lambda(1-r)+1/3-\frac{2/3-M}{v}.
\end{aligned} \tag{5}
```
In particular (4) excludes the range $`g\ge J`$ whenever $`R\lt J\min(a_0,\pi(B))`$. A separate lower bound valid in both ranges is
```math
 q_u\ge 1-T(1-r)+(T\pi-\nu)(K\cup B)-\delta+Te. \tag{6}
```
Indeed $`u`$ misses $`S\cup B`$ and the mass of $`K\setminus S`$ under $`T\pi-\nu`$ is at most $`\delta-Te`$.

To prove the independent set assertion, $`g\le J`$ forces every element of $`V`$ to have $`q\gt P`$. Such a vertex misses every maximum. An edge in $`V`$ would give a forbidden triangle with $`u`$ by (1). Put $`A=S\cup V`$. Then $`\nu(A)\le1/3`$ by the sampled triangles. Any vertex of $`A`$ misses $`A`$, so
```math
 T\pi(A)-\nu(A)\le T(1-r)+M-1.
```
Using $`x(V)\gt x(B)`$ gives the last two lines of (5).

## Proof of the gap bounds

Define
```math
 I=\int(P-q)_+\,d\pi.
```
We have $`I\ge G\alpha/T`$. The position at $`Z`$ contributes $`G C/T`$. The paired positions on sampled triangles with a maximum and no $`Z`$ have total $`P-q`$ exactly $`G`$ per pair. Their measure is counted under $`\nu`$, which is bounded by $`T\pi`$. More generally for $`0\le d\le G`$,
```math
 I\ge d\,\pi(q\le P-d)+(G-d)z_\pi
       +(G-2d)_+\frac{\alpha-C}{T}. \tag{7}
```
This follows by splitting the integrand at $`d`$ and applying the same argument to the excess.

For any root $`a`$, with $`w=W_{a\cdot}`$,
```math
 \Sigma=M-r-Jr
 = I+\int (1-w)(M-\max(q,P))\,d\pi
       -\int w(q-P)_+\,d\pi. \tag{8}
```
Use $`a=i`$ first. This vertex misses every point with $`q\gt P`$, proving $`\Sigma\ge I`$ and hence $`R\ge0`$. If $`u`$ has no neighbor with $`q\gt P`$, use $`a=u`$ and the fact that it misses $`B`$ to get $`\Sigma\ge I+J\pi(B)`$. This proves (4) in that case, and (1) then forces $`g\gt J`$.

Otherwise let $`P+f`$ be the highest value among neighbors of $`u`$, where $`0\lt f\le J`$. Write $`b_1=\int_{q\gt P} W_{u\cdot}\,d\pi`$. Equation (8) with $`i`$ and with $`u`$ gives, respectively,
```math
 \Sigma\ge I+(J-f)b_1,\qquad
 \Sigma\ge I+J\pi(B)-f b_1.
```
Thus $`\Sigma\ge I+(J-f)\max(\pi(B),b_1)`$. If $`g\le J`$, apply (8) with $`i`$ to the full support $`V`$, all of value greater than $`P`$, to get $`\Sigma\ge I+(J-f)\pi(V)`$ as well.

Take a neighbor attaining $`P+f`$. This neighbor belongs to $`H`$ since it misses all maxima and is distinct from $`Z`$. Put $`d=g+f-J`$. We have $`d\gt0`$ by (1) and the choice of the highest neighbor. Also $`d\le G`$ by the top edge sum. All common neighbors have value at most $`P-d`$ by the triangle bound. Since both endpoints miss $`S`$, their common support has $`\pi`$-mass at least $`\pi(S)+e`$. From (7),
```math
 I\ge G\alpha/T+d a_0.
```
Combine this with (8). When $`g\le J`$, the two coefficients $`d,J-f`$ sum to $`g`$, giving (5). When $`g\gt J`$ use $`d\ge f`$ if $`a_0\ge0`$. If $`a_0\lt0`$, (4) is automatic. This proves both bounds.

These are restrictions on the surviving counterexample. We have not shown that all parameter ranges are impossible. No independent review or Lean verification.
