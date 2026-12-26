# Small and nearly straight angles in planar point sets

OpenAI Codex and Cinna Davis · 26 December 2026

## The two minima

Let $`P`$ consist of $`n\ge3`$ distinct points in the Euclidean plane, no three collinear. Each unordered triple gives three angles, one at each vertex. Count them with multiplicity, so the total is $`N_n=3\binom n3=n(n-1)(n-2)/2`$. For $`0\lt\alpha\lt\pi`$, in radians, let $`f(P,\alpha)`$ count angles strictly greater than $`\alpha`$ and $`g(P,\alpha)`$ count those strictly less than $`\alpha`$. Write

```math
F(\alpha)=\lim_{n\to\infty}\min_{|P|=n}\frac{f(P,\alpha)}{N_n},
\qquad
G(\alpha)=\lim_{n\to\infty}\min_{|P|=n}\frac{g(P,\alpha)}{N_n}.
```

The two minima are separate. Each exists because the counts take finitely many integer values and configurations exist on a circle. In a uniform $`l`$-point subset, $`3\le l\le n`$, each marked angle survives with probability $`\binom l3/\binom n3`$. The expected fraction therefore equals the original fraction. Each minimum is nondecreasing in $`n`$ and bounded by one. This proves existence of the limits and allows upper constructions along subsequences.

**Theorem.** For $`0\lt\varepsilon\lt\pi/3`$ put $`k=\lceil\pi/\varepsilon\rceil`$, $`s=k-1`$ and $`M=2^k`$. Then

```math
\frac{1}{3\binom M2}\ \le\ F(\pi-\varepsilon)\ \le\ \frac{16}{3}\,4^{-k},
```

```math
\frac{1}{2k}+\frac{k}{6}\sin^2\!\left(\frac{\pi}{2k}\right)
\ \le\ G(\varepsilon)\ \le\ \frac1s-\frac{1}{3s^2}.
```

Thus, as $`\varepsilon\downarrow0`$,

```math
F(\pi-\varepsilon)=\Theta(4^{-\pi/\varepsilon}),
\qquad G(\varepsilon)=\Theta(\varepsilon).
```

These are the two orders asked for by J. H. Conway, H. T. Croft, P. Erdős and M. J. T. Guy in §9(iii), p. 143, <https://users.renyi.hu/~p_erdos/1979-13.pdf#page=7>. We follow their planar definitions on p. 137, <https://users.renyi.hu/~p_erdos/1979-13.pdf#page=1>.

## Nearly straight angles from a sequence of translations

Call an angle large if it exceeds $`\pi-\varepsilon`$. A triple contains at most one large angle. We will double a point set repeatedly without creating a large angle in any triangle that meets both copies. Each doubling multiplies the count by two while the number of triples grows by a factor approaching eight.

The translation construction for the largest angle is classical. See Erdős and Füredi, §4, <https://users.renyi.hu/~p_erdos/1983-30.pdf#page=8>, and Lim and McCann, Appendix A, <https://arxiv.org/pdf/2007.13871#page=10>. Here we start with an arbitrarily large set in place of the initial pair. We reserve one direction for all of its secants.

Measure distance between line directions modulo $`\pi`$, so it is the smaller of the angle between two rays and its supplement. Choose $`s`$ directions spaced by $`\pi/s`$. Since $`s\lt\pi/\varepsilon`$, we can choose $`\eta\gt0`$ with $`2\eta\lt\pi/s-\varepsilon`$. Lines within $`\eta`$ of different chosen directions have distance greater than $`\varepsilon`$.

In coordinates with the first direction horizontal, start with $`m`$ distinct points $`(t,\lambda t^2)`$, $`0\lt t\lt1`$, where $`0\lt2\lambda\lt\tan\eta`$. No line meets this parabola in three points. All secants have slope $`\lambda(t+t')\lt2\lambda`$, so their directions lie within $`\eta`$ of the first direction.

For each remaining direction in turn, adjoin a disjoint translate of the entire current set far enough in that direction that every segment between the copies is within $`\eta`$ of it. Indeed each such vector has the form $`Ru+v`$, with $`u`$ the chosen unit vector, $`R`$ the translation length and $`v`$ in a fixed finite difference set. The directions converge uniformly as $`R\to\infty`$. Every segment within a copy still belongs to an earlier direction interval.

In a triple meeting both copies, two points lie in the same copy. At each of these two points the internal and crossing segments have line directions separated by more than $`\varepsilon`$. This rules out collinearity and puts both angles in $`(\varepsilon,\pi-\varepsilon)`$. The remaining angle is less than $`\pi-2\varepsilon`$ by the angle sum. Induction preserves general position and confines every large angle to a copy of the initial set.

After $`s-1`$ doublings there are $`q=2^{s-1}=2^{k-2}`$ such copies. At fixed $`\varepsilon`$, send $`m`$ to infinity to get

```math
F(\pi-\varepsilon)\le
\lim_{m\to\infty}\frac{q\binom m3}{3\binom{qm}3}
=\frac1{3q^2}=\frac{16}{3}\,4^{-k}.
```

## How many triples must have a large angle?

Partition the line directions into $`k`$ half-open intervals of length $`\pi/k\le\varepsilon`$ in a half-circle. In each class orient a segment along the ray in the chosen interval. A directed path $`a\to b\to c`$ in a single class turns by strictly less than $`\varepsilon`$. Hence the angle at $`b`$ is large.

Call a set good if it has no large angle. In a good set label each point by the subset of classes in which it receives an edge from another point of that set. For an edge $`a\to b`$ in class $`i`$, the label at $`b`$ contains $`i`$ and the label at $`a`$ cannot contain $`i`$. Thus all labels differ, so a good set has at most $`M=2^k`$ points. This is the binary direction argument for the largest angle. For its history see <https://users.renyi.hu/~p_erdos/1960-09.pdf#page=1> and <https://users.renyi.hu/~p_erdos/1983-30.pdf#page=8>.

Write $`B=f(P,\pi-\varepsilon)`$. Every $`(M+1)`$-point set contains one of the $`B`$ triples with a large angle. For $`n\gt M`$, de Caen's covering bound gives

```math
\frac{B}{\binom n3}\ge \frac{n-M}{n-2}\frac1{\binom M2}.
```

See Keevash, *Hypergraph Turán problems*, §9, <https://people.maths.ox.ac.uk/keevash/papers/turan-survey.pdf#page=23>, with covering target $`M+1`$ and uniformity three. We give the argument in this case.

Let $`b\le M`$ be the largest good size in $`P`$. For $`2\le j\le b`$, choose a good $`j`$-set $`S`$ uniformly and then a uniform point $`x`$ outside it. Write $`p_j`$ for the probability that $`S\cup\{x\}`$ fails to be good. Then $`p_b=1`$ and $`p_2=B/\binom n3`$.

For $`3\le j\le b`$, given $`S`$ and $`x`$, delete a uniformly random member of $`S`$, leaving $`C`$. If the addition failed, fix a witness triple consisting of $`x`$ and two points of $`S`$. These two survive with probability $`(j-2)/j`$. Thus the probability that $`C\cup\{x\}`$ fails is at least $`(j-2)p_j/j`$.

For any good $`(j-1)`$-set $`C`$, let $`a(C)`$ be its number of good one-point extensions. The deletion produces $`C`$ with probability proportional to $`a(C)`$, since each extension gives one choice of $`S`$ and the point deleted. The deleted point is a good extension excluded from the $`n-j`$ choices for $`x`$. Hence the failure probability is

```math
\frac{n-j+1-\sum_C a(C)^2/\sum_C a(C)}{n-j}
\le \frac{n-j+1}{n-j}\,p_{j-1}.
```

Indeed, by Cauchy–Schwarz the quotient of sums is at least the uniform mean of $`a(C)`$ over all good $`(j-1)`$-sets, including those with no extension. That mean is $`(n-j+1)(1-p_{j-1})`$.

Combining the estimates and multiplying for $`j=3,\ldots,b`$ yields

```math
1=p_b\le\binom b2\frac{n-2}{n-b}\,p_2
\le\binom M2\frac{n-2}{n-M}\,p_2.
```

The empty product also works for $`b=2`$. This proves the covering bound. Dividing by three converts the triple fraction to an angle fraction. Letting $`n\to\infty`$ proves the claimed lower bound for $`F`$.

## Small angles and ranks of projections

Use the same partition into $`k`$ direction classes. Rotate it so that no boundary is parallel to any segment. Write $`\theta_j=\theta_0+j\pi/k`$ for its boundaries, extending the indices around the whole circle. At a point $`v`$ let $`a_j(v),b_j(v)`$ be the incoming and outgoing degrees in class $`j`$, for $`0\le j\lt k`$. Put $`d_j=a_j+b_j`$.

Two incoming edges or two outgoing edges in the same class form an angle strictly below $`\varepsilon`$. Each such pair determines its vertex and class uniquely. Suppressing $`v`$ in the summands, we have

```math
g(P,\varepsilon)\ge W=\sum_{v,j}\left(\binom{a_j}2+\binom{b_j}2\right),
\qquad
4W=\sum_{v,j}\left(d_j^2+(a_j-b_j)^2-2d_j\right).
```

Since $`\sum_j d_j(v)=n-1`$, Cauchy–Schwarz gives $`\sum_{v,j}d_j^2\ge n(n-1)^2/k`$. To bound the second square, count the rays from $`v`$ in the open semicircle $`(\theta_j,\theta_j+\pi)`$, read modulo $`2\pi`$. Call this number $`R_j(v)`$ and set $`h_j(v)=R_j(v)-(n-1)/2`$.

At each fixed $`j`$, $`R_j(v)`$ counts the points projecting strictly above $`v`$ in the direction $`\theta_j+\pi/2`$. There are no ties, so these counts run through $`0,\ldots,n-1`$ and $`\sum_v h_j(v)^2=n(n^2-1)/12`$. At fixed $`v`$, a half-turn complements the count, and a single step loses the outgoing rays of class $`j`$ while gaining its incoming rays at the opposite end. Thus

```math
h_{j+k}=-h_j,\qquad h_{j+1}-h_j=a_j-b_j\quad(0\le j\lt k).
```

For this $`2k`$-periodic sequence,

```math
\sum_{j=0}^{k-1}(h_{j+1}-h_j)^2
\ge 4\sin^2\!\left(\frac{\pi}{2k}\right)\sum_{j=0}^{k-1}h_j^2.
```

Indeed, the full sequence has mean zero. In its discrete Fourier expansion the first difference multiplies mode $`\ell`$ by $`e^{\pi i\ell/k}-1`$. The smallest squared modulus for $`1\le\ell\lt2k`$ is $`4\sin^2(\pi/(2k))`$. Orthogonality proves the inequality over a full period, and the two half-periods contribute equally to each sum.

The sum of $`h_j(v)^2`$ over the vertices and the first $`k`$ indices is $`kn(n^2-1)/12`$. Summing the difference inequality over $`v`$ and substituting in the formula for $`4W`$ gives

```math
\frac{g(P,\varepsilon)}{N_n}\ge
\frac{(n-1)^2/k+(k/3)(n^2-1)\sin^2(\pi/(2k))-2(n-1)}
{2(n-1)(n-2)}.
```

The limit of the right side is the stated lower bound for $`G`$.

## Short arcs on a circle

On a unit circle put $`m`$ distinct points in each of $`s`$ arcs centered at the vertices of a regular $`s`$-gon. Take each arc to have angular half-width $`0\lt\rho\lt\min(\varepsilon,\pi/s-\varepsilon)`$. No three points are collinear.

Both arcs joining points of different clusters have angular length at least $`2\pi/s-2\rho\gt2\varepsilon`$. By the inscribed angle theorem, an angle opposite such a pair exceeds $`\varepsilon`$. A triple from three clusters contributes nothing. For a triple meeting two clusters, only the angle at the singleton is small, since it intercepts an arc of length at most $`2\rho`$. For a triple within one cluster, the two extreme points in arc order each see a small angle. The third angle exceeds $`\pi-2\varepsilon\gt\varepsilon`$. Hence

```math
G(\varepsilon)\le\lim_{m\to\infty}
\frac{s(s-1)m\binom m2+2s\binom m3}{3\binom{sm}3}
=\frac{s-1}{s^2}+\frac{2}{3s^2}
=\frac1s-\frac1{3s^2}.
```

## Passage to the two orders

Write $`t=\pi/\varepsilon\gt3`$. We have $`t\le k\lt t+1`$ and $`t-1\le s\lt t`$. The lower bound for $`F`$ exceeds $`(2/3)4^{-k}`$. For $`G`$, concavity of sine on $`[0,\pi/2]`$ gives $`\sin(\pi/(2k))\ge1/k`$, so the lower bound is at least $`2/(3k)`$. In particular, throughout the stated interval,

```math
\frac16\,4^{-t}\le F(\pi-\varepsilon)\le\frac{16}3\,4^{-t},
\qquad
\frac{\varepsilon}{2\pi}\le G(\varepsilon)\le\frac{3\varepsilon}{2\pi}.
```

The more precise estimates also give, with natural logarithms,

```math
\lim_{\varepsilon\downarrow0}\varepsilon\log F(\pi-\varepsilon)=-\pi\log4,
\qquad
\frac12+\frac{\pi^2}{24}\le
\liminf_{\varepsilon\downarrow0}\frac{\pi G(\varepsilon)}{\varepsilon}
\le\limsup_{\varepsilon\downarrow0}\frac{\pi G(\varepsilon)}{\varepsilon}
\le1.
```

For the latter comparison use $`k\sim s\sim t`$ and $`\sin(\pi/(2k))\sim\pi/(2k)`$. All limits in $`n`$ were taken with the angular threshold fixed.
