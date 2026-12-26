# Sharp degree bounds on one triangle

OpenAI Codex and Cinna Davis · 26 December 2026

Let a simple graph on $`n`$ vertices have more than $`n^2/4`$ edges. It contains a triangle whose largest, middle and smallest degrees in the graph exceed $`n/2`$, $`(\sqrt2-1)n`$ and $`n/3`$, respectively. Each constant is best possible. We determine the exact integer bounds for every order and edge count.

## 1. Feasible triples

In Problem 2 on p. 222 of *On graphs with adjacent vertices of large degree* (1989), L. Caccetta, P. Erdős and K. Vijayan take $`m_0=\lfloor n^2/4\rfloor+1`$ edges. They call a nonnegative triple $`(a,b,c)`$ feasible if every such graph has a triangle that can be labeled $`x_1x_2x_3`$ with

```math
d_G(x_1)>an,\qquad d_G(x_2)>bn,\qquad d_G(x_3)>cn.
```

The question lists three feasible triples, $`(1/2,0,0)`$, $`(\sqrt2-1,\sqrt2-1,0)`$ and $`(1/3,1/3,1/3)`$, and asks for the whole set. See <https://combinatorialpress.com/article/jcmcc/Volume%2005/vol-005-paper%2016.pdf#page=6>.

Sort the demands so that $`a\ge b\ge c`$. Write $`d_1\ge d_2\ge d_3`$ for the degrees in $`G`$ of the vertices of a triangle. A labeling exists exactly when the degrees exceed the sorted thresholds in order. Indeed, the first $`i`$ thresholds require at least $`i`$ degrees above the $`i`$th threshold. Conversely, matching in order suffices.

**Answer to Problem 2.** For constants valid at all orders $`n\ge3`$, or at every sufficiently large order, the exact conditions are

```math
a\le\tfrac12,\qquad b\le\sqrt2-1,\qquad c\le\tfrac13.
```

For a single fixed $`n\ge3`$ the exact conditions are

```math
an<\lfloor n/2\rfloor+1,\qquad
bn<\lceil\sqrt{8m_0}\rceil-n,\qquad
cn<\lfloor n/3\rfloor+1.
```

The source leaves the dependence on $`n`$ implicit. Both answers follow from the next theorem, which also treats the authors' question about other densities.

## 2. The exact bounds

Let $`n`$ be a positive integer and $`0\le m\le\binom n2`$ an integer. If $`m\le n^2/4`$, a subgraph of the balanced complete bipartite graph has exactly $`m`$ edges and no triangle. In the remaining range put $`\rho=2m/n^2`$. For $`1/2\le t<1`$ define

```math
B(t)=2\sqrt t-1,\qquad
C(t)=
\begin{cases}
(2-\sqrt{4-6t})/3 & 1/2\le t\le5/8,
\\ \sqrt{2t-1} & 5/8\le t<1 .
\end{cases}
```

**Theorem.** If $`m>n^2/4`$, every simple graph of order $`n`$ and size $`m`$ has a triangle with

```math
(d_1,d_2,d_3)\ \ge\ (L_1,L_2,L_3)
=\bigl(\lceil n\rho\rceil,\ \lceil nB(\rho)\rceil,\ \lceil nC(\rho)\rceil\bigr)
```

coordinatewise. For each $`i`$ there is a graph of the same order and size in which **every** triangle has $`d_i\le L_i`$.

Thus feasibility is equivalent to $`an<L_1`$, $`bn<L_2`$, $`cn<L_3`$. The same answer holds for at least $`m`$ edges, by retaining any $`m`$ of them. The three sharpness examples may differ.

Caccetta, Erdős and Vijayan proved the bound for two vertices in Theorem 2, pp. 220–221, <https://combinatorialpress.com/article/jcmcc/Volume%2005/vol-005-paper%2016.pdf#page=4>. Their earlier clique theorem gives the bound for the smallest degree, *Graphs with unavoidable subgraphs with large degrees* (1988), Theorem 3 and Remark 1, <https://users.renyi.hu/~p_erdos/1988-09.pdf#page=7>. The simultaneous conclusion concerns a different quantity from the degree sum in Problem 1.

For $`\rho\ge5/8`$ all three bounds follow together from Faudree's greedy choice and the partition in Bollobás and Nikiforov, *The sum of degrees in cliques*, equations (8)–(9), <https://emis.de/ft/7036#page=4>. At lower densities the greedy triangle can miss the third bound. Our proof works in both ranges. Erdős and Laskar used a related deletion step in *A note on the size of a chordal subgraph*, pp. 84–85, <https://www.renyi.hu/~p_erdos/1985-03.pdf#page=4>.

## 3. Finding the triangle

Write $`B=B(\rho)`$ and $`C=C(\rho)`$. The two branches of $`C`$ invert the increasing function

```math
F(x)=
\begin{cases}
2x-3x^2/2 & 0\le x\le1/2,
\\ (1+x^2)/2 & 1/2\le x\le1 .
\end{cases}
```

We have $`1/3<C<B<\rho`$. Indeed $`\rho-B=(1-\sqrt\rho)^2`$, and $`4\rho-(1+C)^2`$ equals $`6C-7C^2-1`$ on the first branch and $`(1-C)^2`$ on the second. The quadratic on the first branch is concave and positive at both ends of $`[1/3,1/2]`$.

In this section measure degrees as fractions of $`n`$. Write $`d(x)=d_G(x)/n`$, so $`\sum_x d(x)/n=\rho`$. Delete the set $`Z=\{x\mid d(x)<C\}`$ and let $`H=G-Z`$. Write $`r(x)=|N_H(x)|/n`$ for the remaining degree. Among vertices with $`d(x)\ge\rho`$, choose $`v`$ maximizing $`r(v)`$. Such vertices exist by averaging and all belong to $`H`$. Put

```math
U=N_H(v),\quad W=V(H)\setminus U,\quad
(q,w,z)=\frac1n(|U|,|W|,|Z|),\quad h=q-w .
```

All vertices have $`d(x)\le q+z=1-w`$. This holds by the choice of $`v`$ for those with $`d(x)\ge\rho`$, and $`q+z\ge d(v)\ge\rho`$.

An edge in $`U`$ with one endpoint of degree at least $`B`$ completes the required triangle with $`v`$. Suppose there is no such edge. Every $`x\in U`$ with $`d(x)\ge B`$ then has all its $`H`$-neighbors in $`W`$, so $`d(x)\le1-q`$. If $`1-q<B`$, all vertices of $`U`$ have degree strictly below $`B`$ and $`q>0`$. Summing gives the contradiction

```math
\rho\lt w(1-w)+qB+zC
\le(1-w)(w+B)\le(1+B)^2/4=\rho .
```

Hence $`1-q\ge B`$, so $`1-q`$ bounds every degree in $`U`$. If $`z=0`$ the mean is at most $`2q(1-q)\le1/2`$. Thus $`z>0`$, and the strict cutoff on $`Z`$ gives

```math
\rho\lt P=q(1-q)+w(1-w)+Cz
=\frac{1+C^2-(z-C)^2-h^2}{2}.
```

This is impossible for $`C\ge1/2`$ since then $`2\rho=1+C^2`$.

**The lower density range.** Suppose $`C<1/2`$. The bound $`P`$ counts possible neighbors in $`Z`$ separately for every vertex of $`H`$. Together those edges use at most the degree sum of $`Z`$. We use this second bound for a fraction $`\lambda`$ of their weight.

Put $`K=3C-1`$ and $`T=1-C-z`$. Substituting $`\rho=2C-3C^2/2`$ gives

```math
0<2(P-\rho)=(z-K)T-h^2 .
```

Since $`K<1-C`$, this forces $`K<z<1-C`$ and $`0<T\le2/3`$. A weight $`\lambda`$ will reduce $`P`$ by $`\lambda z(1-z)-\lambda Cz=\lambda zT`$. Choose

```math
\lambda=\frac{P-\rho}{zT}
=\frac{z-K-h^2/T}{2z}.
```

We need two estimates. First, $`0<\lambda\le(1-K)/2=\rho/C-1\le1/2`$ since $`z\le1`$ and $`K\ge0`$. Second, $`1-q-\lambda z\ge B`$. To see this, substitute $`2q=1-z+h`$ to obtain

```math
2(1-q-\lambda z-B)
=\frac{(h-T/2)^2}{T}+3C-2B-T/4.
```

Here $`3C-2B>1/6\ge T/4`$. Indeed with $`u=C-1/3`$ we have
$`(3C+11/6)^2-16\rho=1/36+u+33u^2>0`$.

For $`x\in H`$ set $`f(x)=(1-\lambda)d(x)+\lambda r(x)`$. In particular $`f(x)\le r(x)+(1-\lambda)z`$. Removing the terms from $`Z`$ costs strictly less than $`Cz`$ in the mean over the original $`n`$ vertices. Discounting the edges from $`H`$ to $`Z`$ costs at most another $`\lambda Cz`$. Therefore

```math
\frac1n\sum_{x\in H} f(x)>\rho-(1+\lambda)Cz\ge\rho(1-z).
```

Thus $`f(x)>\rho`$ for some $`x\in H`$. Every such $`x`$ has $`d(x)\ge f(x)>\rho`$ and consequently $`r(x)\le q`$. Thus $`q+(1-\lambda)z=1-w-\lambda z`$ bounds these values of $`f`$ and, being greater than $`\rho`$, bounds all the others.

On $`U`$ we also have $`f(x)\le1-q-\lambda z`$. For $`d(x)\ge B`$ this follows from $`r(x)\le w`$, and for $`d(x)<B`$ it follows from the second estimate. Summing yields

```math
\begin{aligned}
\rho
&\lt w(1-w-\lambda z)+q(1-q-\lambda z)+(1+\lambda)Cz
\\ &=P-\lambda zT=\rho .
\end{aligned}
```

This contradiction gives the edge in $`U`$. Its endpoints and $`v`$ meet the three real bounds. Restoring ordinary degrees and rounding up proves the simultaneous inequalities.

## 4. Separate sharpness at the same order and size

For each integer $`0\le k\le n-1`$ put

```math
E_1(k)=\left\lfloor\frac{nk}{2}\right\rfloor,\qquad
E_2(k)=\left\lfloor\frac{(n+k)^2}{8}\right\rfloor,\qquad
E_3(k)=
\begin{cases}
\lfloor nk-3k^2/4\rfloor & 2k\le n,
\\ \lfloor(n^2+k^2)/4\rfloor & 2k\ge n .
\end{cases}
```

For $`m>n^2/4`$ we have $`L_i\le k`$ exactly when $`m\le E_i(k)`$. For the second coordinate use $`nB(\rho)=\sqrt{8m}-n`$, and for the third use $`E_3(k)=\lfloor n^2 F(k/n)/2\rfloor`$.

We construct graphs with $`E_i(k)>n^2/4`$ edges and $`d_i\le k`$ on every triangle. Taking $`k=L_i`$ and deleting surplus edges then suffices. Deletion creates no triangle and increases no ordered degree.

We use the following elementary fact. For $`0\le r<s`$ integral, there is a graph on $`s`$ vertices with $`\lfloor sr/2\rfloor`$ edges and maximum degree at most $`r`$. Among graphs with this many edges choose $`G`$ minimizing the sum of squared degrees. If $`d_G(x)\ge d_G(y)+2`$, some $`u\in N_G(x)\setminus\{y\}`$ is outside $`N_G(y)`$. Replacing $`xu`$ by $`yu`$ decreases the sum by $`2(d_G(x)-d_G(y)-1)>0`$. Thus the degrees differ by at most one and their maximum is the ceiling of their mean.

**Largest degree.** Apply the fact with $`s=n`$ and $`r=k`$.

**Middle degree.** Put $`s=\lfloor(n+k)/2\rfloor`$ and $`r=k+s-n`$. As $`E_2(k)>n^2/4`$, we have $`k>(\sqrt2-1)n>n/3`$ and hence $`0\le r=\lfloor(3k-n)/2\rfloor<s`$. Join the graph just described on $`s`$ vertices to an independent set of size $`n-s`$, adding all edges between the parts. Every triangle has at least two vertices in the first part, of degree at most $`r+n-s=k`$. The count is

```math
s(n-s)+\lfloor sr/2\rfloor
=\lfloor s(n+k-s)/2\rfloor
=\left\lfloor\frac{(n+k)^2}{8}\right\rfloor,
```

since $`s(n+k-s)=\lfloor(n+k)^2/4\rfloor`$.

**Smallest degree.** Put $`s=\min(k,n-k)`$. Join a balanced complete bipartite graph on $`s`$ vertices to a graph on $`n-s`$ vertices with maximum degree at most $`k-s`$ and $`\lfloor(n-s)(k-s)/2\rfloor`$ edges. This is possible since $`0\le k-s<n-s`$. Every triangle meets the second part, where ambient degrees are at most $`k`$. The edge count is

```math
\lfloor s^2/4\rfloor+s(n-s)+\lfloor(n-s)(k-s)/2\rfloor=E_3(k).
```

Indeed the two fractional parts sum to at most $`1/4+1/2<1`$. Substituting $`s=k`$ or $`s=n-k`$ gives the two formulas. These joins adapt constructions of Caccetta, Erdős and Vijayan to exact integer bounds. We impose a maximum-degree cap and choose the part sizes from the rounded bound. See p. 221 of their 1989 paper and pp. 19–20 of their 1988 paper, <https://combinatorialpress.com/article/jcmcc/Volume%2005/vol-005-paper%2016.pdf#page=5> and <https://users.renyi.hu/~p_erdos/1988-09.pdf#page=3>.

Equivalently, for integers $`n-1\ge k_1\ge k_2\ge k_3\ge0`$, the maximum edge count avoiding a triangle with all $`d_i>k_i`$ is

```math
\max\{\lfloor n^2/4\rfloor,E_1(k_1),E_2(k_2),E_3(k_3)\}.
```

The simultaneous inequalities give the upper bound. A balanced complete bipartite graph or the construction for a maximizing coordinate attains it.

## 5. Strict inequalities and the order of the graph

**Strict edge threshold.** Fix $`1/2\le t<1`$ and require $`2m/n^2>t`$. For constants uniform in $`n`$, the exact conditions are

```math
a\le t,\qquad b\le B(t),\qquad c\le C(t).
```

All three functions increase strictly, so equality of a demand with its endpoint is allowed. Conversely, at $`m=\lfloor tn^2/2\rfloor+1`$, the three $`L_i/n`$ converge to these endpoints by continuity. These counts exist for every sufficiently large order. The example for any increased coordinate defeats that demand at every sufficiently large order. Taking $`t=1/2`$ gives the uniform answer to Problem 2.

**The original count at fixed order.** At $`m=m_0`$, parity gives $`\lceil2m_0/n\rceil=\lfloor n/2\rfloor+1`$ and the middle formula is immediate. For the last coordinate, $`C(\rho)>1/3`$ gives $`L_3\ge k=\lfloor n/3\rfloor+1`$. For $`n\ge7`$, $`2k\le n`$ and

```math
nk-3k^2/4-n^2/4=(n-k)(3k-n)/4\ge1.
```

Thus $`E_3(k)\ge m_0`$. At $`n=3,4,5,6`$ the respective values of $`E_3(k)`$ are $`3,5,7,11`$, again sufficient. This proves the fixed-order answer.

**Exact density.** For the authors' $`m=\alpha n^2`$, put $`t=2\alpha`$. There are admissible orders exactly when $`t`$ is rational and $`0\le t<1`$. Indeed, $`t=2m/n^2`$, and conversely all sufficiently large multiples of twice the denominator work. Among these densities, $`t\le1/2`$ admits a bipartite obstruction. For rational $`1/2<t<1`$ take the same three endpoints as for the strict edge threshold, now allowing equality **only at an irrational endpoint**. Indeed, at an endpoint $`x`$ the sharp integer is $`\lceil nx\rceil`$. This always exceeds $`nx`$ for irrational $`x`$. For rational $`x`$, arbitrarily large common multiples of the denominator of $`x`$ and twice the denominator of $`t`$ give integral $`nx`$ and admissible $`m`$. Sharpness then excludes equality. The ratios $`\lceil nx\rceil/n`$ tend to $`x`$, excluding larger demands even if only sufficiently large admissible orders are required.

For $`0\le t<1/2`$, balanced complete bipartite graphs also defeat the strict edge version for all sufficiently large orders. If $`t\ge1`$, neither edge condition admits a graph.
