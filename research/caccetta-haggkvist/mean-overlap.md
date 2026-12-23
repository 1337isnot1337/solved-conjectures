# Directed triangles and second neighbors from mean overlap

Let $G$ be a nonempty finite oriented graph, with no loops, parallel arcs or opposite arcs. Write $n$ for its order, $e$ for its number of arcs and $d\ge 1$ for its minimum outdegree. Write $a_v,b_v,s_v$ for the outdegree, indegree and number of vertices at directed distance **exactly two** from $v$. Put $`H_u=\{u\}\cup N^+(u)`$ and count

```math
P_v=\sum_{\{u,w\}\subseteq N^+(v)} |H_u\cap H_w|,
\qquad P=\sum_v P_v.
```

Each unordered pair of distinct successors contributes its intersection size once per common predecessor. The [triangle case of Caccetta–Häggkvist (#302)](https://github.com/1337isnot1337/solved-conjectures/issues/302) asks for a directed triangle when $n\le 3d$. [Sullivan (#1663)](https://github.com/1337isnot1337/solved-conjectures/issues/1663) asks for a vertex with $s_v\ge b_v$ in every source-free orientation. A source itself satisfies the inequality if present.

**Theorem.** If $P\le e\lfloor d^2/4\rfloor$, then

- $`\sum_v(s_v-b_v)\ge 0`$, so some vertex satisfies Sullivan's inequality $s_v\ge b_v$.
- If $n\le 3d$, there are at least $`\lceil n(\lceil d/2\rceil+1)/6\rceil`$ directed triangles, counted up to cyclic rotation.

For example, if every outdegree is $r$ and $n=3r$ with $r\ge2$, it suffices that the mean intersection size over all the pairs above is at most $(r+1)/2$. Indeed $`P/e\le(r^2-1)/4\le\lfloor r^2/4\rfloor`$. Neither conclusion needs a minimum indegree assumption. The overlap condition is an extra hypothesis. Both unrestricted problems remain open here.

## Counting two-step paths

Choose a set $A$ of successors of $v$. Put $`S=\sum_{u\in A}|H_u|`$ and let $Q$ be the sum defining $P_v$ restricted to pairs from $A$. For each vertex $y$ let $t_y$ count the sets $H_u$, $u\in A$, containing it. Then $`\sum_y t_y=S`$ and $`\sum_y\binom{t_y}{2}=Q`$.

For any integer $k\ge1$ put $D=\binom{k+1}{2}$. For every integer $t\ge0$,

```math
kt-\binom{t}{2}
= D-\frac{(t-k)(t-k-1)}{2}
\le D.
```

The left side vanishes at zero. Summing gives the classical Dawson–Sankoff union bound in counting form, before optimization over $k$ (see [Yang, Alajaji and Takahara, Section 2.1.1](https://arxiv.org/pdf/1710.07576#page=7)).

```math
kS-Q\le D\left|\bigcup_{u\in A} H_u\right|\le D(a_v+s_v).
\tag{1}
```

Indeed $v$ is absent by orientation, and taking all successors gives exactly the union of the first and second neighborhoods.

For a triangle count, separate the $b_v$ predecessors of $v$. At each such $y$, bound the summand by $kt_y$ instead. Every occurrence there is a path $`v\to u\to y`$ closed by $`y\to v`$, since $y$ cannot itself be a successor. Let $T_v(A)$ count these triangles. There are at most $n-1-b_v$ other possible vertices, so

```math
kS-Q\le D(n-1-b_v)+kT_v(A).
\tag{2}
```

This keeps the multiplicity of paths ending at each predecessor. Merely forcing the union to meet the predecessors would give just one triangle.

## Summing before rounding

Take all successors at each vertex. Set $`M=\sum_u b_u(1+a_u)`$, the sum of the values of $S$, and let $T$ be the number of directed triangles. Each triangle is counted at its three vertices. Since both degree sums equal $e$, summing (1) and (2) gives, for $R=kM-P-2De$,

```math
D\sum_v(s_v-b_v)\ge R,
\qquad
3kT\ge R+D\bigl(3e-n(n-1)\bigr).
\tag{3}
```

Now $M\ge(d+1)e$. With $k=\lceil d/2\rceil$ this yields

```math
R\ge k(d-k)e-P=\lfloor d^2/4\rfloor e-P.
```

Under the theorem's hypothesis this is nonnegative. If $n\le3d$ then $3e\ge3nd\ge n^2$, giving $T\ge Dn/(3k)$. This proves both claims.

There is also a lower bound on the number $W$ of Sullivan witnesses. Write $b$ for the minimum indegree. Each witness contributes at most $n-1-d-b$ to the surplus, since the first and second neighborhoods are disjoint and exclude their center. Every other vertex contributes at most $-1$. Thus

```math
(n-d-b)W\ge n+\lceil R/D\rceil.
\tag{4}
```

## A triangle test at one vertex

On $3r$ vertices with minimum outdegree at least $r\ge2$, take any vertex $v$ of indegree at least $r$. Such a vertex exists by averaging. Suppose **some** $r$ successors have mean closed intersection at most $(r+1)/2$. Use these as $A$. With $k=\lceil r/2\rceil$, we have

```math
S\ge r(r+1),\qquad
Q\le r(r^2-1)/4\le rk(r-k),\qquad
kS-Q\ge 2rD.
```

Equation (2) now gives at least $`\lceil(k+1)/2\rceil`$ triangles through $v$, including at least **19** for $r=73$. The repository's [deficient-vertex criterion](https://github.com/1337isnot1337/solved-conjectures/blob/28328e8583185b3f38cab3461e26904882330fcc/results/caccetta-haggkvist/README.md) assumes minimum indegree at least $r-1$ and controls the deficient vertices. The present test uses one indegree and a local overlap bound.

**Example.** On residues modulo 219, take steps $j$ if $3\nmid j$ and $-j$ otherwise for $1\le j\le73$. Redirect the arcs from 74 and 75 into 76 to destinations 148 and 149 respectively. This preserves all outdegrees and creates no opposite arcs. The minimum indegree drops to 71. The indegree of 0 is 73 and its mean intersection is $85848/2628=98/3$. Taking $k=34$ in (2) gives at least $`\lceil11545/34\rceil=340`$ triangles through 0. Direct counting gives 1,801, including $`0\to1\to3\to0`$.

## Quantitative second-neighborhood bounds

For a vertex of outdegree $m\ge2$, suppose every successor has outdegree at least $h-1$ and the mean closed intersection among its successors is at most $c$. With all successors selected, $S\ge mh$ and $Q\le c\binom m2$. Hence (1) gives

```math
s_v\ge\left\lceil\frac{kmh-c\binom m2}{\binom{k+1}2}\right\rceil-m.
\tag{5}
```

For comparison, Cauchy–Schwarz gives union size at least $`S^2/(S+2Q)`$ by summing squared multiplicities. This is at least $`mh^2/(h+(m-1)c)`$ for $h\ge1$. The integer bound (5) improves two of the rounded values below.

| $h$ | $c$ | $m=73$ | $m=74$ | $m=75$ | Values of $k$ in order |
| ---: | ---: | ---: | ---: | ---: | --- |
| 74 | 5 | 852 | 851 | 850 | 5, 5, 6 |
| 74 | 36 | 77 | 76 | 75 | 36, 36, 37 |

These are lower bounds on $s_v$. The Cauchy–Schwarz row for $c=5$ is 849, 850, 850. With outdegrees 73 to 75 and indegrees at most 75, the local cap 36 everywhere proves Sullivan's inequality at **every** vertex.

For an irregular family meeting even the first row, use vertices in $`\mathbb F_p^2`$ for any prime $p\ge79$. From $x$ add $(j,j^2)$ for $1\le j\le a_x$, choosing any $a_x$ in $`\{73,74,75\}`$. The first 73 translations already give indegree 73 everywhere and at most two further translations can enter a vertex. Opposite steps are impossible since $j^2\ne -j^2$. Two distinct translates of the full parabola meet in at most one point. Indeed the nonzero difference $(i-j,i^2-j^2)$ fixes $i-j$ and then $i+j$. Each closed neighborhood lies in such a translate.

**Averaged version.** With outdegrees 73 to 75, the weaker requirement

```math
P\le 36\sum_v\binom{a_v}{2}
```

suffices for at least one witness, with no indegree bound. The right side is at most $`36\cdot37e=e\lfloor73^2/4\rfloor`$. This average weights each center by its number of pairs.

**Example with two failures.** Start with the order-219 graph above **before** redirecting the arcs. Write $B$ for the original successors of 0. Add two vertices $x,y$ and a set $Z$ of 73 vertices. Send every original vertex to both $x,y$, omitting just $`0\to y`$. Send $x,y$ to all of $Z$, and each vertex of $Z$ to all of $B$. Add no other arcs.

This source-free orientation has all three outdegrees 73, 74 and 75. The mean at both $x$ and $y$ is 73, since the successors have identical open neighborhoods. They have just 73 second neighbors against indegrees 219 and 218. Yet the overall mean is $27028542/804751\lt36$. With $n=294$, $e=21899$, $M=1663085$, $P=27028542$ and $k=33$, equation (3) gives total surplus at least 5,852. Since $b=2$, (4) gives at least 29 witnesses. Direct enumeration gives 292.

## Scope and checks

[Sullivan's conjecture as studied by Ai et al.](https://doi.org/10.1002/jgt.23050) compares second neighbors with **indegree**. [OpenAI's theorem 173](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/docs/173.md) compares with **outdegree**, so it already implies existence in every nonempty oriented graph with equal indegree and outdegree at each vertex. The estimates here apply directly to irregular graphs under the indicated overlap hypotheses. Neither estimate uses Seymour's theorem.

Run `python3 research/caccetta-haggkvist/check_mean_overlap.py` at the repository root. The [checker](check_mean_overlap.py) computes intersections and counts paths separately, checks both examples and the table, and tests all labeled 2-outregular orientations on six vertices. These are checks of a written proof, with no Lean verification or claim of priority.
