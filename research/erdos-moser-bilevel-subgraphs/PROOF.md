# The largest guaranteed bilevel subgraph

OpenAI Codex and Cinna Davis · 26 December 2026

## 1. The exact edge count

A bilevel subgraph of a finite simple undirected graph $`G`$ is a union of vertex-disjoint complete bipartite graphs. We may omit any other edges of $`G`$, including those between vertices of the same part. Isolated vertices have no effect. The empty union is allowed. We call such a union a packing and count its edges.

Erdős and Moser asked for the largest integer $`s(m)`$ such that every graph with exactly $`m`$ edges contains a bilevel subgraph with exactly $`s(m)`$ edges. See the definition on p. 127 and the last problem on p. 132 of *On the representation of directed graphs as unions of orderings* (1964), <https://users.renyi.hu/~p_erdos/1964-22.pdf#page=3> and <https://users.renyi.hu/~p_erdos/1964-22.pdf#page=8>.

Write $`\mathcal F(G)`$ for the set of attainable edge counts. Put

```math
a(G)=\max\{k:\{0,\ldots,k\}\subseteq\mathcal F(G)\},
\qquad b(G)=\max\mathcal F(G).
```

With all extrema over graphs having exactly $`m`$ edges, we have

```math
s_-(m)=\min_G a(G)
\ \le\ s(m)=\max\bigcap_G\mathcal F(G)
\ \le\ s_+(m)=\min_G b(G).
```

These distinctions matter even for a four-cycle. It has a four-edge packing, but its only three-edge subgraphs are paths on four vertices.

Use natural logarithms and put $`X=\sqrt m`$, $`h=\log X`$ and $`c=\mathrm e/\sqrt2`$.

**Theorem 1.** There are absolute constants $`C_1,C_2>0`$ such that for all sufficiently large integers $`m`$,

```math
cX(h-2\log h-C_1)
\le s_-(m)\le s(m)\le s_+(m)
\le cX(h-\log h+C_2).
```

In particular, put $`M=(\mathrm e/(2\sqrt2))\sqrt m\log m`$ and $`D_m=\sqrt m\log\log m`$. For some absolute $`0\lt c_0\le C_0`$ and every sufficiently large $`m`$, there is an integer $`k_m\ge M-C_0D_m`$ such that every graph with $`m`$ edges realizes every integer from zero through $`k_m`$. Some graph with $`m`$ edges has no packing larger than $`M-c_0D_m`$. Indeed, take $`k_m=s_-(m)`$ and use $`\log h=\log\log m-\log 2`$. Thus the deficit from $`M`$ has order $`\sqrt m\log\log m`$ for all three quantities. The bounds leave a factor of two between the coefficients of $`cX\log h`$.

Erdős and Moser already announced a lower bound of order $`\sqrt m\log m`$. The corresponding upper bound up to a constant follows immediately from the graph estimates of Block, Brânzei, Maji, Mehta, Mukherjee and Nguyen, *P₄-free Partition and Cover Numbers & Applications*, ITC 2021, pp. 16:13–16:14, <https://drops.dagstuhl.de/storage/00lipics/lipics-vol199-itc2021/LIPIcs.ITC.2021.16/LIPIcs.ITC.2021.16.pdf#page=13> and <https://drops.dagstuhl.de/storage/00lipics/lipics-vol199-itc2021/LIPIcs.ITC.2021.16/LIPIcs.ITC.2021.16.pdf#page=14>. We seek the leading constant and the loss below the leading term.

## 2. An upper bound with exactly the prescribed number of edges

We adapt the binomial count of Chung, Erdős and Spencer, [p. 97](https://fanchung.ucsd.edu/mypaps/fanpap/fc29decomposition.pdf#page=3). Optimizing the density in their biclique bound gives the leading upper constant. Keeping the dependence on the number of vertices in each biclique also gives the logarithmic correction below.

Choose a uniformly random set of $`m`$ edges on $`n`$ vertices, and put $`q=m/\binom n2`$. A prescribed set of $`s`$ edges occurs with probability at most $`q^s`$, by sampling without replacement. This includes $`s>m`$, when the probability is zero.

Take $`n=\lceil\sqrt2\,\mathrm e X\rceil+1`$, so $`q\le\mathrm e^{-2}`$. Put

```math
w=\log n-\log\log n+\log(4\mathrm e).
```

Consider a biclique with part sizes $`a,b\ge1`$ and $`k=a+b`$. A violation of $`ab\le kw/2`$ requires $`k>2w>\log n`$ for large $`n`$, since $`ab\le k^2/4`$. For each such $`k`$ the probability of a violation is at most

```math
\binom nk 2^k\exp(-kw)
\le \left(\frac{2\mathrm e n}{k}\exp(-w)\right)^k
=\left(\frac{\log n}{2k}\right)^k
\le 2^{-k}.
```

The sum over $`k\ge2`$ is less than one. In a graph with no violation, summing over disjoint bicliques gives $`b(G)\le nw/2=cX(h-\log h+O(1))`$. This proves the upper bound of Theorem 1.

## 3. A packing and the densities it controls

The main choice in the construction concerns vertices already used on a large side. We allow them to move to the small side of a later biclique. This lets us bound the density between two classes of vertices even when one class entered the packing much earlier.

For sets $`A,B`$ write $`E(A,B)`$ for the number of ordered adjacent pairs in $`A\times B`$. For nonempty sets let $`d(A,B)=E(A,B)/(|A||B|)`$. In particular $`E(A,A)`$ counts each internal edge twice.

**Sampling bound.** Choose $`t`$ distinct vertices uniformly from $`B`$, where $`1\le t\le |B|`$. If the expected number of common neighbors in $`A`$ is less than $`L`$, then

```math
d(A,B)\le (L/|A|)^{1/t}+\frac{t-1}{|B|}. \tag{1}
```

Indeed, a vertex of $`A`$ with $`s`$ neighbors in $`B`$ is common to the sample's neighborhoods with probability

```math
\frac{\binom st}{\binom{|B|}t}
\ge \left(\frac{(s-t+1)_+}{|B|}\right)^t,
\qquad x_+=\max(x,0).
```

Average over $`A`$ and use convexity to obtain (1). The sets may overlap. A sampled vertex cannot be its own neighbor.

**Preliminaries.** Delete isolates and let $`n`$ count the remaining vertices. In a rooted spanning tree of each component, group edges by the parity of the depth of their parent. Each group is a union of disjoint stars, since no child in the group is also a parent there. The larger group has at least $`(v-1)/2\ge v/4`$ edges in a component of order $`v\ge2`$. Any subset of the resulting star forest is bilevel. This proves the lower bound when $`n>10Xh`$.

Henceforth $`n\le10Xh`$. For positive integer parameters $`T,L`$ bounded by fixed powers of $`h`$, reserve a star of $`TL`$ edges and set its vertices aside. Such a star exists for large $`m`$ because the maximum degree is at least $`2m/n\ge X/(5h)`$. Keep the original $`m,X,h`$ in all estimates.

**Descending construction.** Fix a last stage $`t_0`$ with $`1\le t_0\le T`$. Visit $`t=T,T-1,\ldots,t_0`$ in order. At stage $`t`$, repeatedly choose a copy of $`K_{t,L}`$ outside the reserve until no eligible choice remains. Use the original edges of $`G`$ and the following rules.

- The $`L`$ vertices on the large side must be unused.
- The $`t`$ vertices on the small side become permanent roots. Any vertex that is not yet a root is eligible, including a vertex on a previous large side. Delete each such vertex from its former large side.

Write $`R`$ for the set of roots. Each step takes at least $`L`$ previously unused vertices, so $`|R|\le Tn/L`$. Let $`V_i`$ consist of the vertices still on large sides from stage $`i`$ at termination. Write $`V_0`$ for the unused vertices outside the reserve. The surviving bicliques are vertex-disjoint. Omit empty remnants, keeping their roots marked. With $`v_i=|V_i|`$, the resulting packing has exactly

```math
B=\sum_{i=t_0}^T i v_i
```

edges. Every integer through $`B`$ is attainable. In any fixed order take the longest prefix of whole bicliques whose total does not exceed the target. If it falls short, the gap is smaller than the next component's size, hence smaller than $`TL`$. Fill the gap from the reserved star.

For $`t_0\le i\le j\le T`$ with $`i\lt T`$, at the end of stage $`i+1`$ every vertex of $`V_i`$ was unused and every vertex of $`V_j`$ was eligible to become a root. Thus no $`i+1`$ vertices of $`V_j`$ have $`L`$ common neighbors in $`V_i`$. This applies also to $`i=0`$ if $`t_0=1`$. For $`v_i>0`$ and $`v_j\ge i+1`$, (1) gives

```math
d_{ij}=d(V_i,V_j)\le (L/v_i)^{1/(i+1)}+i/v_j. \tag{2}
```

## 4. The leading constant

We first prove $`B\ge cX(h-O(\log h))`$ with parameters that will also give the structure theorem. In Section 5 we refine the loss to $`2cX\log h+O(X)`$ by controlling the edges incident to roots more carefully.

Take $`t_0=1`$ and put

```math
L=\lceil h^5\rceil,\quad T=\lceil 2h\rceil,\quad
D=h-12\log h,\quad r=\left\lfloor\frac{h}{6\log h}\right\rfloor.
```

We count ordered adjacent pairs. The reserve, the roots and the classes with $`v_i\lt X/h^5`$ together meet at most

```math
2n\big(TL+1+|R|+(T+1)X/h^5\big)=O(X^2/h^2)
```

pairs, since $`|R|\le Tn/L=O(X/h^3)`$. For the other classes and $`i\le j`$, $`i\lt T`$, (2) gives

```math
d_{ij}\le \exp(-D/(i+1))+O(h^6/X). \tag{3}
```

Here $`Lh^5/X\le \exp(-D)`$. The additive errors sum to $`O(n^2h^6/X)=o(X^2/h^2)`$. When $`i\lt r`$ the exponential is at most $`\exp(-D/r)\le h^{-5}`$ eventually, so discarding these pairs costs another $`O(n^2h^{-5})`$.

Retain the indices $`i\ge r`$ with $`v_i\ge X/h^5`$. Set $`\alpha=4/\mathrm e^2`$. The inequality $`z^2\exp(-z)\le\alpha`$ for $`z\ge0`$, with equality only at $`z=2`$, gives

```math
\exp(-D/(i+1))\le\alpha\frac{(i+1)^2}{D^2}
\le\alpha\frac{(i+1)(j+1)}{D^2}.
```

For $`i=j=T`$ the last bound exceeds one. Sum over both orientations, with the sum below over retained indices, to get

```math
2X^2\le\frac{\alpha}{D^2}\left(\sum_i(i+1)v_i\right)^2+O(X^2/h^2)
\le\frac{\alpha(1+1/r)^2}{D^2}B^2+O(X^2/h^2).
```

Taking square roots and using $`\sqrt{2/\alpha}=c`$ gives the claimed leading bound. In particular this argument and Section 2 already determine the order of the deficit.

## 5. Reducing the loss in the lower bound

We now take

```math
L=\lceil1000h^2\rceil,\qquad T=\lceil2h\rceil,\qquad
D=h-\log L,\qquad t_0=r=\left\lfloor\frac{h}{6\log h}\right\rfloor.
```

Run Section 3 with these parameters. Write $`U=V_0`$. The initial sizes in edges of all chosen bicliques sum to $`L|R|`$. Each vertex moved from a large side to a small side costs at most $`T`$ edges and moves only once. Consequently

```math
(L-T)|R|\le B. \tag{4}
```

### Edges from roots to unused vertices

Start with the pool $`U`$. Whenever a root that has not yet moved in this step has at least $`2L`$ neighbors in the current pool, remove it from its small side and form a star centered at it using all its neighbors in the pool. Take those leaves out of the pool. The removal costs at most $`L`$ edges, possibly zero if the old large side vanished. Continue until no such move is possible. In all estimates $`R,U,V_i,B`$ refer to the sets and count **before** these moves.

Let the new packing have $`P`$ edges. Each star gains at least half its leaf count after the removal cost, so at most $`2(P-B)`$ leaves came out of the pool. A moved root has no neighbors left in the pool, and each other root has fewer than $`2L`$. Thus

```math
E(R,U)\le |R|\big(2L+2(P-B)\big). \tag{5}
```

All sizes through $`P`$ occur. First take the surviving old bicliques in order, using the reserve to fill any gap within this part. Beyond their total add edges of the new stars one at a time. We may assume $`P\le3Xh`$, since otherwise the desired lower bound holds. By (4), $`|R|\le X/(300h)`$ for large $`h`$.

### Densities of the remaining classes

Retain indices $`r\le i\le T`$ with $`v_i\ge X/h^5`$. The reserve and the smaller classes together meet $`O(X^2/h^2)`$ ordered adjacent pairs by the bound on $`n`$. Pairs between $`U`$ and the non-roots outside the reserve, including $`U`$ itself, also cost $`O(X^2/h^2)`$. Indeed, if $`|U|\lt X/h^5`$, use $`2n|U|`$. Otherwise at the end of stage $`r`$ all these non-roots were eligible and $`U`$ was unused. Applying (1) with the sample drawn from all these non-roots bounds the density by

```math
(Lh^5/X)^{1/r}+rh^5/X\le 2h^{-5}
```

for large $`h`$, since $`(h-\log L-5\log h)/r\ge (6-o(1))\log h`$.

For retained indices let $`\ell_i=\max(0,\log(X/v_i))\le5\log h`$. For $`i\le j`$ and $`i\lt T`$, (2) gives

```math
d_{ij}\le\exp\left(-\frac{D-\ell_i}{i+1}\right)+O(h^6/X).
```

We need a saving when the two indices differ. For some absolute $`K>0`$ and all retained $`i\le j`$, including $`i=j=T`$, we claim

```math
d_{ij}\le\frac{\alpha i j}{D^2}
\left(1-\frac{j-i}{6h}
-\frac14\mathbf 1_{\{i\le h/10\}}
+\frac K h(1+\ell_i)\mathbf 1_{\{i>h/10\}}\right)
+O(h^6/X). \tag{6}
```

For $`h/10\lt i\lt T`$, divide the exponential by $`\alpha i j/D^2`$ and apply the inequality of Section 4 at $`D/(i+1)`$. The ratio is at most

```math
\frac i j(1+1/i)^2\exp(\ell_i/(i+1))
\le 1-\frac{j-i}{3h}+O((1+\ell_i)/h),
```

using $`j\le3h`$ and $`\ell_i=O(\log h)`$. For $`i\le h/10`$ put $`z=(D-\ell_i)/(i+1)\ge9`$ for large $`h`$. The ratio is then

```math
\frac i j(1+1/i)^2\left(\frac{D}{D-\ell_i}\right)^2
\frac{z^2\exp(-z)}{\alpha}
\le (1+o(1))\frac{81\exp(-9)}{\alpha}\lt\frac14,
```

uniformly since $`i\ge r\to\infty`$. The parenthesis in (6) is at least $`1/4`$ here. For $`i=j=T`$ use $`\alpha T^2/D^2>1`$. This proves (6).

### Summing the density estimates

Write $`B_0=\sum_i i v_i`$ over retained indices. First, $`B_0\ge Xh/2`$. Otherwise replacing the parenthesis in (6) by 2 bounds all retained ordered adjacent pairs by $`(\alpha/2+o(1))X^2`$. Pairs meeting $`R`$ number at most $`2n|R|\le X^2/15`$. The other losses are $`o(X^2)`$, contradicting the total $`2X^2`$.

Let $`I,J`$ be independent with probabilities $`p_i=i v_i/B_0`$ on the retained indices. Set $`q=\Pr(I\le h/10)`$. We have $`\ell_i\le\log(6/p_i)`$, since $`i\le3h`$ and $`B_0\ge Xh/2`$. For any fixed $`\lambda>0`$ and fixed $`j`$, concavity of the logarithm gives

```math
\begin{aligned}
\sum_i p_i(\ell_i-\lambda |i-j|)
&\le \sum_i p_i\log\frac{6\exp(-\lambda |i-j|)}{p_i}
\\ &\le\log\left(6\sum_{z\in\mathbb Z}\exp(-\lambda|z|)\right).
\end{aligned}
```

Average over $`J`$. Thus $`\mathbb E\ell_I\le\lambda\mathbb E|I-J|+O_\lambda(1)`$. When we sum (6) over both orientations, the smaller index appears in the error. Use $`\ell_{\min(I,J)}\le\ell_I+\ell_J`$ and $`\Pr(\min(I,J)\le h/10)\ge q`$. The sum of $`E(V_i,V_j)`$ over all retained ordered pairs of indices is at most

```math
\frac{\alpha B_0^2}{D^2}
\left(1-\frac{\mathbb E|I-J|}{6h}-\frac q4+
\frac K h(1+2\mathbb E\ell_I)\right)+O(n^2h^6/X).
```

Choose $`2K\lambda\lt1/6`$. Since $`B_0\le3Xh`$, the last display is at most

```math
\frac{\alpha B_0^2}{D^2}(1-q/4)+O(X^2/h). \tag{7}
```

Classes above $`h/10`$ contain at most $`10B_0/h`$ retained vertices, so pairs between them and $`R`$ cost $`O(X^2/h)`$. For the lower retained classes the cost is at most $`2|R|qB_0/r`$. This is at most $`\alpha qB_0^2/(4D^2)`$ eventually, since $`|R|D^2/(r B_0)=O(1/r)`$. The saving in (7) covers it. Internal root pairs cost at most $`|R|^2`$.

Finally use (5) in both directions, noting that $`4L|R|=O(Xh)`$ and $`B_0\le B`$. We obtain

```math
2X^2\le \frac{\alpha B^2}{D^2}+4|R|(P-B)+O(X^2/h)
\le \frac{\alpha P^2}{D^2}+O(X^2/h).
```

The last inequality follows from $`4|R|\le4B/(L-T)\le2\alpha B/D^2`$ and $`P\ge B`$. Taking square roots gives $`P\ge cXD-O(X)`$. As $`D=h-2\log h-O(1)`$, this completes the proof of Theorem 1.

## 6. Structure near the minimum

**Theorem 2.** Suppose $`m\to\infty`$ and $`a(G)\le(c+o(1))Xh`$. There is a set $`C`$ of $`(\sqrt2\,\mathrm e+o(1))X`$ vertices spanning all but $`o(m)`$ edges, with

```math
\max_{A,B\subseteq C}
\left|E(A,B)-\mathrm e^{-2}|A||B|\right|=o(m).
```

The same conclusion holds under the stronger hypothesis $`b(G)\le(c+o(1))Xh`$.

**Proof.** The star forest in Section 3 rules out $`n>10Xh`$ for large $`m`$. Use the construction and parameters of Section 4, including the reserve. For retained indices put $`u_i=(i+1)/D`$ and $`w_i=u_i v_i/X`$. Since $`B\le a(G)`$,

```math
\sum_i w_i\le (1+1/r)B/(DX)\le c+o(1).
```

For $`0\lt u,v\le3`$ define

```math
g(u,v)=\frac{\exp(-1/\min(u,v))}{uv},
```

and put $`g=0`$ on the axes. This gives a continuous function on the closed square, since for $`u\le v`$ the expression is bounded by $`u^{-2}\exp(-1/u)`$. Its maximum is $`\alpha`$, attained only at $`u=v=1/2`$. Indeed, equality requires $`u=v`$ and $`1/u=2`$.

Set $`g_{ij}=g(u_i,u_j)`$ except that $`g_{TT}=1/u_T^2`$ to allow density one there. This exceptional value tends to $`1/4\lt\alpha`$. By (3) and the discarded pair estimates,

```math
2-o(1)\le \sum_{i,j}w_i w_j g_{ij}
\le\alpha\left(\sum_i w_i\right)^2\le2+o(1).
```

Hence $`\sum_i w_i\to c`$. For any fixed $`\delta>0`$ the entries with $`|u_i-1/2|>\delta`$ are bounded away from the maximum by compactness and the bound on the exceptional entry. The sum of their first-coordinate weights therefore tends to zero. Let $`\delta`$ decrease to zero sufficiently slowly that this weight remains $`o(1)`$. Take $`C`$ to be the union of the retained classes with $`|u_i-1/2|\le\delta`$. Then $`|C|/X=(2+o(1))\sum_{V_i\subseteq C}w_i\to2c`$, where the sum is over retained classes. Pairs involving omitted retained classes contribute $`o(m)`$ by the same weighted bound. Thus $`E(C,C)=2m-o(m)`$.

Let $`j`$ be the largest index used in $`C`$. We have $`j\lt T`$ for large $`m`$, and at the end of stage $`j+1`$ all of $`C`$ was unused. For any $`A,B\subseteq C`$ of sizes at least $`X/h^5`$, apply (1) at $`t=j+1`$. It yields uniformly

```math
d(A,B)\le\exp(-D/(j+1))+O(h^6/X)=\mathrm e^{-2}+o(1).
```

Smaller rectangles have area $`o(m)`$. The total $`E(C,C)=\mathrm e^{-2}|C|^2+o(m)`$ now gives the reverse bound by applying the upper estimate to the other three rectangles of the partition with row sets $`A,C\setminus A`$ and column sets $`B,C\setminus B`$.

## 7. Fixing the number of vertices

Define $`s_-(n,m),s(n,m),s_+(n,m)`$ as in Section 1 with the additional requirement that the graph has exactly $`n`$ vertices, counting isolates.

**Theorem 3.** Let $`n\to\infty`$ and $`2m/n^2\to p`$ with $`0\lt p\lt1`$. Each of the three quantities is $`(F(p)+o(1))n\log n`$, where

```math
F(p)=
\begin{cases}
\mathrm e\sqrt p/2 & 0\lt p\le\mathrm e^{-2},
\\ 1/\log(1/p) & \mathrm e^{-2}\le p\lt1.
\end{cases}
```

**Upper bound.** Take $`N=\min(n,\lceil\mathrm e\sqrt{2m}\rceil+1)`$. Choose a uniform graph with $`m`$ edges on $`N`$ vertices and add isolates to reach $`n`$. Here $`q=m/\binom N2\to\max(p,\mathrm e^{-2})`$ and $`N/n\to\min(1,\mathrm e\sqrt p)`$. For a split into parts of sizes $`a,b`$ with $`a+b=k`$ and $`ab>k\log(4N)/\log(1/q)`$, the probability of all cross edges is at most $`(4N)^{-k}`$. There are at most $`(2N)^k`$ splits. Summing as in Section 2 gives a graph with $`b(G)\le N\log(4N)/\log(1/q)`$, as required.

**Lower bound.** Here use $`h=\log n`$, $`L=\lceil h^5\rceil`$, $`T=\lceil h^2\rceil`$, $`D=h-12\log h`$. Reserve a star of $`TL`$ edges, possible since the maximum degree is at least $`2m/n=(p+o(1))n`$. Run Section 3 through stage 1. Discard the reserve, the roots and the classes of size below $`n/h^5`$ for the density estimate. Together they have at most

```math
TL+1+Tn/L+(T+1)n/h^5=o(n)
```

vertices. Retain every other class, including $`V_0`$ if large enough. To a uniform random vertex assign $`W=(i+1)/D`$ on a retained class $`V_i`$ and zero elsewhere. Let $`W'`$ be the weight of a second independent uniform vertex. Define $`f(0)=0`$ and $`f(x)=\exp(-1/\sqrt x)`$ for $`x>0`$.

For $`i\le j`$, $`i\lt T`$, the bound (2) gives $`d_{ij}\le\exp(-D/(i+1))+O(h^7/n)`$. The smaller weight is at most the geometric mean, so the exponential is at most $`f(WW')`$ on this pair of classes. For $`i=j=T`$ the trivial bound 1 exceeds $`f(((T+1)/D)^2)`$ by $`O(1/h)`$. Since the probability of adjacency is $`2m/n^2`$,

```math
p\le\mathbb E f(WW')+o(1).
```

An increasing concave majorant is

```math
H(x)=
\begin{cases}
\alpha x & 0\le x\le1/4,
\\ f(x) & x\ge1/4.
\end{cases}
```

Indeed, $`f(x)\le\alpha x`$ follows from $`z^2\exp(-z)\le\alpha`$. The slopes agree at $`1/4`$, and $`f''(x)=f(x)(1-3\sqrt x)/(4x^3)`$. Jensen's inequality and independence give

```math
p\le H((\mathbb E W)^2)+o(1),
\qquad \mathbb E W\le\frac{B+n}{nD}.
```

As $`\sqrt{H^{-1}(p)}=F(p)`$ and $`D\sim\log n`$, this proves $`B\ge(F(p)-o(1))n\log n`$. The reserve gives every smaller count.

## 8. Finding the packings in polynomial time

**Theorem 4.** Given an explicit graph, a deterministic polynomial-time algorithm realizes any requested integer from zero through a common guaranteed threshold of $`cX(h-O(\log h))`$ edges. For the fixed-density regime of Theorem 3 a variant gives a threshold of $`(F(p)-o(1))n\log n`$.

The construction uses a test on whole classes. It gives the leading constant in Theorem 1. Section 5's sharper lower estimate uses a different construction, and the argument for arbitrary subsets in Theorem 2 uses exhaustion.

**Choice of parameters.** In the first regime use $`h=\log X`$ for analysis and calculate

```math
b=\left\lceil\sum_{s=1}^{\lceil X\rceil}1/s\right\rceil=h+O(1),
\qquad T=2b,\qquad L=b^6.
```

Remove isolates and use the star forest if $`n>10Xb`$. Otherwise reserve a $`TL`$-edge star. In the fixed-density regime keep all vertices, use $`h=\log n`$, take the corresponding harmonic sum through $`n`$, and set $`T=b^2`$, $`L=b^6`$. Again reserve a $`TL`$-edge star. In both cases the required star exists eventually in the relevant branch. For small inputs one may return the empty packing if there are no edges, and use a star forest if $`L\le2T^2`$ or the star is unavailable.

**Class updates.** Start with all vertices outside the reserve unused. A vertex that ever joins a small side becomes a permanent root, even if its large side later disappears. Partition all remaining vertices outside the reserve into classes $`V_0,\ldots,V_T`$. Unused vertices have label zero and a vertex on a large side has label equal to the number of roots in that biclique.

For every $`0\le i\le j\le T`$ with $`i\lt T`$ and $`|V_j|\ge t=i+1`$, compute the mean number of common neighbors in $`V_i`$ of a uniform $`t`$-subset of $`V_j`$,

```math
M_{ij}=\frac{\sum_{v\in V_i}\binom{\deg(v,V_j)}t}{\binom{|V_j|}t}.
```

Degrees always refer to the original graph. If no mean reaches $`L`$, stop. Otherwise choose such a pair and find a $`t`$-set in $`V_j`$ with at least $`L`$ common neighbors in $`V_i`$. Choose $`L`$ of those neighbors. The selections are disjoint even for $`i=j`$. Remove the selected vertices from any former large sides, make the $`t`$ vertices roots and the $`L`$ neighbors their large side. Repeat with updated classes.

To find the $`t`$-set, suppose a prefix $`S`$ of size $`s`$ has been chosen. The mean for a uniform completion is the sum over vertices $`v\in V_i`$ adjacent to every vertex in $`S`$ of

```math
\frac{\binom{\deg(v,V_j\setminus S)}{t-s}}{\binom{|V_j|-s}{t-s}}.
```

A uniform next choice followed by a uniform completion gives a uniform completion of $`S`$. Try the possible next vertices and take one for which the mean does not decrease. A fixed order resolves every tie. At size $`t`$ the mean equals the actual common-neighbor count.

**Termination and guarantee.** Only large sides can lose vertices. The gain at each step is

```math
tL-iL-tj=L-tj\ge L-T^2.
```

The packing has at most $`Tn`$ edges, so there are at most $`Tn/(L-T^2)`$ steps and at most $`T^2n/(L-T^2)`$ roots. This last bound is $`O(X/h^3)`$ in the first regime and $`O(n/h^2)`$ in the second.

At termination each pair of classes used in Section 4 or Section 7 with $`i\lt T`$ has $`|V_j|\ge i+1`$ and mean below $`L`$. Thus (1) still gives (2). In either regime $`Lh^5\le h^{12}`$ eventually. In Section 4 we still have $`n=O(Xh)`$, $`T=2h+O(1)`$ and $`n(TL+1)=O(Xh^8)`$, so all discarded pairs and additive errors satisfy the same bounds. In Section 7 the discarded vertices still number $`o(n)`$ and $`T\sim h^2`$. Applying the respective summations proves both guarantees for the actual final edge total. Every component has at most $`TL`$ edges. The prefix and reserve procedure of Section 3 constructs the requested exact count.

If the explicit graph has $`N`$ vertices, the harmonic sums have at most $`N+1`$ terms and can use a factorial denominator with $`O(N\log(N+2))`$ bits. Integer square roots and squared comparisons suffice for thresholds involving $`X`$. The binomial coefficients have polynomial bit length and the terms at each test share a denominator. There are polynomially many class pairs, possible next vertices and updates, and each mean can be computed by scanning vertices and adjacencies. This gives polynomial bit complexity without enumerating $`t`$-subsets.
