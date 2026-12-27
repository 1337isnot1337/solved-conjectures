# Uniform families without weak Δ-systems of three sets

OpenAI Codex and Cinna Davis · 26 December 2026

## 1. The question and the bounds

Three distinct sets $`A,B,C`$ form a **weak Δ-system** if

```math
|A\cap B|=|A\cap C|=|B\cap C|.
```

The intersections may be different sets. Write $`G(n,k,3)`$ for the largest size of a family of distinct $`k`$-subsets of $`[n]=\{1,\ldots,n\}`$ containing no such triple.

Erdős and Szemerédi ask whether one can take **more than** $`n^{2+c}`$ sets for some fixed $`c>0`$ when each set has size $`\lfloor(\log n)^2\rfloor`$. See p. 312 of *Combinatorial properties of systems of sets* (1978), <https://users.renyi.hu/~p_erdos/1978-08.pdf#page=5>, and the integer part in Erdős's restatement on p. 172, <https://users.renyi.hu/~p_erdos/1981-22.pdf#page=10>.

**Yes.** For each fixed $`\beta>1`$, $`r>1`$ and $`C>0`$, all sufficiently large integers $`n`$ satisfy

```math
G\bigl(n,\lfloor(\log_\beta n)^r\rfloor,3\bigr)>n^C.
```

This also answers their comparison with $`c_r n^r`$ for every fixed $`r>1`$. The exponent $`r`$ controls set size. The forbidden subfamily always has three members.

We use base-two logarithms below. A restriction on the construction will allow a matching upper bound. Consider a finite rooted binary tree in which each internal node has two children. Label its leaves bijectively by the sets $`A_x`$ of a nonempty family $`\mathcal F`$ of $`k`$-subsets of $`[n]`$. Give every node $`v`$ a set $`C_v`$ subject to two conditions.

* $`C_v\subseteq C_u`$ whenever $`u`$ is a child of $`v`$, and $`C_x=A_x`$ at each leaf.
* If $`x,y`$ lie below different children $`v0,v1`$ of $`v`$, then
  $`|A_x\cap A_y|\lt\min\{|C_{v0}|,|C_{v1}|\}`$.

Call the $`C_v`$ the cores. They need not be the full intersections of the families below them. At the first split of three leaves, two stay together. Those two share their child's core and have a strictly larger intersection than either pair across the split. Thus every family with such a tree avoids weak triples. Write $`B(n,k)`$ for the maximum size of such a family.

**Theorem.** Let $`n\ge 2`$ and $`1\le k\le n`$ be integers. Then

```math
B(n,k)\le G(n,k,3),\qquad
\log B(n,k)\le\sqrt{2k\log n}.
```

If $`k/\log n\to\infty`$ and $`\log k=o(\log n)`$, then

```math
\log G(n,k,3)\ \ge\ \log B(n,k)
  =\bigl(\sqrt 2+o(1)\bigr)\sqrt{k\log n}.
```

In particular $`\log G(n,k,3)/\log n`$ tends to infinity under these hypotheses. Both hypotheses hold for the displayed powers of $`\log_\beta n`$, with either floor or ceiling. The upper bound concerns $`B(n,k)`$ only.

## 2. Assigning points to prefixes

The binary paths come from Erdős, Milner and Rado, Theorem 4, pp. 28–29, <https://users.renyi.hu/~p_erdos/1974-11.pdf#page=7> and <https://users.renyi.hu/~p_erdos/1974-11.pdf#page=8>. If each prefix uses a fresh point, a tree with many more leaves than ground points is too large. Following the overlapping labels of Rödl and Thoma and the random prefix sets of Kostochka and Rödl, we allow different prefixes at the same depth to reuse points. See <https://doi.org/10.1006/jcta.1997.2795> and <https://kostochk.web.illinois.edu/docs/2000/comb1998Rodl.pdf#page=2>.

We choose one point from each of several disjoint alphabets at a level. A binary linear map assigns the point to a prefix. As in Schulman’s linear tree code argument presented by Gelles, Theorem 2.2 and (2.2), <https://www.eng.biu.ac.il/~gellesr/survey.pdf#page=14>, this lets us control every pair with the same binary difference in a single event. Here we vary the number of alphabets so that all agreements from a split onward cost fewer points than the split adds to a core.

**Finite lower bound.** Define

```math
b=\left\lfloor\log(n/k)\right\rfloor,\qquad q=2^b,\qquad
L=b-\log k.
```

If $`L>0`$ and $`d=\lfloor\sqrt{2kL}-b-1\rfloor\ge1`$, then $`B(n,k)\ge 2^d`$.

Take all binary words of length $`d`$ as leaves, with prefixes as nodes. At level $`i`$ allocate

```math
m_i=\left\lceil\frac{d-i+1+\log d}{L}\right\rceil
```

alphabets, which we call slots. Write $`M=\sum_{i=1}^d m_i`$. First, $`\sqrt{2kL}\le k+L/2`$ and $`L\le b`$ imply $`d\le k`$. Hence $`L+\log d\le b`$, so rounding up costs at most one per level and gives

```math
\begin{aligned}
2LM
&\le d(d+1)+2d\log d+2dL
\\ &\le d^2+d+2db\le(d+b+1)^2\le 2kL.
\end{aligned}
```

Thus $`M\le k`$. Each slot has its own $`q`$ ground points indexed by $`\mathbb F_2^b`$. The slots are pairwise disjoint. Choose a further common set $`P`$ of $`k-M`$ points disjoint from every slot. We use

```math
Mq+k-M\le kq\le n
```

points, so we can work inside $`[n]`$.

Independently for each slot $`j`$ of level $`i`$, choose a uniform binary $`b\times i`$ matrix $`T_{ij}`$. For a leaf $`x`$, take $`P`$ and the point of each slot indexed by

```math
T_{ij}x_{\le i},\qquad x_{\le i}=(x_1,\ldots,x_i)^{\mathsf T}
```

over $`\mathbb F_2`$. This gives a set $`A_x`$ of size exactly $`k`$. At a node take $`P`$ and all points specified so far as its core.

## 3. Controlling all pairs

For distinct leaves $`x,y`$ let $`z=x+y`$ in $`\mathbb F_2^d`$, and let $`i`$ be its first nonzero position. Earlier slots agree automatically. In slot $`j`$ at any level $`h\ge i`$ the two points agree precisely when

```math
T_{hj}z_{\le h}=0.
```

Fix $`z`$. Since bit $`i`$ of the prefix is one, even after fixing all columns except column $`i`$, the product is a uniform vector of $`b`$ bits. The agreement probability is $`1/q`$, independently across these slots.

Write $`S_i=\sum_{h=i}^d m_h`$. Failure for $`z`$ means at least $`m_i`$ agreements among these $`S_i`$ slots, **including** level $`i`$. Taking a union over choices of $`m_i`$ agreeing slots gives probability at most

```math
\binom{S_i}{m_i}q^{-m_i}\le (k/q)^{m_i}=2^{-Lm_i}.
```

All pairs with this difference have exactly the same agreeing slots for every choice of the matrices. There are $`2^{d-i}`$ differences with first one at $`i`$. The probability of any failure is at most

```math
\sum_{i=1}^d 2^{d-i-Lm_i}
\le\sum_{i=1}^d \frac{1}{2d}=\frac12.
```

Fix matrices without failures. Set $`c_i=|P|+\sum_{h\lt i}m_h`$ for $`1\le i\le d+1`$. Pairs first differing at $`i`$ satisfy

```math
c_i\le |A_x\cap A_y|\le c_i+m_i-1=c_{i+1}-1.
```

Since $`c_{d+1}=k`$, distinct leaves give distinct sets. The two children at this split each have core size $`c_{i+1}`$. Thus the strict inequality required in §1 holds at every split, proving the finite bound.

For the asymptotic claim, write $`N=\log n`$. We have $`L=N-2\log k+O(1)\sim N`$ and $`b+2=O(N)=o(\sqrt{kN})`$. Eventually $`L>0`$ and $`d\ge1`$, and

```math
\frac{d}{\sqrt{kN}}\longrightarrow\sqrt 2.
```

## 4. An entropy bound for arbitrary binary trees with nested cores

Take any tree satisfying §1 and write $`N=\log n`$. The depths may vary. For each internal node $`v`$ define

```math
w_v=\min\{|C_{v0}|,|C_{v1}|\}-|C_v|.
```

Leaves across the split already share $`C_v`$, so $`w_v`$ is a positive integer. Each step adds at least $`w_v`$ points to the core. Thus on every path the sum of these weights is at most $`k`$.

Let $`X`$ be a uniform random leaf. Write $`V_v`$ for the event that its path visits $`v`$, $`p_v=\Pr(V_v)`$, and $`U_v`$ for the child it takes there. Put $`h_v=H(U_v\mid V_v)`$, with the event in the conditioning understood to occur. Entropies are in bits. Summing over internal nodes gives

```math
D=\log|\mathcal F|=H(X)=\sum_v p_v h_v,\qquad
H(X\mid Y)=\sum_v p_v H(U_v\mid Y,V_v).
```

Indeed, splitting first on the child at the root and then recursively within each subtree expresses leaf entropy as a sum of weighted branch entropies for any leaf distribution. Uniformity gives $`H(X)=\log|\mathcal F|`$. Apply the expansion to the conditional distribution at each value of $`Y`$ and average to obtain the second identity. At a fixed node, conditioning on $`Y`$ cannot increase branch entropy on average, so $`H(U_v\mid Y,V_v)\le h_v`$.

Order each leaf set by when its elements first enter the cores along its path, breaking ties by numerical order. For an integer $`0\le t\le k`$ let $`Y_t`$ be the **unordered set** of its last $`t`$ points. At any visited node $`v`$, the first $`|C_v|`$ points form $`C_v`$. Therefore

```math
|Y_t\setminus C_v|=\min\{t,k-|C_v|\}.
```

If $`w_v\le t`$, then knowing $`Y_t`$ and that the path reaches $`v`$ determines the child. Otherwise two leaves across the split with that same tail would share $`C_v\cup Y_t`$, of size at least $`|C_v|+w_v`$, contrary to §1.

Consequently $`H(X\mid Y_t)\le\sum_{v:\,w_v>t}p_vh_v`$. Since $`Y_t`$ is a function of $`X`$, subtracting from $`D`$ gives

```math
\sum_{v:\,w_v\le t}p_vh_v\le H(Y_t)\le\log\binom nt\le tN.
```

The expected path weight is at most $`k`$, and $`h_v\le1`$ by binary branching. Count each weight once for every integer $`t`$ from zero to $`w_v-1`$. With $`u_+=\max\{u,0\}`$ this yields

```math
\begin{aligned}
k&\ge\sum_v p_vw_v\ge\sum_v p_vw_vh_v
 \\ &=\sum_{t=0}^{k-1}\sum_{v:\,w_v>t}p_vh_v
 \ge\sum_{t=0}^{k-1}(D-tN)_+
 \\ &\ge\int_0^{D/N}(D-uN)\,du=\frac{D^2}{2N}.
\end{aligned}
```

The last comparison uses monotonicity and $`D\le\log\binom nk\le kN`$. This proves the theorem.

## 5. Why the restriction matters

The four edges of a four-cycle give a family with no weak triple. Every three edges include both adjacent and disjoint pairs. In a tree as in §1, each child of the root must have a nonempty core. No three of these edges have a common point, ruling out a split into one and three. A split into two and two would put adjacent edges in each child, with core size one. An adjacent pair would still cross the split, violating strict separation.

Thus the sharp leading constant for $`B(n,k)`$ gives no matching upper bound for $`G(n,k,3)`$. The argument also leaves undetermined the growth of the maximum on $`[n]`$ when members may have different sizes.
