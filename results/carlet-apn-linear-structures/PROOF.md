# Linear structures of the differential support of APN maps

[Overview](README.md) · [Sources and review](REVIEW.md) · [Exact checks](check.py)

Write $`V=\mathbb F_2^n`$ and $`N=2^n`$. A map $`F:V\to V`$ is **almost perfect nonlinear** (APN) if for every $`a\ne0`$ and $`b`$ the equation $`F(x+a)+F(x)=b`$ has at most two solutions. Define
```math
\gamma_F(a,b)=
\begin{cases}
1 & a\ne0\ \text{and}\ b=F(x+a)+F(x)\ \text{for some }x,
\\ 0 & \text{otherwise}.
\end{cases}
```
A linear structure of a Boolean function is a nonzero shift under which its change is constant, either zero or one.

**Theorem 1 (Carlet's Open problem 1).** For an APN map the function $`\gamma_F`$ has a linear structure if and only if $`n=2`$, when it has exactly one. In particular, for $`n\ge3`$ there is none.

We first prove a general statement about Sidon sets. That short argument proves Theorem 1. Sections 2 and 3 give two further results. For even $`n=2m\ge4`$ at most $`N-2^m-m`$ nonzero components of an APN map are bent. For every $`n\ge3`$, any nonzero translation changes at least $`4N`$ values of $`\gamma_F`$.

## 1. Two ways to add the pair sums

A set $`S`$ in a binary vector space is Sidon if the sums of unordered pairs of distinct elements are all different. Put
```math
D=\{x+y:x,y\in S,\ x\ne y\},\qquad s=\sum_{x\in S}x.
```

**Lemma.** If $`S`$ is Sidon and its size $`K`$ is a positive multiple of eight, then $`D`$ has no nonzero translation period.

Suppose $`D+t=D`$ for some nonzero $`t`$. In particular $`t\notin D`$, since $`0\notin D`$. Each vertex occurs in $`K-1`$ pairs. Also $`D`$ splits into pairs of elements differing by $`t`$. Consequently
```math
s=(K-1)s=\sum_{d\in D}d=\frac{K(K-1)}4 t=0.
```

Now fix $`x\in S`$. For each $`y\in S\setminus\{x\}`$ there is a unique unordered pair $`\{z,w\}`$ such that
```math
x+y+z+w=t.
```
The four vertices are distinct. An overlap would give $`t=0`$ or $`t\in D`$. Starting with $`x,z`$ or $`x,w`$ gives the same four vertices by uniqueness. Thus the $`K-1`$ other vertices split into triples. There are an odd number of triples. Adding the displayed equations over them gives $`s=t`$, a contradiction.

For an APN map, its graph $`S=\{(x,F(x)):x\in V\}`$ is Sidon. Indeed any represented pair sum $`(a,b)`$ has $`a\ne0`$ and its two possible first endpoints exhaust the solutions of the derivative equation. Thus $`\gamma_F`$ is exactly the indicator of $`D`$. The lemma excludes periods for $`n\ge3`$. A shift complementing the indicator would require a support of size $`N^2/2`$, whereas $`|D|=N(N-1)/2`$.

For $`n=1`$ the support is a singleton. For $`n=2`$ the four graph points have nonzero sum by the Sidon condition. Translation by that sum exchanges the sums of complementary pairs. There cannot be two distinct nonzero periods, since their span would have order four and the support has size six. This proves Theorem 1.

## 2. The non-bent masks span and must be numerous

A nonzero mask $`v\in V`$ indexes the component $`x\mapsto v\cdot F(x)`$. This component is bent if
```math
\left|\sum_x(-1)^{u\cdot x+v\cdot F(x)}\right|=\sqrt N
\qquad\text{for every }u\in V.
```
We use the mask to count components. Write $`E`$ for the set of nonzero masks whose components are **not** bent.

**Theorem 2.** Let $`n=2m\ge4`$. For any APN map, $`E`$ affinely spans $`V`$, and
```math
|E|\ge 2^m-1+m.
```
In particular any affine subspace of bent masks has dimension at most $`n-2`$.

For $`a\ne0`$ let $`H_a`$ be the set of second coordinates in row $`a`$ of $`D`$. Each value in $`H_a`$ arises twice, hence
```math
\sum_x(-1)^{v\cdot (F(x+a)+F(x))}
=2\sum_{b\in H_a}(-1)^{v\cdot b}.
```
The Walsh transform in $`a`$ of the left side, defined also at zero, is the squared component Walsh transform. Its value at $`a=0`$ before transformation is $`N`$. Thus by inversion, bentness is equivalent to vanishing of the right side for every $`a\ne0`$. This gives Carlet's criterion. If $`E`$ lies in $`\beta^\perp`$ with $`\beta\ne0`$, each row has Walsh support inside $`\beta^\perp`$. Inversion then makes $`(0,\beta)`$ a period of $`D`$, contrary to Theorem 1. So $`E`$ spans linearly.

Next, $`E`$ meets every subspace of dimension $`m+1`$. This is the vectorial bent bound, for which we give the short integrality proof. Otherwise take a basis of such a subspace and use the corresponding components to define $`G:V\to\mathbb F_2^{m+1}`$. Every nonzero component of $`G`$ would be bent. Counting the zeros of $`G`$ by character orthogonality would give
```math
|G^{-1}(0)|=2^{-m-1}\left(2^{2m}+2^m\sum_{v\ne0}\epsilon_v\right),
\qquad \epsilon_v\in\{1,-1\}.
```
The sum has an odd number of signs, making the right side a noninteger. In particular $`E`$ cannot lie in an affine hyperplane missing zero, since its parallel linear hyperplane has dimension $`2m-1\ge m+1`$. This proves affine spanning. A hyperplane consisting entirely of bent masks would have to miss the zero mask and would leave $`E`$ in a linear hyperplane.

For the count, consider in dimension $`d>m`$ a spanning set $`B`$ of nonzero vectors meeting every subspace of dimension $`d-m+1`$. If it is not all the nonzero vectors, some $`x,y\in B`$ have nonzero sum outside $`B`$, since otherwise adjoining zero would give a subspace. Quotient by their sum. The image still spans, has no zero, and has lost at least one point. It meets every subspace of dimension $`d-m`$ because the inverse image has dimension $`d-m+1`$. When $`B`$ already contains all nonzero vectors,
```math
|B|=2^d-1\ge 2^m-1+d-m.
```
In dimension $`m`$ the hitting condition requires all nonzero vectors. Induction therefore gives this same lower bound $`2^m-1+d-m`$ in every dimension $`d\ge m`$. Apply it at $`d=2m`$ to $`E`$. Subtracting from $`N-1`$ gives the asserted bound on the number of bent masks.

## 3. Quantitative separation under translation

**Theorem 3.** For $`n\ge3`$, $`F`$ APN and $`t\ne0`$ in $`V\times V`$, put
```math
L(t)=|D\mathbin{\triangle}(D+t)|
=\#\{z:\gamma_F(z+t)\ne\gamma_F(z)\}.
```
Then $`L(t)\ge4N`$. The factor four is attained in dimension three. For even $`n\ge4`$ the stronger bound $`L(t)\ge6N`$ holds for shifts $`t=(0,\beta)`$ when $`s=0`$.

We use that $`s=(0,\sum_x F(x))`$ is vertical. Thus $`s\notin D`$, including when $`s=0`$.

### 3.1. Counting uncovered pairs

Call an edge $`\{x,y\}`$ of the complete graph on $`S`$ uncovered if $`x+y+t\notin D`$. Let $`r_x`$ be the number of uncovered edges at $`x`$. Uniqueness of pair sums gives
```math
L(t)=\sum_{x\in S}r_x.
\tag{1}
```

If $`t\notin D`$, the covered edges through $`x`$ group into triples as in Section 1. Each triple of incident pair sums adds to $`t`$. All the incident pair sums together add to $`s`$. Hence, with $`u_x`$ the number of triples,
```math
r_x=N-1-3u_x,\qquad
\sum_{y:\{x,y\}\text{ uncovered}}(x+y)=s+u_xt.
\tag{2}
```

If $`t=p+q\in D`$, then the only uncovered edge at $`p`$ or $`q`$ is $`\{p,q\}`$. For $`x`$ outside that pair, the edges to $`p,q`$ are exchanged and their sums add to $`t`$. All other covered edges through $`x`$ group into triples. Indeed a four-set summing to $`p+q`$ cannot contain just one of $`p,q`$ by the Sidon property, or both by distinctness. We now have
```math
r_x=N-3-3u_x,\qquad
\sum_{y:\{x,y\}\text{ uncovered}}(x+y)=s+(1+u_x)t.
\tag{3}
```

**Odd $`n`$.** Here $`N\equiv2\pmod3`$. In (2), $`r_x\equiv1\pmod3`$. If $`r_x=1`$, then $`u_x`$ is even and the one edge sum is $`s\notin D`$, impossible. So $`r_x\ge4`$. In (3), $`r_x\equiv2\pmod3`$. If $`r_x=2`$, then $`u_x`$ is odd, so the two incident sums add to $`s`$. But their sum is the sum of the two distinct neighbors, again impossible. Hence $`L(t)\ge 2+5(N-2)\ge4N`$ in this case.

**Even $`n`$ with $`s=0`$.** Here $`N\equiv1\pmod3`$. In (2) the degree $`r_x`$ is divisible by three. It cannot be zero, as this would give $`s=t`$. If it is three, $`u_x`$ is even, so the three incident sums add to zero. This gives four distinct graph points summing to zero. Thus $`r_x\ge6`$.

In (3) the degree $`r_x`$ is one modulo three. A single uncovered edge would have sum $`t`$, since $`u_x`$ would be even. That edge is already used by $`p,q`$, so $`r_x\ge4`$. This gives $`L(t)\ge4N-6`$. To round up, note that the covered edges number $`2(N-2)+6j`$, where $`j`$ counts the four-sets with sum $`t`$. Each such set covers its six edges uniquely, and the first term accounts for the edges from $`p,q`$ to the other points. Thus
```math
L(t)=N(N-1)-4(N-2)-12j\equiv4N\pmod{12},
```
since $`N\equiv4\pmod{12}`$. This gives $`L(t)\ge4N`$.

### 3.2. Even dimension with nonzero graph sum

This case is included to avoid assuming the open full-degree conjecture. Write $`Q=2^{n/2}`$, so $`Q`$ is divisible by four.

**Vertical shifts.** Take $`t=(0,\beta)`$. In each nonzero row the $`N/2`$ pair sums add to $`s`$, because the edges of that input difference form a perfect matching. The number of uncovered edges in the row is even and cannot be zero, since $`N/4`$ pairs differing by $`t`$ would have total sum zero. If there are exactly two uncovered sums, they differ by $`s+t`$, since the other $`N/4-1`$ pairs add to $`t`$. So if $`s=t`$ we have $`L(t)\ge8(N-1)`$.

Suppose $`s\ne t`$. Every $`r_x`$ in (2) is at least three. If $`r_x=3`$, the three uncovered sums $`d_1,d_2,d_3`$ at $`x`$ add to $`s`$. None can lie in a row with just two uncovered sums. For instance the partner of $`d_1`$ there would be
```math
d_1+s+t=d_2+d_3+t\in D+t
```
since $`d_2,d_3`$ share a vertex. This contradicts being uncovered.

Let $`b`$ be the number of rows with just two uncovered edges, and $`c`$ the number of vertices of uncovered degree at least six. We have
```math
L(t)\ge8(N-1)-4b,\qquad
L(t)\ge 3(N-c)+\max(6c,4b)\ge3N+2b.
```
The first bound counts rows. In the second, all $`4b`$ incidences of those two-edge rows occur at the $`c`$ vertices, and the maximum is at least the average. Adding the first bound to twice the second gives $`3L(t)\ge14N-8`$, as needed.

**Shifts with nonzero first coordinate.** For a mask $`z=(u,v)`$ put
```math
W(z)=\sum_{x\in S}(-1)^{z\cdot x},\qquad Y(z)=W(z)^2-N.
```
Then $`Y`$ is twice the unnormalized Walsh transform of $`1_D`$, by counting ordered pairs. Parseval applied to the difference of two indicators and Fourier inversion give
```math
N^2 L(t)=\sum_{z\cdot t=1}Y(z)^2,\qquad
\sum_{z\cdot t=1}Y(z)=-N^2\,1_D(t).
\tag{4}
```
In the second identity we used $`0\notin D`$.

When $`z\cdot s=1`$, the number of graph points giving a minus sign is odd, so $`W(z)\equiv2\pmod4`$. Then $`|W(z)|`$ is at most $`Q-2`$ or at least $`Q+2`$. This gives
```math
Y(z)^2-8Y(z)=(Y(z)-4)^2-16\ge16(N-1).
```
For every remaining $`z`$, $`W(z)`$ is divisible by four, so $`Y(z)`$ is divisible by sixteen and $`Y(z)^2-8Y(z)\ge0`$.

The masks with $`z\cdot s=z\cdot t=1`$ number $`N^2/4`$ by independence. In addition, there are $`N/2`$ masks $`z=(u,0)`$ with $`z\cdot t=1`$. They have $`z\cdot s=0`$ and $`W(z)=0`$, contributing $`N^2+8N`$ each to the last expression. Consequently (4) yields
```math
L(t)\ge4(N-1)+\frac N2+4-8\,1_D(t)
\ge\frac{9N}{2}-8\ge4N,
```
using $`N\ge16`$. This completes the proof.

For equality at $`n=3`$, let $`F(x)=x^3`$ on $`\mathbb F_8`$. At any nonzero input difference $`a`$, its derivative has linear part $`x\mapsto ax^2+a^2x`$ with kernel $`\{0,a\}`$. Thus it is APN. For each nonzero vertical shift, (2) requires $`4\le r_x\le7`$ with $`r_x\equiv1\pmod3`$. In fact the derivative images are translates of the trace-zero plane multiplied by $`a^3`$, since $`y\mapsto y^2+y`$ has image the trace-zero plane. The map $`a\mapsto a^3`$ permutes the nonzero field elements. For fixed nonzero $`\beta`$, exactly four of the values $`\beta/a^3`$ have trace one. Precisely those four derivative rows change completely, giving $`L(0,\beta)=32`$.
