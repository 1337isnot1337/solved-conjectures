# A polynomial gap between ordinary and strong six-cycle connectivity

## Theorem

Call a graph **strongly $`C_6`$-connected** if every two distinct edges lie on a common cycle of length at most six, and every two incident edges lie on a common four-cycle. The cycles must lie in the graph itself.

For each fixed $`0\lt\beta\lt 1/2`$ there is an $`\eta=\eta(\beta)>0`$ such that for all sufficiently large $`n`$ there exists a bipartite graph on $`n`$ vertices with at least $`n^{2-\beta}`$ edges in which every strongly $`C_6`$-connected subgraph has

```math
O_\beta(n^{2-3\beta-\eta})
```

edges. One may prescribe exactly $`\lceil n^{2-\beta}\rceil`$ edges by deleting excess edges.

Thus the proposed replacement of $`5\beta`$ by $`3\beta`$ in [Duke, Erdős and Rödl, Theorem 3 and §3](https://users.renyi.hu/~p_erdos/1984-09.pdf) fails even at arbitrarily small fixed positive exponents. The ordinary condition without the extra squares has order $`n^{2-3\beta}`$ in this range. See [sources and scope](sources.md).

## Construction at a glance

The starting point is [Li's shift lift and two-witness observation](https://arxiv.org/abs/2606.06522), §§4–5. We change the shifts. Most of each shift will be a matrix product $`XS`$. The left index $`X`$ ranges over a full matrix space. The right index $`S`$ ranges over a family of slopes constructed below.

* Two left vertices with a common neighbor must have labels whose difference is $`(X-X')S`$. Many compatible labels therefore include a large piece of one affine map. This follows by comparing parallel lines in individual rows.
* For every candidate linear part $`L`$ we arrange some direction $`D`$ in which at most one slope agrees with $`L`$. Two points of that affine piece in direction $`D`$ cannot have two common neighbors. The construction uses short signed digits to expose a sum of integer squares.
* An edge estimate is also needed. Randomizing the digit representations and adding auxiliary columns give cancellation at every nonzero frequency. A final independent shift in a cyclic group adjusts the order and density.

All dimensions below are fixed before the prime $`p`$ tends to infinity. Write $`F=\mathbb F_p`$. Matrices act on row vectors by right multiplication.

## 1. Rigidity on a dense partial domain

Let $`k\ge2`$ and let $`r,s`$ be positive integers. Set

```math
N=p^{kr},\qquad a=\frac{1}{2kr(2r+3)}.
```

**Lemma 1.** Let $`\mathcal A\subset F^{k\times r}`$ have size at least $`Np^{-a}`$. Suppose $`f:\mathcal A\to F^{k\times s}`$ satisfies, for all $`X,Y\in\mathcal A`$ and row vectors $`w\in F^k`$,

```math
wX=wY\quad\Longrightarrow\quad wf(X)=wf(Y).
```

For all sufficiently large $`p`$ there exist matrices $`L\in F^{r\times s}`$ and $`B\in F^{k\times s}`$ such that $`f(X)=XL+B`$ on **more than** $`N/p`$ points of $`\mathcal A`$.

**Proof.** Put $`V=F^r`$ and $`\delta=|\mathcal A|/N`$. Taking $`w`$ to be a unit row shows that output row $`i`$ is a function $`g_i(X_i)`$ of input row $`i`$ on its projection. Here $`X_i`$ denotes that row.

Choose two lists $`b_0,\dots,b_r`$ and $`c_0,\dots,c_r`$ of uniform independent points of $`V`$. Retain $`X\in\mathcal A`$ if replacing its first row by any $`b_j`$, or replacing its second row by any $`c_j`$, stays in $`\mathcal A`$. Each test changes just one row.

For each of the two row positions, at most $`\delta N/4`$ points of $`\mathcal A`$ have fewer than $`\delta |V|/4`$ permissible replacements, by summing over the other rows. Thus the expected retained fraction of the entire matrix space is at least

```math
\frac{\delta}{2}\left(\frac{\delta}{4}\right)^{2r+2}.
```

The probability that either list fails to be an affine basis is at most $`2\sum_{j=0}^{r-1}p^{j-r}=O(1/p)`$, by exposing successive differences from the initial point. Since $`\delta^{2r+3}\ge p^{-1/(2kr)}`$, we may fix two affine bases retaining a set $`\mathcal A'`$ of density at least $`c_r\delta^{2r+3}`$, with $`c_r>0`$.

Define $`L_b`$ by $`(b_j-b_0)L_b=g_1(b_j)-g_1(b_0)`$ for $`1\le j\le r`$. Define $`L_c`$ from $`c`$ and $`g_2`$ in the same way. Suppose $`X,Y\in\mathcal A'`$ differ only in row $`i\ne1`$, with $`X_i-Y_i=t(b_j-b_0)`$. Replace row one of $`X`$ by $`b_j`$ and of $`Y`$ by $`b_0`$. Apply the hypothesis to these matrices with $`w=e_i-t e_1`$. It gives

```math
g_i(X_i)-g_i(Y_i)=t(g_1(b_j)-g_1(b_0))=(X_i-Y_i)L_b.
```

For row one the same argument uses the second list and $`L_c`$. Consequently the matrix-valued function on $`\mathcal A'`$ with rows

```math
g_1(X_1)-X_1 L_c,\qquad
g_i(X_i)-X_i L_b\quad(2\le i\le k)
```

is constant on the intersection of $`\mathcal A'`$ with any coordinate line, in the product basis given by the $`c`$ differences for the first row and the $`b`$ differences for all others.

Here is the elementary projection bound we need. In $`F^d`$, suppose a set of density $`\rho`$ is partitioned into fibers $`E_z`$ of a function constant along each coordinate line of its domain. For each coordinate deletion $`\pi_j`$, the projections of the different fibers are disjoint. The discrete Loomis–Whitney inequality and Hölder give

```math
\sum_z |E_z|^{(d-1)/d}
\le \prod_{j=1}^d \left(\sum_z|\pi_j E_z|\right)^{1/d}
\le p^{d-1}.
```

For completeness, the projection inequality follows by taking a uniform point of a nonempty fiber. Expand each projected entropy by the chain rule in the original order. Each retained coordinate has conditional entropy at least its entropy conditioned on all its predecessors. Summing gives at least $`(d-1)\log |E_z|`$, while the sum is at most $`\sum_j\log|\pi_j E_z|`$. This proves the inequality used above. Multiplying the displayed estimate by $`(\max_z |E_z|)^{1/d}`$ yields a fiber of size at least $`\rho^d p^d`$.

With $`d=kr`$ the resulting fiber has size at least

```math
N(c_r\delta^{2r+3})^{kr}\ge c_r^{kr} Np^{-1/2}>N/p.
```

On it the output rows are affine with linear parts $`L_c,L_b,\ldots,L_b`$. They must agree. For any nonzero $`v\in V`$, partition the matrix space into the $`N/p`$ lines parallel to the matrix with first two rows $`v,v`$ and all other rows zero. Two distinct fiber points on one line give $`vL_c=vL_b`$ by the hypothesis with $`w=e_1-e_2`$. This holds for every such $`v`$ and proves Lemma 1.

## 2. Slopes with a separating direction and small projection fibers

Fix any integer $`k\ge32`$. Use the dimensions

```math
\begin{aligned}
m&=k^6,\qquad r=m+k,\qquad h=4k,
\\ s_0&=(k+1)h,\qquad u=(2k-1)k^4+k,\qquad s=s_0+u.
\end{aligned}
```

In particular $`s/(r+s)\to0`$ as $`k\to\infty`$. Retain $`N=p^{kr}`$ and put $`Q=p^{ks}`$.

**Lemma 2.** For all sufficiently large primes $`p`$ there is a family $`\mathcal C\subset F^{r\times s}`$ whose size is at most $`N`$ and whose size divided by $`N`$ tends to one. It has both properties below.

1. For every $`L\in F^{r\times s}`$ there is a nonzero $`D\in F^{k\times r}`$ for which at most one $`S\in\mathcal C`$ satisfies $`DS=DL`$.
2. For $`0\ne H\in F^{k\times s}`$ let $`\mu_H=\max_Z\Pr_{S\in\mathcal C}(HS^{\mathsf T}=Z)`$, with uniform $`S`$. Then $`\sum_{H\ne0}\sqrt{\mu_H}\le p^{-1}`$.

**Row construction.** Set

```math
M=\lfloor p^{1-1/k}\rfloor,\qquad b=\lfloor p^{1/(4k)}\rfloor,\qquad
\mathcal T=\{0,\ldots,M-1\}^{k-1}.
```

For a parameter $`z\in\mathcal T`$ encode each coordinate in $`h`$ base-$`b`$ digits and its integer squared norm $`E(z)=\sum_i z_i^2`$ in $`2h`$ digits. These lengths suffice for large $`p`$ because $`b^h\sim p`$ and $`(k-1)M^2=o(p^2)`$. For a digit block of length $`d`$ with ordinary digits $`d_0,\ldots,d_{d-1}`$ from low to high, use signed digits

```math
\widetilde d_j=d_j+b c_j-c_{j-1}\quad(0\le j\lt d),\qquad
c_{-1}=c_{d-1}=0.
```

The interior carries $`c_0,\ldots,c_{d-2}`$ are independent uniform integers in $`\{0,\ldots,b-1\}`$. The weighted digit sum is unchanged by telescoping and every signed digit has absolute value at most $`b^2`$. Concatenate the $`s_0`$ signed digits and append an independent uniform row of $`u`$ field elements. This gives $`\phi(z)\in F^s`$. Make the choices independently over all parameters and blocks, **once per parameter**. Freeze this table for every use, including in different rows.

The first $`m`$ rows of a slope are arbitrary rows $`\phi(z_i)`$. The final $`k`$ rows form $`[0_{k\times s_0}\ W]`$ with $`W\in F^{k\times u}`$ arbitrary. The digits are recoverable as signed integers for large $`p`$, so $`\phi`$ is injective. The size is $`M^{(k-1)m}p^{ku}`$. The identity

```math
(1-1/k)(k-1)m+ku=kr
```

gives the size assertion.

**Separating a slope.** If some row of $`L`$ is inadmissible in its position, a matrix $`D`$ reading just that row works. Otherwise $`L\in\mathcal C`$, since the row choices have no joint constraints. Write its first parameters as $`z_i`$. Form $`D`$ with column $`i`$ equal to $`(z_i,1)^{\mathsf T}`$ for $`1\le i\le m`$, followed by the identity $`I_k`$.

Suppose $`DS=DL`$ and the first parameters of $`S`$ are $`z'_i`$. In the first $`s_0`$ columns every product entry on either side, computed with signed integer digits, has magnitude at most $`m M b^2=o(p)`$. The tail rows contribute zero there. Hence each congruence is an equality of integers for sufficiently large $`p`$. Recombine each digit block **after** this step. Row $`j\lt k`$ of the product applied to parameter block $`j`$ gives

```math
\sum_i z_{ij}z'_{ij}=\sum_i z_{ij}^2.
```

The final product row applied to the energy block gives $`\sum_i E(z'_i)=\sum_i E(z_i)`$. Therefore $`\sum_i\|z'_i-z_i\|^2=0`$ over the integers. The first $`m`$ rows agree, including all frozen auxiliary entries. The identity block now forces the two tails to agree. This proves property 1 for every table.

**Controlling projections.** We show that some table works for property 2. Split $`H=[H_0\ H_1]`$ at column $`s_0`$, and put $`j=\mathop{\mathrm{rank}} H_1`$. For uniform $`z\in\mathcal T`$ we want, simultaneously for every $`H\ne0`$ and $`w\in F^k`$,

```math
\Pr_z(H\phi(z)^{\mathsf T}=w)\le
\begin{cases}
p^{-j/2} & j\ge1,
\\ p^{-1/(8k)} & j=0 .
\end{cases}
```

For a fixed parameter in the random table, the probability of the equation is at most $`p^{-j}`$ when $`j\ge1`$, by conditioning on the digits. If $`j=0`$ and any carry affects the output, conditioning on all other choices gives probability at most $`1/b`$. If no carry affects the output, each block of columns of $`H_0`$ is a geometric progression of vectors with ratio $`b`$, since successive columns satisfy $`bH_{0,i}-H_{0,i+1}=0`$ inside that block. Thus some nonzero row evaluates a nonzero linear combination of the parameters and their squared norm. Equating this to a constant holds on at most $`2|\mathcal T|/M`$ parameters. Indeed one may fix all coordinates except one with a nonzero quadratic or linear coefficient and count roots. This case needs no random bound.

In the random cases the indicators across parameters are independent. Write $`K=|\mathcal T|`$ and let $`\theta`$ be the desired upper bound. The mean of the count is at most $`K\theta/4`$ for large $`p`$. For a sum $`Z`$ of independent indicators with total mean $`\lambda`$, Markov applied to $`e^Z`$ gives

```math
\Pr(Z\ge T)\le\exp((e-1)\lambda-T).
```

Here $`K\theta\ge Kp^{-k/2}\gg_k p^{k/2-2}`$. The failure probability is exponentially small in a positive power of $`p`$, so a union bound over at most $`p^{ks+k}`$ tests gives the promised table.

Now the first $`m`$ columns of $`HS^{\mathsf T}`$ for uniform $`S`$ are independent samples from this fixed row distribution. Hence $`\mu_H\le\theta^m`$. At most $`p^{j(k+u)}`$ matrices of size $`k\times u`$ have rank $`j`$, by factorization through $`F^j`$. We obtain

```math
\sum_{H\ne0}\sqrt{\mu_H}
\le p^{ks_0-m/(16k)}
+\sum_{j=1}^k p^{ks_0+j(k+u)-jm/4}.
```

For $`k\ge32`$, $`ks_0\le5k^3`$, $`k+u\le2k^5`$ and $`m=k^6`$, so all exponents are below $`-2`$. This proves Lemma 2.

## 3. Edges between arbitrary choices of labels

For any $`\mathcal A\subset F^{k\times r}`$ and $`\mathcal B\subset\mathcal C`$ and any label functions $`f,g`$ into $`F^{k\times s}`$, let $`e_0`$ count the pairs $`(X,S)\in\mathcal A\times\mathcal B`$ with $`f(X)=XS+g(S)`$. Then

```math
\left|e_0-\frac{|\mathcal A||\mathcal B|}{Q}\right|\le
\frac{N^2}{pQ}.
```

Indeed, use additive character orthogonality in the $`ks`$ entries. The zero frequency gives the main term. At frequency $`H\ne0`$, write $`\psi(t)=\exp(2\pi i t/p)`$ and use the entrywise pairing. The unnormalized sum has the form

```math
\sum_{X\in\mathcal A}\alpha_X
\sum_{S\in\mathcal B}\gamma_S\psi(\langle X,HS^{\mathsf T}\rangle)
```

with coefficients of modulus one. Cauchy–Schwarz in $`X`$, extending the sum of squares to the full matrix space, bounds its squared modulus by

```math
|\mathcal A|\,N\sum_Z
\left|\sum_{S\in\mathcal B\,:\,HS^{\mathsf T}=Z}\gamma_S\right|^2
\le |\mathcal A|\,N\,|\mathcal B|\,|\mathcal C|\,\mu_H
\le N^4\mu_H.
```

Sum the square roots over nonzero frequencies, divide by $`Q`$ and apply Lemma 2.

## 4. The graph and the density adjustment

Choose $`k\ge32`$ so large that $`s/(r+s)\lt\beta`$. For each sufficiently large $`n`$, take a prime $`p`$ between $`(8n^{1-\beta})^{1/(kr)}`$ and twice that quantity, using Bertrand's postulate. Thus

```math
8n^{1-\beta}\le N\ll_k n^{1-\beta},\qquad
NQ=N^{1+s/r}=o(n).
```

Let $`t=\lfloor n/((N+|\mathcal C|)Q)\rfloor`$. On the left take all triples $`(X,U,i)`$ with $`X\in F^{k\times r}`$, $`U\in F^{k\times s}`$, $`i\in\mathbb Z/t\mathbb Z`$. On the right take all $`(S,V,j)`$ with $`S\in\mathcal C`$ and labels in the same two spaces. Pad with isolated vertices to order $`n`$. For each index pair choose an independent uniform $`\xi_{XS}\in\mathbb Z/t\mathbb Z`$. Join the triples exactly when

```math
U=XS+V,\qquad i=j+\xi_{XS}.
```

Each pair of indices induces a perfect matching on the $`Qt`$ labels. The number of edges is $`N|\mathcal C|Qt`$. For large $`n`$, $`t\ge n/(2(N+|\mathcal C|)Q)`$ and $`|\mathcal C|\ge N/2`$, so there are at least $`Nn/8\ge n^{2-\beta}`$ edges.

Consider a strongly $`C_6`$-connected subgraph with at least two edges, discarding isolated vertices. Every two vertices on the same side must have **two distinct common neighbors**. Indeed, choose incident edges at the two vertices. A four- or six-cycle through these edges supplies a common neighbor, since any two same-side vertices on such a cycle have one. If there were only one, the incident edge pair at that neighbor would violate the square condition.

Two vertices above the same index have disjoint neighborhoods. Hence the active vertices select at most one label pair per index on each side. Write $`\mathcal A,\mathcal B`$ for the selected indices and $`f,g`$ for their matrix labels. Any two distinct left indices satisfy

```math
f(X)-f(Y)=(X-Y)S
```

for at least two **distinct** $`S\in\mathcal B`$, since the right indices cannot repeat. In particular the hypothesis of Lemma 1 holds. If $`|\mathcal A|\ge Np^{-a}`$, that lemma gives more than $`N/p`$ points of one affine piece with linear part $`L`$. Take the direction $`D`$ from Lemma 2 for this $`L`$. Two of the points differ by a nonzero multiple of $`D`$, by partition into parallel lines. The displayed equation forces $`DS=DL`$ for both slopes, a contradiction. We have proved $`|\mathcal A|\lt Np^{-a}`$.

For any fixed choices of indices and labels with this size restriction, Section 3 gives at most $`2p^{-a}N^2/Q`$ potential edges before testing the cyclic coordinates. Each survives independently with probability $`1/t`$, because the index pairs are distinct. Put

```math
R=\frac{N^2}{Qt}\asymp_k \frac{N^3}{n}\asymp_k n^{2-3\beta},
\qquad
\eta=\frac12\min\left\{\frac{a(1-\beta)}{kr},1-2\beta\right\}.
```

The expected number is at most $`2p^{-a}R=o(Rn^{-\eta})`$. The exponential estimate in Section 2 bounds the probability of at least $`T=Rn^{-\eta}`$ edges by $`\exp(-T/2)`$ for large $`n`$. There are at most $`(1+Qt)^{2N}`$ choices, including absence at each index. Their logarithmic count is $`O(N\log n)=o(T)`$ because $`\eta\lt 1-2\beta`$. A union bound therefore gives shifts for which every such choice spans fewer than $`T`$ edges. This bound includes every strong subgraph under consideration, and $`T`$ tends to infinity, so the one-edge case is harmless. This proves the theorem.
