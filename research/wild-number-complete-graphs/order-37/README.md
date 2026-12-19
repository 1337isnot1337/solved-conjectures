# A seven-point block at orders 37 and 38

**Theorem.** For every minimum proper edge colouring of $K_{37}$ the wild number is **25**. More than one in 3,500 partitions into eleven triples and one four-set works. The same value 25 holds for every minimum proper colouring of $K_{38}$, even with any prescribed vertex isolated in the wild edges.

This proves two cases of [Dawkins, Nappo, Tong and Zimbizi, v1, Conjecture 6.1](https://arxiv.org/html/2610.22142v1#S6). The all-orders statement remains open. This is a computer-assisted proof. See the [source and verification record](audit.md).

## From matchings to partitions

Each of the 37 colours at odd order has 18 edges, since the capacities sum to the number of edges. Each vertex misses one colour. Add a root $z$ matched to each vertex in its missing colour. This gives a one-factorization of $K_{38}$. Conversely we can take any such factorization and choose any root.

On the ordinary points join each block of a partition by a tree. A matching **passes** if these trees together with the matching connect all vertices. This is unchanged by deleting the leaf $z$. Thus a partition into 12 blocks passing all 37 matchings gives $37-12=25$ wild edges at either order. For the lower bound see [Theorem 3.11](https://arxiv.org/html/2610.22142v1#S3). Directly, a component of the wild edges of size two fails for the colour of its edge, and an isolated vertex at order 37 fails for its missing colour. At order 38 two isolated vertices fail for the colour joining them. The maximum possible component counts are therefore 12 and 13 respectively, giving the claimed lower bounds.

Call an ordinary set **closed in a colour** when that matching pairs it internally after adjoining $z$ if its size is odd. Its ordinary complement is then closed in the same colour. Let $H$ be the closed triples, with multiplicity $g(B)$ equal to the number of closing colours of $B$. Put $m=\lvert H\rvert$. Each colour closes 18 triples. At most three colours close any triple, one for each possible mate of $z$. Consequently $222\le m\le666$.

Choose uniformly a partition into a distinguished seven-set $Y$ and ten triples. We call this a frame, and write $P$ for its probability of passing all matchings. Now choose a uniform triple $A$ in $Y$ and split the block into $A$ and $Y\setminus A$. The resulting partition is uniform by symmetry. Write $p$ for its probability of passing.

## A square which measures the obstruction

For $0\le j\le10$, let $S_j$ count the choices of $A$, a set of $j$ exterior triples and a colour closing their union with $A$, divided by 35. For $1\le j\le10$, let $C_j$ count the choices of $j$ exterior triples and a colour closing their union, without any divisor. On a passing frame all $C_j$ vanish.

If a split on a passing frame fails for some colour, each component of the refined graph for that colour must meet $Y$, since joining $Y$ makes it connected. Exactly two components result. The one containing $A$ witnesses a term of some $S_j$, with root membership fixed by parity. There can be many witnesses for one failed split.

For a four-set $B$ let $g(B)$ likewise count its closing colours. Again $g(B)\le3$, now by the three possible perfect matchings. For $q=3,4$ put

```math
D_q=\frac1{35}\sum_{\substack{B\subset Y\\\lvert B\rvert=q}}(g(B)-1)_+ .
```

The endpoint counts $S_0$ and $S_{10}$ are precisely the averages of $g$ over the triples and four-sets in $Y$. In the second case use the complement. Subtracting $D_3$ and $D_4$ retains at least one witness for each failing choice even if it occurred at both endpoints.

Take $a\le1$, $w=1-a$, arbitrary $\beta_j$ and $0\le\lambda_q\le1$. Write

```math
Z=a+w\sum_{j=0}^{10}S_j+\sum_{j=1}^{10}\beta_j C_j,\qquad
D=w(\lambda_3D_3+\lambda_4D_4).
```

If a fraction $r$ of the 35 splits pass on a passing frame then $Z-D\ge1-wr$. Since $x^2\ge2x-1$, squaring gives at least $1-2wr$ there, and at least zero everywhere else. A passing split always came from a passing frame. Thus

```math
2wp\ \ge\ P-\mathbb E (Z-D)^2 .
```

We estimate the square on **all** frames. This avoids needing conditional cycle statistics under the passing event.

## Exact first and second moments

Here and below the four rational choices of coefficients are given in [obstruction.py](obstruction.py). For a single side using $b$ hub points and $j$ triples, take $b=3$ for an $S$ term or $b=0$ for a $C$ term. With $u=b+3j$ its mean is

```math
37\binom{10}j\binom{18}{\lfloor u/2\rfloor}\bigg/\binom{37}u.
```

Indeed the root edge is forced exactly when $u$ is odd. The other chosen edges can be any subset of the 18 ordinary matching edges.

For a pair of sides of ordinary sizes $s,t$ meeting in $i$ points, put $v=(i,s-i,t-i,37-s-t+i)$. The four cells are ordered as both, first only, second only, neither. For two $S$ terms use hub cell counts $(l,3-l,3-l,1+l)$ for $l=0,1,2,3$. For $S,C$ use $(0,3,0,4)$ and count both orders, and for $C,C$ use $(0,0,0,7)$. Denote this vector by $b$. Set $L(k)=(3k)!/(6^k k!)$. Require $v=b+3k$ entrywise for nonnegative integer $k$. For fixed sides the number of compatible frames, including any distinguished triples in the hub, is

```math
\prod_{\nu=1}^4 \binom{v_\nu}{b_\nu} L(k_\nu).
```

Choose the hub points cell by cell and partition the remainder. Divide by $\binom{37}7L(10)$ and by 35 per $S$ term. The exterior block counts for the two terms are $k_1+k_2$ and $k_1+k_3$. Apply the coefficients of the two terms, using $\beta_0=0$ to omit empty exterior-only sides.

For a single matching closing both sides, the root must go in the unique odd cell. If there is no such unique cell the count is zero. Otherwise the number of ordered pairs of sides for this matching is $18!/\prod_\nu\lfloor v_\nu/2\rfloor!$.

For distinct colours $c,d$, their union is a disjoint union of alternating cycles. The half-lengths sum to 19, each at least two. Distinguish the root cycle and sort the others. There are 297 types. We use the [cycle transfer](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/two-triple-cuts/joint_transfers.py) of the pinned wild-number project as follows.

* Select $u$ edges of $c$ to form the first full side. Record the bit of each edge around each cycle, beginning the root cycle with the edge through $z$ and proceeding across the $d$-edge through $z$. Let $h$ count consecutive pairs of ones cyclically, so a cycle of two bits has two adjacencies. Let $\alpha,\eta$ be the first two root bits, recording membership of $z,d(z)$ in that side. Its ordinary size is $s=2u-\alpha$.
* Exactly $h,2(u-h),19-2u+h$ edges of $d$ are inside, across and outside the full side. Delete the root edge from the appropriate count according as $\alpha+\eta$ is 2, 1 or 0. From the remaining three classes select $x,y,z'$ edges for the second side with sum $\lfloor t/2\rfloor$, using a product of three binomial coefficients. Include the root edge precisely for odd $t$. Then $i=2x+y+(t\bmod2)\eta$.
* Summing over these choices with the cell weights above counts every ordered pair once. Add the constant and first moments, the diagonal term times 37 and the distinct-colour term times $37\cdot36$. The resulting number for a type averages to $\mathbb E Z^2$ under the actual type frequencies. The calculation is symmetric in the colours after summation.

## Correction for duplicate endpoint witnesses

We expand $\mathbb E (Z-D)^2=\mathbb E Z^2+\mathbb E[D(D-2Z)]$. For a specified $B$ of size $q=3$ or 4 with $g=g(B)\ge2$, let $E_B$ denote expectation given $B\subset Y$. The probability of this condition is $35/\binom{37}q$. Pointwise $(g-1)_+\le2g/3$. Applying this to all endpoint sets except $B$ gives

```math
E_B D\le \frac{2w}3\big(\lambda_3 E_B S_0+\lambda_4 E_B S_{10}\big)
-\frac{w\lambda_q}{35}\left(\frac{2g}{3}-(g-1)\right).
```

Use this upper bound in place of $E_B D$ in the contribution

```math
\frac{w\lambda_q(g-1)}{\binom{37}q}\left(E_B D-2E_B Z\right).
```

To evaluate conditional first moments for a colour let $r$ count its ordinary edges inside $B$, and $e$ indicate whether the mate of $z$ lies in $B$. For $q=3$ the counts at $(r,e)=(1,1),(1,0),(0,1),(0,0)$ are $g,3-g,3-g,31+g$. For $q=4$ the counts at $(2,0),(1,1),(1,0),(0,1),(0,0)$ are $g,h,6-2g-h,4-h,27+g+h$ for some $0\le h\le6-2g$. These follow by counting the internal edges and the root mates.

For a side of size $u=b+3j$ the number $k$ of chosen points in $B$ is hypergeometric from choosing $b$ of the seven hub points. Given $k$, its ordinary points are uniform within $B$ and its complement. Put $c=q-2r-e$. Choose $x,y,z'$ ordinary edges from classes of sizes $r,c,18-r-c$ with sum $\lfloor u/2\rfloor$. Require $k=2x+y+e(u\bmod 2)$. Multiply the product of the three binomial coefficients by

```math
\binom{10}j
\frac{\binom qk\binom{7-q}{b-k}}{\binom7b}
\frac{1}{\binom qk\binom{37-q}{u-k}} .
```

Sum over feasible choices and colours. This is the conditional mean used above.

For four-sets divide the contribution by $\binom g2$ and take its maximum over $g=2,3$ and all indicated $h$. Charge this maximum to every ordinary alternating square. Indeed each pair of labels on a four-set gives one such square, and conversely. Add this charge times 666 times the number of nonroot squares of a type to its second moment before maximizing. For triples write $z_3$ for the number with three labels. There are $666-m-2z_3$ with two, and $666-m+z_3$ unordered colour pairs with a square at the root. Thus

```math
\max(0,666-2m)\le z_3\le\lfloor(666-m)/2\rfloor .
```

Maximize the corrected type cost separately with and without a root square. Weight the two maxima by $(666-m+z_3)/666$ and its complement, then add the two triple contributions with their exact multiplicities. The expression is affine in $z_3$, so its maximum is at an endpoint. For each $m$, take the smallest resulting upper bound over the four price vectors and round upward in units of $10^{-12}$. Call the result $U_m$.

## Numerical conclusion

The [component calculation](components.md) bounds $P$ below by $B_m-L_m$, where $B_m$ bounds avoidance of one- and two-block obstructions from below, and $L_m$ bounds the remaining loss from above. The [replay](verify_37.py) covers every integer $222\le m\le666$. In units of $10^{-12}$, the minimum of $B_m-L_m-U_m$ occurs at $m=626$ and equals

```math
193995175926-115194070659-77852683443=948421824 .
```

All four choices have $0\lt w\le 1.62967$. Hence

```math
p\ge \frac{948421824}{2\cdot1.62967\cdot10^{12}} \gt \frac1{3500}.
```

The probability is positive for each colouring separately, proving the theorem. See [reproduction and limitations](audit.md) for the exact inputs, checks and attributions.
