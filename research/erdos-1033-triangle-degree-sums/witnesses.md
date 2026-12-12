# Bounds on the two highest classes of a top triangle

**Partial theorem for [Erdős problem 1033](https://www.erdosproblems.com/1033).** In the finite maximizing reduction the [two-sided count](both-parts.md) gives bounds conditional on a size hypothesis. We can dispense with that hypothesis. This step works directly for unequal endpoints and does not use a numerical lower bound on the unknown optimum.

Use the [top-edge notation](top-edge.md) and assume $`M\gt P`$. The maximum class $`K=\{q=M\}`$ is independent. Let $`B`$ consist of the vertices of value $`P`$ with at least one neighbor in $`K`$. We write $`\pi`$ for the regularizing probability, $`x`$ for the original mass, $`\nu`$ for the tight triangle position law. Put
```math
\begin{aligned}
 J&=M-P,\quad v=T/\lambda,\quad h=\lambda e,\quad
 \gamma=1-2y/3,\quad \delta=M+P-1,
 \\ \alpha&=\nu(K),\quad C=\nu_Z,\quad z=(h+\delta)/(1+\lambda),
 \quad R_0=\min(C,L-C) .
\end{aligned}
```
Then $`v\ge1`$, $`\delta\ge vh`$ and $`h\gt\gamma\gt0.024`$. We have $`M=(1+\delta+J)/2`$, $`b=(1-\gamma(1+\lambda)-h)/2`$, $`L=3b-1-\delta`$. Every sampled triangle through $`Z`$ contains one member of $`K`$ and one of $`B`$. All vertices in $`B`$ and their maximum neighbors see $`Z`$, so have price at most $`k=\lambda/v`$.

**Theorem.** Every such counterexample satisfies
```math
\begin{aligned}
 \pi(K\cup B)&\le 1-r-e+R_0/T,
 \\ (T\pi-\nu)(K\cup B)&\le T(1-r)+M-1+\delta-vh,
 \\ x(K\cup B)&\lt 1-\max(Wx)+\frac{(1+1/v)R_0-\delta-h}{1+\lambda}.
\end{aligned} \tag{1}
```
In particular $`\pi(B)\ge C/k`$ and $`\pi(K)\ge C/k`$. If $`2C\gt2/3-M`$, the [maximum test](top-edge.md#consequences) gives $`\pi(K)\ge\alpha/k`$ too.

## Choose a top edge

Write $`w_i=W_{iZ}`$ and $`D_i=C(1-w_i)`$. For any top pair $`i\in K,j\in B`$ the mass missed by both outside $`Z`$ under $`\nu,\pi,T\pi-\nu`$ is respectively
```math
 C-D_i-D_j-\delta,\quad (C-D_i-D_j)/T-e,\quad \delta-Te .
```
These formulas follow by adding the two rows and using that the two neighborhoods are disjoint off $`Z`$. As before, missing amounts count fractional weights. Choose a top edge from the sampled triangles through $`Z`$ with $`C(w_i+w_j)\le L`$, possible by averaging. Then $`C-D_i-D_j\le R_0`$.

Let $`S=K\cap N(j)`$. The key estimate is
```math
 x(S)\gt\epsilon,\qquad \epsilon=x_Z-z . \tag{2}
```
Indeed all members of $`K`$ missed by $`j`$ also miss $`i`$, so $`\nu(S)\ge\alpha+\delta-R_0`$. Each member of $`S`$ has price at most $`k`$. The [maximum test](regularization.md#restrictions-on-the-largest-value) gives $`\alpha\ge M-1/3`$. It follows that
```math
 (1+\lambda)x(S)\ge(1+v)(M-1/3+\delta-R_0),\qquad
 (1+\lambda)\epsilon=(1+1/v)C-\delta-h .
```
Their difference is smallest at $`C=L/2`$ since $`v\ge1`$. Thus (2) follows from
```math
 1/3+3\delta+J-(1+1/v)L+\frac{2(\delta+h)}{1+v}\gt0 . \tag{3}
```

## A mean bound and the scalar proof

Take the nonnegative measure $`\mu=T\pi-\nu`$. Any vertex of $`K`$ sees only values at most $`P`$, and its row has weight $`Tr-M`$ under $`\mu`$. Thus
```math
 Tr-b=\int q\,d\mu\le M(T-1)-J(Tr-M).
```
Equivalently $`T(r\delta-eM)\ge M-b-JM`$. Expanding gives
```math
 \gamma(1+\lambda)+h+vh-\delta(\lambda v-1)
 -(\delta-vh)J-J^2\le0. \tag{4}
```

Suppose (3) fails. Replace $`h,\gamma`$ by $`c=3/125`$ in (4) and in the failed inequality. This decreases both left sides. We have
```math
 0\le J\le A-D\delta,\qquad
 A=(1+1/v)(0.428-0.036\lambda)-1/3-2c/(1+v),
 \quad D=4+1/v+2/(1+v) .
```
Since $`\delta\ge cv`$, further increasing $`J`$ to $`A-D\delta`$ only decreases the expression in (4). The result is concave in $`\delta`$ with quadratic coefficient $`D(1-D)`$. We prove it strictly positive at both endpoints $`cv`$ and $`A/D`$.

At $`\delta=A/D`$, multiply by $`750vD`$. We obtain
```math
 27(v^2+v)\lambda^2-(71v^2+240v+9)\lambda+72v^2+269v+357 .
```
The discriminant in $`\lambda`$ is $`81-2735v^4-2748v^3-8730v^2-34236v\lt0`$.

At $`\delta=cv`$ the expression becomes
```math
 c(\lambda+2+2v-\lambda v^2)-Q^2,\qquad
 Q=A-cvD=\frac{321+17v-72v^2-27\lambda(v+1)}{750v}.
```
It is concave in $`\lambda`$. The allowed interval has $`\lambda\ge1`$, $`Q\ge0`$. At $`Q=0`$ we have just proved the result. At $`\lambda=1`$ the quantity $`Q`$ decreases in $`v`$ and is negative at $`v=2`$. For $`1\le v\le1.2`$ use $`Q\le0.283`$ and $`3+2v-v^2\ge3.96`$. For $`1.2\le v\lt2`$ use $`Q\le0.2`$ and $`3+2v-v^2\gt3`$. Both give strict positivity. This contradicts (4), proving (3) and hence (2).

## Applying the two-sided count

Use $`U=N(S)`$ and $`H=V\setminus(U\cup\{Z\})`$. Any member of $`B`$ misses at most $`\epsilon`$ of $`K`$ in $`x`$-mass, by using a top pair through that member. Therefore by (2) it must see a member of $`S`$. In the [two-sided count](both-parts.md#degree-class-criterion) the witness class $`R`$ is exactly $`B`$. Moreover $`x(B)\ge v x_Z\gt\epsilon`$ by the paired positions of mass $`C`$. Consequently some point of $`H`$ misses all of $`S\cup B`$, and $`x(S\cup B)\lt x(H)\le1-\max(Wx)`$. This point misses $`\pi`$-mass $`1-r`$ and $`\mu`$-mass at most $`T(1-r)+M-1`$. Add the bounds for the mass of $`K\setminus S`$ missed by both ends of our chosen pair. This proves (1).

## How much mass is on top edges?

Write $`K_*`$ for the vertices of $`K`$ that see $`B`$. Set
```math
\begin{aligned}
 A&=\nu(K_*\cup B),\qquad
 \beta=\nu(K_*)+\max_{i\in K_*}\sum_{v\in B}W_{iv}\nu_v,
 \\ a&=M-1/3,\qquad \theta=1/3+\delta,
 \\ s&=\begin{cases}
 0 & P\gt b,
 \\ \min(1/3-\alpha,\alpha-a)&P\le b .
 \end{cases}
\end{aligned}
```
Then
```math
 \theta-s\le\beta\le\min(A,1/3+C),\qquad
 D_i+D_j\le d_*:=\min(C-\delta,\beta-\theta+s)
 \quad\text{on every top edge}. \tag{5}
```
Indeed $`K`$ is independent. For fixed $`i\in K_*`$, also $`N(i)\cap B`$ is independent, since $`2P+M\gt3b`$. A tight triangle containing both a maximum and a vertex of value $`P`$ must meet $`Z`$. This proves the upper bounds.

For a top edge $`ij`$ with $`i\in K_*`$, the probability a sampled triangle contains no maximum is $`1-3\alpha`$. On each such triangle $`i`$ sees at most one position. Let $`3\xi_i`$ be the probability of a triangle with no maximum on which $`i`$ sees none. The maximum test counting positions can now deduct both this loss and the loss at $`Z`$. It yields
```math
 M\le 1/3+\alpha-D_i-\xi_i .
```
Indeed $`i`$ can see at most two positions when a maximum is present, and on the triangles through $`Z`$ the sum of the entries is at most $`1+w_i`$. In particular $`\xi_i\le\min(1/3-\alpha,\alpha-a)`$.

On a triangle with no maximum, first suppose $`j`$ sees at most two positions. The total amount missed by both is at least one minus the sum of the entries from $`i`$ into its positions in $`B`$. To check this, the only case needing attention is when $`j`$ sees two and $`i`$ sees the third. The omitted position for $`j`$ has value at least $`P`$ by replacement, and at most $`P`$ by its adjacency to $`i`$. Hence it belongs to $`B`$. If instead $`j`$ sees three, all labels are at least $`P`$, so $`P\le b`$, and $`i`$ sees none. These triangles therefore lose at most $`s`$ in position mass from the count.

On a triangle through $`Z`$, write $`m,p`$ for its positions in $`K,B`$. Off $`Z`$ at least $`1-W_{ip}`$ is missed by both, since $`W_{im}=0`$ and $`j`$ cannot see both $`m,p`$. Finally each position in $`K\setminus K_*`$ is missed by both, disjoint from both previous counts. Combining the three contributions gives
```math
 C-D_i-D_j-\delta
 \ge 1/3-\alpha-s+C-\sum_{v\in B}W_{iv}\nu_v+\alpha-\nu(K_*),
```
which proves (5).

Every vertex counted by $`A`$ has $`D_i\le d_*`$. On the paired positions of mass $`2C`$ the sum bound in (5) is stronger. Integrating gives
```math
 L\ge A-(A-C)d_*/C
 \ge\beta-(\beta-C)d_*/C .
```
In particular, if $`\delta\gt s`$, put $`j=\beta-1/3\gt0`$. Since $`C\ge j`$, the estimate simplifies to
```math
 L\ge j+\frac{\delta-s}{3j}\ge2\sqrt{(\delta-s)/3}. \tag{6}
```
When $`P\gt b`$ this recovers the full square-root bound of the [equal endpoint argument](equal.md). For all $`P`$ one also has
```math
 L\ge C+\delta+(\alpha-C)\max(0,1-(\alpha-a)/C).
```
Use the top pair bound on the paired positions and $`D_i\le\alpha-a`$ on the remaining maximum positions. Since all vertices counted by $`A`$ have price at most $`k`$, (1) gives corresponding upper bounds on $`A`$, for example $`A\le k(1-r-e+R_0/T)`$.

The [exact symbolic checks](check_witnesses.py) verify the scalar reductions for (2). These inequalities are necessary conditions only. The unrestricted case remains open in this work. No independent review or Lean verification.
