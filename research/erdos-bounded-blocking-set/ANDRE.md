# When Frobenius graphs suffice in André planes

We characterize when a family of André presentations admits blocking sets with uniformly bounded line intersections whose affine points lie on a bounded number of translated Frobenius graphs. The obstruction allows arbitrary thinning of those graphs. It concerns only this construction in the given coordinates. [Erdős problem 1159](https://www.erdosproblems.com/1159) remains open.

[Heinz1729, *Cross-repair*, Appendix D, Theorems 1 and 2](https://github.com/Heinz1729/erdos1159-shallow-blocking/blob/136907eb62ee5a6459ef9aad180c9b623e67cde0/archive/milestones/cross/Cross-repair.html) already treats every fixed base of size at least three and gives a further bound using common subfields. We use the same norm and kernel calculations to study which graphs can work when both degrees grow. [The comparison below](#relation-to-earlier-bounds) spells out the overlap.

## The parameter

As in [the semilinear theorem](TWISTS.md), take $K=\mathbb F_{p^n}$, $n=dh$, with $N_d$ the norm to $\mathbb F_{p^d}$. Let $Q=p^n$. The non-axis directions are

```math
 U_a=\{(x,a x^{[t(N_d(a))]}):x\in K\},\qquad a\in K^\times ,
 \qquad t:\mathbb F_{p^d}^\times\longrightarrow d\mathbb Z/n\mathbb Z .
```

Here $[i]$ means the $i$-fold prime-field Frobenius. We include the constant assignments. All norms below are between the indicated finite fields.

Given $0\le k\lt n$, put $b=\gcd(k,d)$ and let $N_{d,b}$ denote the norm from the degree $d$ field to the degree $b$ field over $\mathbb F_p$. For $u\in\mathbb F_{p^b}^\times$ define

```math
 s(k,u)=
 \max_{\substack{z\in\mathbb F_{p^d}^\times\\N_{d,b}(z)=u}}
 \gcd(n,k-t(z)),\qquad
 \gamma=\min_{k,u}s(k,u).
```

The maximum is over a nonempty norm fibre. The quantity $\gamma$ is computed from the assignment on the base field, without enumerating points of the plane.

**Theorem.** For a family of such presentations the following are equivalent.

1. There are uniform bounds on the characteristic $p$ and on $\gamma$.
2. There are positive integers $C,M$ such that each plane has a blocking set with at most $C$ points per line whose affine part is contained in the union of at most $M$ translates of graphs
   $`W_{c,k}=\{(x,c x^{[k]}):x\in K\}`$, where $c\in K^\times$. Both parameters and the translating vectors may vary between graphs.

More precisely, (2) implies $p^\gamma\le CM$. For (1) put $s=\gamma$ and $R_s=(p^{s+1}-1)/(p-1)$. One may use $M=p^s R_s$ and $C=1+Mp^s$ in each presentation.

## Exact largest intersection

Fix $k,c$ and set $u=N_b(c)$, where $N_b$ is the norm from $K$ to $\mathbb F_{p^b}$. The largest intersection of this graph with an affine line is exactly $p^{s(k,u)}$.

Indeed, fix a base norm $z$, write $j=t(z)$ and $g=\gcd(n,k-j)$. A nonzero solution of $c x^{[k]}=a x^{[j]}$ exists precisely when

```math
 a=c\,x^{[k]}/x^{[j]}
```

for some $x\ne0$. If it exists there are exactly $p^g-1$ nonzero solutions, by taking ratios and using the fixed field. After taking $N_d$, the possible values on the right are

```math
 N_d(c)\,w^{[k]}/w,\qquad w\in\mathbb F_{p^d}^\times .
```

Here $j$ is divisible by $d$ and $N_d$ is surjective. The ratios $w^{[k]}/w$ form the entire kernel of $N_{d,b}$ since they have norm one and their number is $(p^d-1)/(p^b-1)$. By transitivity $N_{d,b}(N_d(c))=N_b(c)$. Thus some slope of norm $z$ gives a nonzero solution exactly when $N_{d,b}(z)=u$. This proves the maximum for lines through zero, since both axes meet the graph once. For a fixed direction, every nonempty intersection with a parallel line is a coset of the intersection subspace. This proves the assertion.

In particular, each translated graph is covered by at most $Q/p^\gamma$ parallel lines, by taking an attaining direction and partitioning the graph into cosets of its intersection subspace. A set with at most $C$ points per line can take at most $CQ/p^\gamma$ points from that graph. For a blocking set as in (2), the line at infinity contains at most $C$ selected points. If $C<Q+1$, some direction is missing there. Its $Q$ parallel lines require at least $Q$ affine points. Hence $Q\le MCQ/p^\gamma$. If $C\ge Q+1$, the claimed inequality is automatic, taking $M\ge1$. As $\gamma\ge1$, this proves (1).

## Covering by graphs without increasing the parameter

Choose minimizing $k,u$ and $c$ with $N_b(c)=u$. The graph $W=W_{c,k}$ meets each direction in prime-field dimension at most $s$. First suppose $n>s$.

If $d>s$, take $D\subset\mathbb F_{p^d}$ of prime-field dimension $s+1$. The $R_s$ scalar inverse images of $W$ obtained as in [the covering argument](TWISTS.md) suffice for all directions simultaneously. All directions are stable under those scalars. In particular there is no dependence on the number of different twist values.

If $d\le s$, take $D\subset K$ of dimension $s+1$. Apply the same covering argument separately for each occurring twist $j$, using $D_{\lambda,j}(x,y)=(\lambda x,\lambda^{[j]}y)$. There are at most $p^d-1$ twists. The new coefficient of the inverse image is

```math
 c'=c\,\lambda^{[k]}/\lambda^{[j]}.
```

Because $b$ divides both $k$ and $j$, the numerator and denominator of the scalar ratio have the same norm $N_b(\lambda)$. Thus $N_b(c')=u$. **This preserves the intersection bound even for directions of other twists.** The horizontal and vertical lines meet every graph. Thus at most $p^sR_s$ graphs suffice and each contributes at most $p^s$ points to any affine line.

Include the vertical point at infinity to finish. If $n=s$, use the entire line at infinity alone. Its largest intersection is $Q+1=p^s+1$, and its affine part is empty.

## Prime extension degree

Suppose $h$ is prime and does not divide $d$. Say that a divisor $b$ of $d$ qualifies if there is a fibre of $N_{d,b}$ on which $t$ omits at least one of the $h$ possible values. Such a divisor exists because $b=d$ has singleton fibres. Then

```math
 \gamma=\min\bigl(h,\ \min\{b:b\mid d,\ b\text{ qualifies}\}\bigr).
```

Indeed for $b=\gcd(k,d)$ all the terms defining $s(k,u)$ have the same factor $\gcd(d,k-t(z))=b$. The remaining factor is either one or $h$, with the latter attained if some twist in the chosen fibre agrees with $k$ modulo $h$. The $h$ multiples of $d$ modulo $n$ have distinct residues modulo $h$. Thus a nonqualifying $b$ costs $bh$. For a qualifying $b$, choose $k$ congruent to $b$ modulo $d$ and to the omitted value modulo $h$. The Chinese remainder theorem gives cost exactly $b$. The choice $b=1$ always has cost at most $h$, proving the formula. If instead $h$ divides $d$ then $k=1$ gives $\gamma=1$ immediately.

In particular take **characteristic two and distinct primes $d,h$**. In the fibre for $b=1$ there is only one possible value of the norm. The value of the parameter distinguishes the following cases.

* If even one twist is absent, $\gamma=1$. The three scalar copies from a two-dimensional prime-field subspace of the base field meet every affine line at most six times in total. Adding the vertical point keeps the cap at six since a vertical line gets at most four points.
* If every twist occurs, $\gamma=\min(d,h)$. Every blocking set supported in the affine part on at most $M$ translated Frobenius graphs has cap at least $2^{\min(d,h)}/M$, even if only selected points of each graph are used.

Take primes $d>h$ with $h$ tending to infinity. Both choices are possible since $2^d-1\ge h$. The first conclusion even applies to assignments using $h-1$ twists. This separates two families with growing base field, growing relative degree and growing numbers of twists. The second conclusion concerns only the specified graph construction.

## Relation to earlier bounds

In [Appendix D of *Cross-repair*](https://github.com/Heinz1729/erdos1159-shallow-blocking/blob/136907eb62ee5a6459ef9aad180c9b623e67cde0/archive/milestones/cross/Cross-repair.html), Heinz1729 chooses two coefficients $c$ with different base norms. For each, the graph exponent is $t(N_d(c))+d$. A direction can have nontrivial kernel against at most one of the two graphs. Theorem 1 there obtains a bound of $p^d+1$ for every assignment when $p^d\ge 3$, using just those graphs and the vertical point at infinity. This is already a better fixed-base guarantee than the general semilinear estimate with $m=p^d-1$.

Theorem 2 there writes $p^d=r^v$ with $r>2$. It gives $r^{h_0}+1$, where $h_0$ is the largest divisor of $h$ coprime to $v$. In particular, if every prime factor of $h$ divides $d$, the odd-characteristic bound $p+1$ follows by taking $r=p$. We claim no priority for these cases. When $p=2$ and $d,h$ are distinct growing primes, the base field has no proper subfield of order greater than two. The earlier estimates then grow with $d$. The distinction above concerns the minimum over norm fibres and the obstruction for boundedly many translated graphs, even after thinning. It gives no optimality claim for the bound six or for unrestricted blocking sets.
