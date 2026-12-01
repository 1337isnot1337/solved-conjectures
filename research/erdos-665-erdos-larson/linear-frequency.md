# Frequency of sizes admitting a field representation

For fixed $C>0$ let $N_C(X)$ count the integers $3\le v\le X$ admitting an Erdős–Larson design of minimum block size strictly greater than $\sqrt v-C$ representable over some field or division ring. Then
```math
N_C(X)\sim
\begin{cases}
 2k(C)\sqrt X/\log X,&0\lt C\le1,
 \\ 2(C-1)X/\log X,&C>1,
\end{cases}
\qquad
k(C)=
\begin{cases}
3,&0\lt C<1/2,
\\ 5,&C=1/2,
\\ 7,&1/2\lt C<1,
\\ 9,&C=1 .
\end{cases}
```
The first-order change at $C=1$ comes from the passage from a bounded number of allowable sizes per prime order to intervals of length proportional to that order. For the full problem the order set may also contain nonclassical planes of unknown orders.

For $C\le1$ the [exact abstract classification](small-deficits.md) and the [field representation theorem](field-representations.md) give exactly $k(C)$ sizes per sufficiently large prime power, with possible overlaps between nearby orders. We account for these overlaps below.

## Rounding inside a shell

Take $n$ such that $V(n-1)<v\le V(n)$, where $V(n)=n^2+n+1$, and put $w=v-n^2$. Let $q=n+d$ be the next prime power at or above $n$. Only bounded $d$ can contribute for fixed $C$, by the field representation theorem. Fix any such bound $D$ large enough to include all contributing $d$ and also $C+1$. Uniformly for $0\le d\le D$, apart from a bounded number of sizes near the square and the two ends of the shell, the representable optimum is exactly
```math
b_{\rm lin}(v)=
\begin{cases}
 n-d-2,&w<0,
 \\ n-d-1,&w>0.
\end{cases}
```

Indeed the [two roundings](linear-optimum.md) give the lower rounding at least, and
```math
\frac{v}{q+1}=n-d-1+\frac{(d+1)^2+w}{n+d+1}.
```
Its floor has the claimed values away from those three bounded margins. If the optimum strictly exceeded $v/(q+1)$, it would still differ from $\sqrt v$ by $O_D(1)$. Hence it would be attained in a classical plane of order $t=n+O_D(1)$, with $t\ge q$. Every hole must then lie on a line carrying at most one retained point, since a pencil through any other hole partitions the design into $t+1$ blocks and gives $b_{\rm lin}(v)\le v/(t+1)$. The number $e$ of these exceptional lines is bounded in terms of $D$ because there are only $O_D(n)$ holes. The hole count is $et+O_D(1)$ by first counting each of the $e$ lines and then correcting their intersections and their at most $e$ retained trace points. Thus $v=t^2+(1-e)t+O_D(1)$ and $w$ is within $O_D(1)$ of an integer multiple of $n$. In this shell that happens only near its ends or the square. This proves the rounding statement.

Now $\sqrt v=n+w/(2n)+O(1/n)$ uniformly in the shell. Across the two bulk halves the deficits are $d+2+w/(2n)$ below the square and $d+1+w/(2n)$ above, up to $O(1/n)$ errors. Together they cover $[d+1,d+2]$ on a mesh of step $1/(2n)$ up to endpoint errors. Write $[u]_0^1=\min(1,\max(0,u))$. The number passing the strict test in this shell is therefore
```math
 2n[C-d-1]_0^1+O_D(1).
```

## Summing without repeated prime orders

Put $Y=\sqrt X$. Higher prime powers through $Y+O_D(1)$ number $O(\sqrt Y\log Y)$. They contribute $o(Y/\log Y)$ sizes to the small-$`C`$ count and $o(Y^2/\log Y)$ to the large-$`C`$ count. Distinct primes separated by a fixed positive difference $h$ occur in at most $O_h(Y/\log^2 Y)$ pairs through $Y+O_D(1)$. For odd $h$ only pairs involving two are possible. For even $h$, sieve the simultaneous avoidance of $0,-h$ modulo primes, excluding the finitely many primes dividing $h$ and treating primes in the initial sieve range separately. This is the standard two-prime upper bound. [Tao and Teräväinen, Lemma 3.2](https://doi.org/10.1112/jlms.12663)

Consequently the primes having another prime power within $O_D(1)$ can be removed at negligible cost on the corresponding scales, including the primes close to higher powers. For $C\le1$, an isolated $q$ gives $k(C)$ distinct sizes, none shared with another order. Applying the prime number theorem gives the first assertion, since changing the cutoff on $q$ by $O_D(1)$ changes the count by $O_D(1)$.

For $C>1$ an isolated prime $q$ is the next prime power in every contributing shell $n=q-d$, $0\le d\le D$. These shells together give
```math
 2q\sum_{d=0}^D[C-d-1]_0^1+O_D(1)=2q(C-1)+O_D(1).
```
The finitely many shells straddling the cutoff cost $O_D(Y)$. Partial summation of the prime number theorem gives $\sum_{q\le Y,\ q\ {\rm prime}}q\sim Y^2/(2\log Y)$, proving the second assertion.
