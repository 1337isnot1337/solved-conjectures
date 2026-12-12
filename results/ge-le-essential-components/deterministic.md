# A deterministic construction for the integer problem

For each fixed integer $r\ge1$ construct one set $H$ of nonnegative integers including $0$ and all powers of two. For $x\ge2$ it satisfies
```math
 |H\cap[0,x]|\ll_r(\log x)^{1+1/r}.
```
The initial segment can be listed deterministically in time polynomial in $\log x$. For a set $A$ of nonnegative integers, lower asymptotic density takes the lower limit of $|A\cap[1,N]|/N$ as $N\to\infty$, and Schnirelmann density takes the infimum over $N\ge1$. For either convention, if $A$ has density $\alpha$, then $A+H$ has density at least
```math
 \alpha+\frac{\alpha(1-\alpha)}{1024(r+2)}.
```
This addresses the explicit construction gap in [Ge and Lê](https://home.olemiss.edu/~leth/papers/essential_components.pdf#page=2). [Ruzsa](https://doi.org/10.1112/plms/s3-54.1.38) already proved existence for every fixed exponent greater than one.

## A finite list of shifts

For each $d\ge1$ write $Q=2^d$. Construct a list $L_d$ of $O(d)$ residues modulo $Q$ with
```math
 \mathbb E_{s\in L_d}(1-\cos(2\pi k s/Q))\ge1/256
 \qquad(0<|k|\le Q/2).
```
Use consecutive primes $p\ge5$ up to and including the first for which their running product is at least $2^{4d}$. The last prime is $O(d)$, and $\sum_p\lceil\log_2p\rceil=O(d)$. One elementary justification is that $`\mathop{\mathrm{lcm}}(1,\ldots,2m)`$ is divisible by $\binom{2m}{m}$ by the factorial valuation formula. This binomial is at least $2^{2m}/(2m+1)$. Prime powers beyond the first contribute at most $\sqrt{2m}\log(2m)$ to the logarithm of this lcm, since each such prime is at most $\sqrt{2m}$ and contributes at most $\log(2m)$. This gives the needed lower bound for the log product of primes. Overshooting the threshold costs $O(\log(2d))$.

At prime $p$ choose a list of $M=32\lceil\log_2p\rceil$ nonzero residues $t$. For each $u=1,\ldots,p-1$ call a choice successful if its distance $`\|ut/p\|`$ to the nearest integer is at least $3/8$. At least $1/8$ of the choices work, by counting the integers in $[3p/8,5p/8]$ and using permutation by $u$. Indeed the count is at least $p/4-1\ge(p-1)/8$ for $p\ge7$, and two choices work for $p=5$.

At each step choose $t$ minimizing the new value of $\sum_u2^{-g_u}$, with $g_u$ the number of successes for $u$ so far. Break ties by the smallest representative. Averaging shows that each step multiplies the potential by at most $15/16$. Hence its final value is at most $p(15/16)^M\le2^{-M/32}$, using $(15/16)^{32}<1/4$. Each $g_u$ is at least $M/32$.

Insert $\lfloor Qt/p+1/2\rfloor\bmod Q$ in $L_d$ for each choice, retaining multiplicities. Primes dividing $k$ account for at most $2\log_2|k|\le2d$ of the sum of rounded logarithms, out of at least $4d$. For every remaining prime at least $1/32$ of its choices have $`\|kt/p\|\ge3/8`$. Rounding changes phase in turns by at most $|k|/(2Q)\le1/4$. Each of these choices contributes at least $1-\cos(\pi/4)>1/4$, proving the gap.

## Placing the lists

Use bit positions starting at zero. For every $M=2^h$, mark the interval $[0,M)$. Partition $[M,2M)$ into a tree of $r$ levels by dividing each node at depth $j-1$ into $2^{e_j}$ equal children, in increasing order. Take $e_1,\ldots,e_r$ as equal as possible with sum $h$, larger ones first. The leaves are singletons. At each internal node mark every nonempty prefix consisting of whole children, including the full node. For each marked interval $[a,b)$ include all
```math
 2^b+2^a s,\quad s\in L_{b-a},\quad 0\le s<2^{b-a},
```
in $H$, together with $0$ and the powers of two specified above.

The shifts lie in $[2^b,2^{b+1})$. Each level has total marked length at most $2M^{1+1/r}$, since a node of length $v$ with $w$ children contributes $v(w+1)/2$. Thus summing over dyadic $M\le\log_2 x$ proves the count. Trial division for the primes, integer comparisons of the dyadic potentials and rounding by integer arithmetic all have polynomial cost in $\log x$.

For $k\ge1$ cover $[0,k-1)$ by at most $r+1$ disjoint marks. When nonempty use $[0,M)$ with $M$ the largest power of two at most $k-1$, then take the prefix of whole children and descend into the one unfinished child at each level until done. Append $[k-1,k)$, represented by the single shift $2^{k-1}$. Every shift used is positive and at most $2^k$.

Average the resulting at most $r+2$ distributions with equal weights for the intervals and then uniformly within each list. A nontrivial character of the cyclic group modulo $2^k$ has the form $x\mapsto\exp(2\pi i u x/2^D)$ with $u$ odd and $1\le D\le k$. The interval containing $D-1$ contributes a gap of at least $1/256$. Indeed for a mark the leading $2^b$ is invisible since $D\le b$, and the remaining character on $s$ is nontrivial modulo $2^{b-a}$ since $D>a$. The appended bit gives phase $-1$ when $D=k$. Thus the real-part gap is at least $\gamma=1/(256(r+2))$.

## Passing to initial intervals

For $X$ of density $z$ in the cyclic group modulo $q=2^k$, the expected number of elements of $X$ that leave $X$ under a random shift, divided by $q$, is at least $\gamma z(1-z)$. Indeed expand the indicator in the orthonormal character basis with normalized counting measure. The difference between its squared norm and the real part of its expected correlation with its translate is the sum of its squared Fourier coefficients times the respective real-part gaps. The nonconstant coefficients have squared mass $z-z^2$. Therefore the union of $X$ and its shifts has at least $q\gamma z(1-z)$ points outside $X$.

For $N\ge4$ take the largest dyadic $q\le N/2$ and $X=A\cap[1,q]$ viewed as residues. In $[1,2q]$ there are both copies $X,X+q$ and at least $q\gamma z(1-z)$ further points of $A+H$ by the preceding paragraph, since all used shifts are at most $q$. In $(2q,N]$ we have $(A\cap[1,N-2q])+2q$. For Schnirelmann density write $A(m)=|A\cap[1,m]|$. Using $z\ge\alpha$ and monotonicity of $2z+\gamma z(1-z)$, we get
```math
 |(A+H)\cap[1,N]|\ge q(2z+\gamma z(1-z))+A(N-2q)
 \ge N\alpha+q\gamma\alpha(1-\alpha).
```
Now $q>N/4$. If $N<4$ and $\alpha>0$, the element $1\in A$ and $0,1,2\in H$ suffice. For lower density use $\alpha-\epsilon$ when positive in the two initial intervals, with a bounded loss when the remainder length is small, and let $\epsilon\downarrow0$.

## A single shift suffices

The deterministic set also gives a quantitative refinement of the [already solved Erdős #38](https://www.erdosproblems.com/38). For $0<\alpha<1$ equal to the Schnirelmann density of $A$ and **every** $N\ge1$, some positive $b\in H$ satisfies
```math
 \frac{|(A\cup(A+b))\cap[1,N]|}{N}
 \ge\alpha+\frac{\alpha(1-\alpha)}{3072(r+2)}.
```
In fact one may use the least prefix density through $N$ in place of $\alpha$.

For $N\ge4$, the Fourier estimate gave an **average** of at least $q\gamma z(1-z)$ elements leaving $X$. Choose one shift $s$ attaining at least this many. The preceding proof therefore used only three positive shifts, $s,q,2q$. Write $U=|A\cap[1,N]|$ and let $M$ be the greatest size of the union with one of these translates in $[1,N]$. The union with all three has size at most $U+3(M-U)$. Combining this with $U\ge\alpha N$ and the lower bound for the three-shift union proves the assertion. For $N<4$ the same argument works with the shifts $1,2$ since $1\in A$ when $\alpha>0$. The cases of prefix density zero or one are immediate.

For fixed $r$ the dependence on density is best possible up to a constant factor. Take $A$ with prefix counts $\lceil\alpha N\rceil$, which are realized since each step increases the count by zero or one. Every one-shift union has at most $\min(N,2\lceil\alpha N\rceil)$ points. As $N$ tends to infinity this bounds the possible gain by $\min(\alpha,1-\alpha)\le2\alpha(1-\alpha)$.

The positive part of $H$ is not even an asymptotic additive basis. For each fixed order $m$ it has only $O_{r,m}((\log x)^{m(1+1/r)})=o(x)$ possible sums of that order up to $x$. The [April 2026 solution of the existence question, Theorem 1](https://github.com/spicylemonade/erdos-38/blob/bcb7d915ebdde042e443760d1b26c1f9fdb24a45/38.pdf) used a random construction with counting bound $O((\log x)^6)$. See the [discussion](https://www.erdosproblems.com/forum/thread/38) also for a probabilistic argument at smaller exponents. The result here combines deterministic enumeration, all fixed exponents above one and the displayed density dependence.
