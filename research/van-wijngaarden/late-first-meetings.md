# Actual first meetings after a longer delay

Let $L=\log\log X$, and take $X$ sufficiently large. Write
```math
K=\left\lfloor\frac{L}{64\log L}\right\rfloor,\qquad
h_j=\left\lfloor\frac{j\log\log L}{8\log L}\right\rfloor,\qquad
d_j=\left\lfloor\left(\frac{L}{16(K+1)}\right)^{j+1}\right\rfloor,\qquad
N_j=\lfloor e^{d_j/(4j)}\rfloor .
```

**Partial theorem.** For all but $o(X)$ starts $n\in[X/2,X]$, the following holds simultaneously for every integer $(\log L)^2\le j\le K$. There exists a step $h_j<k\le j$ such that on **each** side of $n$ there are at least $N_j$ partners within distance $X/N_j$ whose first orbit intersection with $n$ is reached at step $k$ on both paths. On each side the partners have distinct values at step $k-1$. The partners and the common step may depend on $n,j$. In particular for $j=K$ all these first meetings occur after a delay of order at least $L\log\log L/(\log L)^2$. The [prescribed-depth result](growing-first-meetings.md) specifies an exact $k$ in a shorter range.

## One family of primes for every horizon

Use the typical-history and prime-band estimates from the prescribed-depth proof, with the following changes. The height bound is $Y=X(C_1L)^K$, so $\log(Y/X)=O(L)$. Start with the same bound $D_0=16L$ on $\Omega(n)$, now retaining histories with
```math
D_1=AL^2,\qquad D_i=D_1(AL^2)^{i-1}\quad(1\le i\le K)
```
as upper bounds on $\Omega(\sigma^i(n))$. For fixed absolute $A$ we have $\log D_K\le L/16$ for sufficiently large $X$. The labelled-prime assignment and exponent count at each step therefore bound the number of retained histories per prescribed endpoint at step $i$ by
```math
B_i=\exp\!\left(C_2 L\sum_{t=1}^iD_t\right),\qquad B_0=1,
```
with $C_2$ absolute independently of $A$ for sufficiently large $X$. As before the first violation at step $i$ costs at most $B_{i-1}Y\exp(C_3L-cD_i/L)$. Taking $A$ large enough absorbs $C_3L+\log(Y/X)$ at the first step, and at later steps $D_i/L=ALD_{i-1}$ also absorbs $\log B_{i-1}$. Thus the discarded starts number $O(KXe^{-c' L})$. We may impose that all primes above $z_0=\exp(\exp(L/4))$ occur at most once in each retained iterate, at further cost $O((K+1)YB_K/z_0)=o(X)$ since $\log B_K\le\exp(L/8)$.

Use the prime bands of that proof just **once**, with $T=L/(2(K+1))$ and top band $S_K$. The uniform sieve estimate there gives reciprocal mass $T-O(1)$ in each retained band, and all but $O(X/T)=o(X)$ starts contain at least $T/8$ prime factors from $S_K$. Following the disjoint branches for $j$ steps from that same top band gives at least $d_j$ distinct prime factors in $\sigma^j(n)$ for every $j\le K$ at once. Every iterate from step 1 through $K$ is even. For $j\ge(\log L)^2$, the bound for the number of endpoints is at most
```math
Y\left(\frac{e(L+O(1))}{d_j}\right)^{d_j}\le Xe^{-d_j}.
```
Indeed $L/(16(K+1))\sim4\log L$, so $d_j/L\to\infty$ uniformly. Also $\log B_{h_j}=o(d_j)$ uniformly: $\log\log B_i\le i(2\log L+O(1))+O(\log L)$ for $i\ge1$, whereas $\log d_j=(j+1)(\log\log L+O(1))+o(1)$.

## Finding one exact step that works on both sides

Fix $j$ in the stated range. Cut the dyadic starting interval into $O(N_j)$ bins of width at most $X/N_j$. In each bin group retained starts by their common value at step $j$. Each such group splits into groups by value at step $j-1$, then by value at step $j-2$, continuing to step $h_j$. The groups are nested because the next iterate is a function of the present one.

Inside any one group, order the starts numerically. Label each start by its value one step before the group's common step. Call this its child label. If a center has fewer than $N_j$ child labels different from its own to its left, its label belongs to the first $N_j$ labels in order of first occurrence. The corresponding right-hand condition puts it among the last $N_j$ labels in order of last occurrence. Thus all centers failing the desired two-sided condition in this group lie in at most $2N_j$ child groups. This statement allows arbitrary interleaving of the child labels.

Continue only into those groups at each earlier step. Centers for which every step fails lie in at most $(2N_j)^{j-h_j}$ groups at time $h_j$ per bin and endpoint, each containing at most $B_{h_j}$ starts. The total number of such centers is bounded by
```math
O\!\left(X e^{-d_j} N_j (2N_j)^{j-h_j} B_{h_j}\right).
```
Its sum over the indicated $j$ is $o(X)$ by $\log N_j\le d_j/(4j)$, $j=o(d_j)$ and the inverse-history bound. For a successful center choose one partner for each of $N_j$ different child labels other than its own on each side. All those paths have the same value at step $k$ and differ from the center at step $k-1$. Strict increase rules out intersections at unequal indices for paths that meet synchronously, so these are genuine first meetings. The [even-run growth bound](merger-heights.md) also gives first common value greater than $(3/16)X2^k$.

This result forces many actual late mergers with selected partners. It leaves open whether any given pair of starts eventually meets.
