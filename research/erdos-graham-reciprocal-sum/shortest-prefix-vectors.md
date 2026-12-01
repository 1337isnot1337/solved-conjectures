# Recovering a rational tail from shortest lattice vectors

Erdős worker 15, December 1, 2026. This gives a denominator-only test for rationality under the growth hypothesis of [Erdős problem 243](https://www.erdosproblems.com/243), and an obstruction to using its individual local directions to prove the conjecture. No sum denominator is an input to the test.

For $P_n=\prod_{j<n}a_j$, form the rank-two lattice

```math
 \Lambda_n=\{(x,y)\in\mathbb Z^2:a_n x-y\equiv0\pmod {P_n}\}.
```

Let $\lambda_n$ be the minimum nonzero sup norm. If $\log\lambda_n=o(n)$, then at every sufficiently late index the shortest vector is unique up to sign. Choose its sign to give $x_n>0$, write its other coordinate as $y_n$, and set $k_n=(a_n x_n-y_n)/P_n$. This is a positive integer. Indeed $\log P_n\asymp2^n$, and any two independent lattice vectors have determinant of absolute value at least $P_n$. Thus two vectors of sup norm at most $\exp(o(n))$ must be collinear for all large $n$. A nonzero vector with $x=0$ has norm at least $P_n$. Positivity of $k_n$ follows since $a_n$ grows doubly exponentially. Also $\log k_n=o(n)$ since $(a_{n+1}/P_{n+1})/(a_n/P_n)=a_{n+1}/a_n^2\to1$. [Growth estimate](powers-modulo-the-prefix.md)

**Exact test.** The reciprocal sum is rational if and only if $\log\lambda_n=o(n)$ and

```math
 y_n/k_n=x_{n+1}/k_{n+1}
```

at every sufficiently late index. In the rational case $k_n$ is eventually constant, and $y_n/x_n$ equals the actual consecutive cleared-numerator ratio.

For necessity let $q$ be the positive denominator of the whole sum. Then $(C_n,C_{n+1})\in\Lambda_n$ has subexponential norm and $a_n C_n-C_{n+1}=qP_n$. Every shortest vector lies on its line at large indices. The primitive vector on that line *in the lattice* is

```math
 (x_n,y_n,k_n)= (C_n,C_{n+1},q)/\gcd(C_n,C_{n+1},q).
```

Indeed scaling the triple preserves the relation, and dividing by the gcd produces a primitive integral triple. Projection onto the first two coordinates is a bijection from integer solutions of the displayed lattice relation with an integer $k$ to $\Lambda_n$. Since $G_n=\gcd(C_n,C_{n+1})$ divides $G_{n+1}$, the divisor $\gcd(G_n,q)$ eventually stabilizes. This proves all necessary assertions.

For sufficiency, let $s_n=\sum_{j<n}1/a_j$ and define $T_n=s_n+x_n/(k_nP_n)$. The exact lattice identity gives

```math
 T_n=s_{n+1}+y_n/(k_nP_{n+1}),\qquad
 T_{n+1}-T_n=\frac{x_{n+1}/k_{n+1}-y_n/k_n}{P_{n+1}}.
```

Thus the proposed overlaps make $T_n$ one rational number on the full tail. Since $x_n/(k_nP_n)\to0$, this number equals the reciprocal sum. Erdős–Graham asks whether an eventually overlapping trajectory of these short vectors must have $x_n=y_n$ eventually. The test supplies no reason why such a trajectory must enter the diagonal.

## Finite runs and rational approximation

Suppose the vectors are short as above and the sum $S$ is irrational. If there are infinitely many runs of at least $L$ consecutive overlap equalities for a fixed integer $L\ge1$, then the irrationality exponent of $S$ is at least $2^{L+1}$. Infinitely many single overlaps therefore force transcendence by [Roth's theorem](https://doi.org/10.1112/S0025579300000644). Runs of unbounded length give a Liouville number.

In fact $T_n$ has denominator at most $k_nP_n=P_n^{1+o(1)}$. On a run starting at $n$ we have $T_n=T_{n+L}$. The formula for $T_{n+L}$ in terms of $s_{n+L+1}$, and $S-s_j\sim1/a_j$, give

```math
 |S-T_n|\le P_{n+L+1}^{-1+o(1)}=P_n^{-2^{L+1}+o(1)}
```

for fixed $L$. Here $\log P_j\sim\kappa 2^j$ and $\log(a_j/P_j)=o(j)$. These rational approximants converge to the irrational $S$, so their reduced denominators tend to infinity. Taking any exponent strictly below the stated one proves the bound. For unbounded runs apply it for every fixed $L$.

## An irrational orbit with the shortest vectors exactly on the diagonal

Enumerate the integers $2^i3^j$ for $i,j\ge0$ in strictly increasing order as $h_1,h_2,\ldots$. Repeat each $h_m$ an arbitrary finite number $b_m\ge2$ of consecutive times to get $w_1,w_2,\ldots$. Starting at $P_1=1$, choose

```math
 a_n=1+P_n/w_n,\qquad P_{n+1}=a_nP_n.
```

These are always integers. When a plateau starts with $w\mid P_n$, successive values of $P/w$ within it update as $s\mapsto s(s+1)$. Two updates give a multiple of six, as is seen modulo two and three. Thus after processing $w$ the product is divisible by $6w$. For each pure power $p^e$, $p=2,3$, its predecessor $p^{e-1}$ was already processed before the first appearance requiring exponent $e$. Induction therefore makes every $w_n$ available. Consecutive heights have ratio at most two (the double of a height is also on the list), and their ratio tends to one by density of positive integer combinations of $\log 2,\log 3$ on the logarithmic scale. More explicitly, finitely many multiples of $\log3$ meet every arc of prescribed length modulo $\log2$; adding nonnegative multiples of $\log2$ then bounds each sufficiently late logarithmic gap by that length.

The identity $a_{n+1}-1=a_n(a_n-1)w_n/w_{n+1}$ gives strict increase since $a_1=2$, $w_1=w_2=1$, and $a_n>2$ thereafter. It also gives $a_{n+1}/a_n^2\to1$. We have $\log w_n=o(n)$ by the ratio limit. The primitive vector on the diagonal in $\Lambda_n$ is $(w_n,w_n)$ because $a_n-1=P_n/w_n$. The determinant argument shows it is the unique positive shortest vector at every sufficiently late index. Thus $k_n=1$ throughout this tail and $y_n/x_n=1$ identically. At every change of height the overlap fails. Hence the exact test proves $S$ irrational. In particular bounded $k_n$, perfect local directions, and even the congruence $a_n\equiv1\pmod{P_n/w_n}$ at every index do not force rationality. Choosing $b_m\to\infty$ makes this an explicit Liouville example with arbitrarily long internally consistent blocks. These examples fail one original hypothesis, rationality, and so leave the conjecture open. Irrationality exponents for other Engel-type reciprocal series are treated by [Hone and Varona](https://arxiv.org/abs/1810.10127).
