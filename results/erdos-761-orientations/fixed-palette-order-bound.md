# A sublogarithmic order bound for every fixed dichromatic number

**Partial theorem for Erdős 761.** Let $\delta(G)$ be the maximum dichromatic number over orientations of a finite simple graph $G$. Write $L_1(x)=\ln x$ and $L_{j+1}(x)=\ln L_j(x)$ where defined. For each fixed $q\ge2$ and all sufficiently large $n$, every $n$-vertex graph with $\delta(G)\le q$ satisfies

```math
\chi(G)\le C_q\frac{\ln n}{L_q(n)}.
```

Thus for any fixed positive $\epsilon$, along any family with $n\to\infty$ and $\chi(G)\ge\epsilon\ln n$, the maximum dichromatic number tends to infinity. Theorem 2.5 of Aboulker, Havet, Pirot and Schabanel gives an $O_q(\ln n)$ bound. The argument here recovers the [two-colour estimate](https://github.com/1337isnot1337/solved-conjectures/blob/7d472aa68e2629af6a2fdeb19497c25cd44d4d6e/research/erdos-761-orientations/order-bound-at-two.md) and applies to every fixed palette. The conjecture asks for a bound depending only on $q$. [Published order bound](https://arxiv.org/abs/2403.02298) · [Erdős 761](https://www.erdosproblems.com/761)

## A probability estimate stable under taking subgraphs

Let $p_q(H)$ be the probability that a uniform independent orientation of $H$ admits a $q$-dicolouring and put $u_q(H)=-\ln p_q(H)$. This probability is positive because acyclic orientations exist. Let $\tau_K(H)$ be the smallest number of vertices whose deletion leaves an ordinarily $K$-colourable graph. We prove that for each fixed $q\ge2$ there are $c_q,B_q>0$ such that for all sufficiently large integers $K$ and all $H$ of order $n$,

```math
\tau_K(H)\le n\exp(-c_q K L_{q-1}(K))+B_q u_q(H).
```

For a subgraph $P\subseteq H$, the success event on $H$ implies success on $P$, so $u_q(P)\le u_q(H)$. If $P_1,\ldots,P_a$ are vertex-disjoint then their orientation events are independent and their costs $\sum_i u_q(P_i)$ are at most $u_q(H)$. Below we will also use independence for a fixed family of subgraphs obtained after selecting small sets.

For $q=1$ a stronger starting bound is $\tau_k(H)\le B_1 u_1(H)$ for all $k\ge6$, where $B_1=1/\ln(8/7)$. Peel vertices of current degree at most five. The $w$ remaining vertices span at least $3w$ edges if the remainder is nonempty. On $v$ vertices with $m$ edges there are at most $(1+2m/v)^v$ acyclic orientations, since indegrees determine an acyclic orientation and the number of degree sequences is bounded by the arithmetic-geometric mean inequality. Hence for $m/v\ge3$ the probability of acyclicity is at most $(7/8)^v$. The peeled part is 5-degenerate, and $p_1(H)\le(7/8)^w$. [Acyclic-orientation counting estimate](https://arxiv.org/abs/1510.05982)

## Recording one forbidden colour at each vertex

Suppose $P$ has $v$ vertices and minimum degree at least an integer $D$ sufficiently large for $q$. Choose a constant $a=a(q)\ge3$ with $q(1+2a)2^{-a}\le e^{-2}$. For a fixed vertex $q$-colouring with $m>av$ monochromatic edges, the monochromatic graph must be acyclic if it is a dicolouring. The preceding indegree bound gives probability at most $[(1+2a)2^{-a}]^v$, by monotonicity in $m/v$. Summing over at most $q^v$ colourings shows that the probability of any dicolouring with more than $av$ monochromatic edges is at most $e^{-2v}$.

Consider any particular colouring with at most $av$ monochromatic edges. Sample a set $S$ by including each vertex with probability $2\ln(D)/D$. Mark as exceptional every vertex without a sampled neighbour and every vertex with a sampled neighbour of its own colour. The expected size of $S$ plus the number of exceptions is at most

```math
v\left((1+2a)\frac{2\ln D}{D}+D^{-2}\right).
```

Indeed the no-neighbour probability is at most $D^{-2}$ and each monochromatic edge contributes at most two possible sampled endpoints. There exist $S$ and an exception set $X$ with this size bound. Record $S$, its colours and $X$. With a fixed vertex order, assign each vertex outside $X$ to the group indexed by the colour of its first neighbour in $S$. Its own colour differs from that index. Thus the original colouring uses at most $q-1$ colours in each group. The vertex order and the record determine all the groups without needing the other colours.

There are at most $\exp(C_q v(\ln D)^2/D)$ possible records. This follows by counting subsets $S$ and $X$ of size at most $O_q(v\ln D/D)$ with the binomial entropy bound and recording at most $|S|$ symbols from $[q]$. The counting bound is uniform in $v\ge D+1$.

If $p_q(P)\le2e^{-2v}$, then $u_q(P)\ge v$ and we can set aside all $v$ vertices. Otherwise, with probability at least $p_q(P)/2$, some sparse $q$-dicolouring exists. Such an orientation has at least one of the records above with all its induced groups $(q-1)$-dicolourable. By the union bound, **one fixed record** has this latter event with probability at least $p_q(P)$ divided by twice the number of records. For its groups $P_j$ the probability factors by disjointness. Enlarging $C_q$ to absorb $\ln 2$ gives

```math
\sum_{j=1}^q u_{q-1}(P_j)
\le u_q(P)+C_q v(\ln D)^2/D .
```

The record was chosen by its probability over orientations. The groups in this last inequality are fixed before evaluating their individual probabilities.

## Reducing the ordinary palette while shrinking the remainder

Write the induction hypothesis at $q-1$ as $\tau_k(J)\le f_{q-1}(k)|V(J)|+B_{q-1}u_{q-1}(J)$. For $q=2$ use $k=6$ and $f_1(6)=0$. For $q\ge3$ use the displayed inductive exponential estimate. Apply this hypothesis to each group of the fixed record. Delete its exceptional set $X$ and the deletions chosen in all groups, temporarily calling the deleted union $W$. Give disjoint ordinary palettes of size $k$ to the groups. Then $P-W$ is $qk$-colourable and, for a constant $A_q$ independent of $D,k,v$,

```math
|W|\le
\left(f_{q-1}(k)+A_q(\ln D)^2/D\right)v
 + b_q u_q(P),\qquad b_q=\max(1,B_{q-1}).
```

The bound includes $|X|$ and also covers the earlier case of setting aside all vertices.

Start with ordinary palette capacity $K$ and graph $H$. At step $i$ the current region is the induced graph $H_i$ and its capacity is $K_i=K-iqk$. Peel vertices of degree strictly below $K_i$, leaving its $K_i$-core $P$. Any proper $K_i$-colouring of $P$ after some vertex deletions extends to all the peeled vertices by reversing the peeling order. If $P$ is nonempty, apply the preceding reduction with $D=K_i$ and take $H_{i+1}=P[W]$, restoring all edges inside $W$. If $P$ is empty take $H_{i+1}$ empty. A proper $(K_i-qk)$-colouring of $H_{i+1}$ after deletions combines with the disjoint $qk$ colours on $P-W$ and then extends to the peeled vertices. Thus deleting the entire last region always suffices for an ordinary $K$-colouring of the original graph.

For $q\ge3$ set $k=\lceil A\ln(K)/L_{q-1}(K)\rceil$ with $A$ sufficiently large depending on $q$. Then $L_{q-2}(k)/L_{q-1}(K)\to1$, so $f_{q-1}(k)\le K^{-1}$ for large $K$. For $q=2$ the fixed value $k=6$ already has zero first term. Use $m=\lfloor K/(2qk)\rfloor$ steps, all with $D=K_i\ge K/2$ whenever the core is nonempty. For sufficiently large $K$, the coefficient of $v$ in the one-step bound is at most $\rho=K^{-1/2}$. Writing $n_i=|V(H_i)|$ and using $u_q(P)\le u_q(H)$ gives

```math
n_m\le \rho^m n+\frac{b_q}{1-\rho}u_q(H).
```

For $q=2$, $m$ is of order $K$, so $\rho^m\le\exp(-c_2 K\ln K)$. For $q\ge3$, $m$ is of order $K L_{q-1}(K)/\ln K$, giving $\rho^m\le\exp(-c_q K L_{q-1}(K))$. We may take $B_q=2b_q$. This finishes the induction, including the probability estimate for graphs that admit a successful orientation only rarely.

## Returning to the conjecture

If $\delta(G)\le q$, then $u_q(G)=0$. Choose an integer $K$ of order $\ln n/L_q(n)$ with a sufficiently large constant. Since $L_{q-1}(K)/L_q(n)\to1$, the deletion bound is strictly below one, so $\tau_K(G)=0$. Alternatively, taking $K=s-1$ for sufficiently large $s=\chi(G)$ gives $n\ge\exp(c_q(s-1)L_{q-1}(s-1))$. The argument still allows a sufficiently large graph at any chromatic number, leaving the order-independent question open.

## A lower bound when the requested palette grows

There is an explicit consequence when $\chi(G)\ge\epsilon\ln n$ for fixed $\epsilon>0$. With $`\log^* x`$ the least number of applications of the natural logarithm that takes $x$ to at most one, the same argument yields

```math
\delta(G)\ \ge\ \log^*n-O_\epsilon(1+\log^*(\log^*n)).
```

Since the fixed-$`q`$ constants above depend on $q$, we give the uniform estimate separately. For $r\ge1$ set $T_1(r)=6$ and, for $q\ge2$, define

```math
k=T_{q-1}(8qr),\qquad
T_q(r)=\left\lceil\exp\big(64q(r+1)(k+q+1)\big)\right\rceil .
```

For all $K\ge T_q(r)$ the deletion bound holds with first term $n e^{-rK}$ and second term $B_q u_q(H)$, taking $B_1=8$ and $B_q=2B_{q-1}$. At $q=1$ the first term can be zero. To verify the constants, take $a=8q$ in the recording argument. For $D\ge e^{100(q+1)}$, the total record size fraction is at most $x=36q\ln D/D\le1/2$. Its log count is at most $2v x\ln(e/x)+vx\ln q\le 6v x\ln D$. Including the exceptions, the factor $B_{q-1}$ and the division by two, one may take $A_q=2^{10q+10}$ in the one-step bound. With the displayed threshold and $D\ge K/2$ we have $A_q(\ln D)^2/D\le2A_q(\ln K)^2/K\le K^{-1/2}\le e^{-8qrk}$. For example the middle inequality follows from $z/2-2\ln z\ge\ln(2A_q)$ for $z=\ln K\ge64q(r+1)(k+q+1)$, where the left side increases. The induction hypothesis at $k$ therefore gives a shrink factor at most $2e^{-8qrk}\le e^{-4qrk}$. There are at least $K/(4qk)$ steps. Summing the geometric error as before gives the claimed uniform bound.

For completeness the tower height of this explicit threshold is at most $`q-1+O_r(1+\log^*q)`$. To see this, expand the recursion, writing $r_q=r$ and $r_{i-1}=8i r_i$. Thus $r_i\le 8^q q!r$. With $M=256(q+1)^2(8^q q!r+1)$, each successive threshold $y$ is at most $\exp(M(y_{\rm old}+1))$, including the ceiling. Start a comparison tower at $E_0=20M$ and put $E_{j+1}=\exp(E_j)$. Initially $M(6+1)\le E_0/2$. If $M(y_{\rm old}+1)\le E_j/2$, then $M(y+1)\le M(\exp(E_j/2)+1)\le E_{j+1}/2$. Hence $T_q(r)\le E_{q-1}$ and $`\log^*(20M)=O_r(1+\log^*q)`$ gives the stated height.

Finally set $q=\delta(G)$ and $r=2+2/\epsilon$. When $s=\chi(G)\ge\epsilon\ln n$ and $n$ is large, $n e^{-r(s-1)}<1$. If $s-1\ge T_q(r)$ the uniform estimate would imply $\tau_{s-1}(G)=0$, a contradiction. Thus $s\le T_q(r)$. Since $n\le e^{s/\epsilon}$, we obtain $`\log^*n\le q+O_\epsilon(1+\log^*q)`$. When $`q\ge\log^*n`$ the stated lower bound already holds, and otherwise substitute $`\log^*q\le\log^*(\log^*n)`$ in the error term.

## Counting disjoint cycles in a possible counterexample

Let $\nu(G)$ be the maximum number of vertex-disjoint undirected cycles in $G$. By Erdős–Pósa there is a set $S$ of at most $O(\nu(G)\ln(2+\nu(G)))$ vertices meeting all cycles. Its complement is a forest, so $\chi(G[S])\ge\chi(G)-2$. If $\delta(G)\le q$, the same orientation hypothesis holds on $G[S]$. Applying the order bound there shows that for fixed $q\ge2$ and sufficiently large $s=\chi(G)$,

```math
\nu(G)\ge \exp(c'_q sL_{q-1}(s)).
```

Indeed the size of $S$ must be at least $\exp(\Omega_q(sL_{q-1}(s)))$, and $\nu\ln(2+\nu)$ grows at most quadratically in $\nu$. Thus a hypothetical family of counterexamples must support this many independently orientable vertex-disjoint cycles even on each of its high-chromatic subgraphs. Orienting the packed cycles by themselves forces each to use at least two colours. To force more colours one also needs to use their interactions. [Erdős and Pósa, *On independent circuits contained in a graph*](https://combinatorica.hu/~p_erdos/1965-05.pdf)
