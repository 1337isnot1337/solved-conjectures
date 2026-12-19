# Large transversals at every independence ratio below one half

For a graph $G$ write $\alpha(G)$ for its independence number and $h(G)$ for the least number of vertices meeting all independent sets of size $\alpha(G)$.

**Theorem.** For every fixed $0<c<1/2$, for all sufficiently large $n$, some graph of order $n$ satisfies

```math
 \alpha(G)\ge cn,\qquad h(G)\gg \frac n{(\log n)^{75}} .
```

In particular no power saving from $n$ is possible, even at any one such density. This is a **partial result** on the [Bollobás–Erdős–Tuza question](https://github.com/1337isnot1337/solved-conjectures/issues/1631). A lower bound with a logarithmic loss still permits $h(G)=o(n)$.

The mechanism is an [amplification lemma](amplification.md) using [assignments](assignment.md) and [a network checking distinctness](routing.md). The network makes it possible to verify a large number of targets without each sender storing their list. We apply the lemma twice. First we obtain graphs with a fixed power lower bound at a high independence ratio. Then we use small copies of these graphs to absorb accidental exclusions in a much larger construction.

## 1. Fixed blocks

For every $0<\rho<1/2$ and constant $C$ there is a finite graph $J$ with

```math
 \alpha(J)>\rho |V(J)|,\qquad h(J)>C.
```

This follows from [Alon, Theorem 1.4](https://arxiv.org/pdf/2103.05998v2#page=2). To spell out the parameters, use an even dimension $l$, and join two binary strings when their Hamming distance exceeds $l-2r$. Fix an integer $r>2^{\lceil C\rceil}$ and then take $l$ sufficiently large. By the [diameter theorem calculation in Alon's proof](https://arxiv.org/pdf/2103.05998v2#page=3), a ball of radius $l/2-r$ is a maximum independent set. Its density tends to $1/2$ because the central binomial probability is $O(l^{-1/2})$ and $r$ is fixed.

There is an elementary avoidance argument for this fixed $C$. Write any at most $C$ forbidden strings as rows. Pair identical columns as far as possible, leaving at most $2^{\lceil C\rceil}$ unpaired. Make a centre with opposite bits on each pair and arbitrary bits elsewhere. Its distance to every row is at least $(l-2^{\lceil C\rceil})/2>l/2-r$. The ball avoids every forbidden string.

## 2. A first application

Fix $0<c_1<1/2$, and take a fixed graph $J$ from Section 1 with independence ratio strictly above $c_1$ and $h(J)>122^2$. Write $b_0=|V(J)|$. Choose $0<\lambda<1$ with $\lambda\alpha(J)/b_0>c_1$.

For a desired order $v$ take $N=\lfloor\lambda v/b_0\rfloor$ and $Q=\lceil N^{1/120}\rceil$. For large $v$ the hypotheses of the [amplification lemma](amplification.md#1-the-amplification-lemma) hold. Indeed $Q$ eventually exceeds $b_0$ and $\lceil\log_2(4N)\rceil$, while $Q\le N^{1/30}$ and $d=\lceil\log_Q(2N+1)\rceil\le122$. The graph has order $Nb_0+o(N)\le v$ and independence number at least $N\alpha(J)>c_1 v$. Pad it to order $v$ by adding a clique joined completely to the graph. The independence number exceeds one, so this changes neither the maximum sets nor $h$. The result $J_v$ satisfies

```math
 \alpha(J_v)>c_1 v,\qquad h(J_v)\gg_{c_1} v^{4/5}
```

for **every** sufficiently large $v$, since $N/Q^{24}\asymp N^{4/5}$.

## 3. The second application

Given $c$ in the theorem choose $c<c_1<1/2$ and $0<\mu<1$ with $\mu c_1>c$. For the desired order $n$ put

```math
 b=\lceil(\log_2 n)^3\rceil,\qquad Q=b,\qquad
 N=\lfloor\mu n/b\rfloor,\qquad J=J_b .
```

Now $h(J)\gg_{c_1} b^{4/5}$ grows at least as fast as a positive constant times $(\log n)^{12/5}$. This exceeds $d^2=O((\log n)^2)$ for large $n$. The other size conditions hold since $Q$ is polylogarithmic and exceeds $\lceil\log_2(4N)\rceil$. Apply the amplification lemma again. The order $Nb+o(N)$ is at most $n$, and the independence number is at least $N\alpha(J)>cn$ for large $n$. Pad as before. We get

```math
 h(G)>\lfloor N/Q^{24}\rfloor,\qquad
 N/Q^{24}\asymp_c n/b^{25}\asymp_c n/(\log n)^{75}.
```

One can take $\mu>1/2$ throughout, giving an absolute implied constant in the theorem, with the threshold for $n$ depending on $c$. This proves the claim. $\square$

## 4. Scope

[Alon's Theorem 1.3](https://arxiv.org/pdf/2103.05998v2#page=2) gives a square-root lower bound above independence ratio $1/4$. The fixed blocks used here come from his Theorem 1.4. His Proposition 1.5 bounds $h(G)$ in **regular** graphs of independence ratio at least $1/4+\varepsilon$. Our graph need not be regular. The density range for an unbounded lower bound is sharp. At $\alpha(G)\ge n/2$ we have $h(G)\le 2$ by [Dong and Wu, Theorem 1](https://arxiv.org/pdf/2102.13306v3#page=2). Indeed $h(G)>2$ would give $(2,0)$-stability and hence $\alpha(G)\le\lfloor(n-1)/2\rfloor$.

This concerns **maximum-cardinality** sets. For inclusion-maximal sets see the distinct [Erdős #611 problem](https://www.erdosproblems.com/611). For sources and the earlier bounds see [the audit](audit.md).
