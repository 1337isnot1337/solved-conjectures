# Random colours in a matrix of matchings

This is a partial result toward [Alon–Pham, Conjecture 2](https://arxiv.org/pdf/2509.02561v1#page=2). It also gives a two-sided estimate for all rectangles of a Latin square, including those whose side lengths are very different.

## Statement

Let a simple bipartite graph on $N\ge2$ vertices have a proper edge colouring. Select each colour independently with probability $p$ and keep all its edges. Let $L=\log(2N)$. For a set $A$ on the left and $B$ on the right, write $a=|A|$, $b=|B|$, $m=ab$. Let $e$ and $e_p$ count edges between these sets before and after selection.

**Theorem.** For each fixed $0\lt\eta\le1$, with probability at least $1-N^{-10}$ the following holds simultaneously for every rectangle.

```math
|e_p-pe|\le \eta pe+
 C\left(\eta^{-5/3}m^{2/3}L^{4/3}+\eta^{-1}(a+b)L\right).
```

Here and below $C$ denotes an absolute constant that can increase between bounds. With local colour degree at most $\Delta$, the additive term may be multiplied by $2\Delta$ and the failure probability increased to $N^{-8}$. This follows by greedily splitting each colour into at most $2\Delta-1$ matchings and applying the theorem separately to each layer. In a given layer distinct original colours are sampled independently. The layers can use exactly the same selection bits. One may take $\Delta\le N$.

**Corollary.** For any fixed edge colouring of the complete graph on $n$ vertices with bounded local colour degree, the graph formed by selecting whole colours satisfies, with high probability,

```math
\alpha\le C_{\Delta}p^{-3/2}\log^2(2n).
```

Indeed split a putative independent set into two nearly equal parts and use the bipartite double cover of the coloured graph, with the first part on the left and the second on the right. In the theorem with $\eta=1/2$ the left side is $pm$ and $e=m$. Thus either $m^{1/3}\le C_{\Delta}L^{4/3}/p$ or the smaller side has size at most $C_{\Delta}L/p$. Both imply the stated bound. The same reasoning rules out empty rectangles in a complete bipartite graph once both sides exceed $C_{\Delta}L/p$ and their product exceeds $C_{\Delta}L^4/p^3$.

In a finite group colour the edge between $x$ and $y$ by the inverse pair containing $xy^{-1}$. A fixed colour has degree at most two, including for nonabelian groups. The resulting random graph has exactly the law in Conjecture 2. In an abelian group the sum colouring by $x+y$ has local degree one. A Latin square gives a properly coloured complete bipartite graph by using its symbols. The independence bound also applies to the undirected Latin square graph on a common row and column index set, since an independent set must avoid every selected symbol between its two disjoint halves.

The theorem does not require an algebraic labelling. Its exponent in the corollary matches the abelian exponent of [Alon and Pham, Theorem 4](https://arxiv.org/pdf/2509.02561v1#page=3). The conjectured exponent is one.

## 1. A short description of large multiplicities

We use a standard matrix prediction argument, related to [Aaronson, Chen, Hazan, Kale and Nayak, *Online Learning of Quantum States*](https://arxiv.org/abs/1802.09025). We include the argument so the description length and the data needed to decode it are explicit.

Let $M_c$ be fixed symmetric matrices of order $N$ with operator norm at most one, indexed by at most $N^2$ colours. Given any real unit vector $v$ and $0\lt u\le1$, all numbers $v^\top M_c v$ can be predicted to additive error $u$ by a member of a fixed family with log cardinality at most $Cu^{-2}L^2$.

Start at $X=0$. Predict by $\mathop{\mathrm{tr}}(\rho M_c)$, where $\rho=\exp(X)/\mathop{\mathrm{tr}}\exp(X)$. On an error exceeding $u$, choose $D=M_c$ or $-M_c$ so that $v^\top Dv-\mathop{\mathrm{tr}}(\rho D)>u$ and replace $X$ by $X+uD$.

To see termination, put $f(t)=\log\mathop{\mathrm{tr}}\exp(X+tD)$. We have $f'(0)=\mathop{\mathrm{tr}}(\rho D)$ and $f''(t)\le1$. Indeed for $Y=X+tD$, differentiating the exponential series gives

```math
\frac{d^2}{dt^2}\mathop{\mathrm{tr}} e^{Y}
=\int_0^1\mathop{\mathrm{tr}}\left(e^{(1-z)Y}D e^{zY}D\right)\,dz
\le\mathop{\mathrm{tr}}(e^Y D^2)\le\mathop{\mathrm{tr}}e^Y.
```

In an eigenbasis of $Y$ the integrand is a sum of $|D_{ij}|^2$ times $e^{(1-z)\lambda_i+z\lambda_j}$. Bound the exponential by the corresponding convex combination of $e^{\lambda_i}$ and $e^{\lambda_j}$ and use symmetry. The logarithm subtracts a nonnegative square from the normalized second derivative.

Thus $\log\mathop{\mathrm{tr}}e^X-v^\top Xv$ decreases by at least $u^2/2$ per update. It starts at $\log N$ and is nonnegative by the largest eigenvalue bound. A list of at most $2u^{-2}\log N$ signed colours determines the final predictions. Counting all such lists proves the claim.

In a nonempty rectangle let $r_c$ denote the number of edges of colour $c$. Take $M_c$ to be the adjacency matrix of the colour matching, with zeros elsewhere. Take $v$ constant $1/\sqrt{2a}$ on $A$, constant $1/\sqrt{2b}$ on $B$ and zero elsewhere. Then

```math
v^\top M_cv=r_c/\sqrt m .
```

Fix $\tau=\eta/32$. For each integer $1\le i\le\min(a,b)$, use $u=\tau i/\sqrt m$ and multiply the predictions by $\sqrt m$. Keep the colours for which the result is at least $(1-\tau)i$. The resulting set $F_i$ satisfies

```math
\{c:r_c\ge i\}\subseteq F_i\subseteq\{c:r_c\ge (1-2\tau)i\}.
```

For fixed $a,b,i$ its possible choices have log cardinality at most $CmL^2/(\tau^2 i^2)$. The decoder requires neither vertex set.

## 2. Two simultaneous sampling estimates

Write $\xi_c$ for the selection indicator of colour $c$ and $Z_c=\xi_c-p$. For any fixed numbers $0\le w_c\le2$, Bernstein's inequality gives, except with probability $2e^{-t}$,

```math
\left|\sum_c w_c Z_c\right|
\le \tau p\sum_c w_c+C t/\tau .
```

Indeed the variance is at most $2p\sum_c w_c$ and each summand is bounded in absolute value by two. Apply this bound first to the indicators of every possible $F_i$, and second to the multiplicities truncated at **two** in every subrectangle $U,V$. With probability at least $1-N^{-10}$ we have both

```math
\left|\sum_{c\in F_i}Z_c\right|
 \le \tau p|F_i|+\frac{CmL^2}{\tau^3 i^2}
```

and, for $w_c=\min(2,r_c(U,V))$,

```math
\left|\sum_c w_c Z_c\right|\le
 \tau p\sum_c w_c+C\tau^{-1}(|U|+|V|)L .
```

For the first union bound take $t$ equal to the log family bound plus $20L$ and sum over at most $N^3$ triples. The extra term is absorbed since $m/i^2\ge1$. For the second take $t=20(|U|+|V|)L$ and count at most $N^{|U|+|V|}$ choices per pair of sizes. Empty rectangles have zero error.

## 3. Thinning the vertices

Work on the simultaneous event of Section 2 and fix any nonempty $A,B$. For a real $R\ge1$, retain vertices of $A,B$ independently with respective probabilities $q_A,q_B$ such that

```math
 q_A q_B=1/R,\qquad R(a q_A+b q_B)\le 2\sqrt{mR}+a+b.
```

Use $q_A=\sqrt{b/(aR)}$, $q_B=\sqrt{a/(bR)}$ if both are at most one. If one exceeds one, set that probability to one and the other to $1/R$. In that case the left side is at most twice the larger side length, and in fact at most $\sqrt{mR}+\max(a,b)$.

Since each colour is a matching, its retained multiplicity has law $\mathop{\mathrm{Bin}}(r_c,1/R)$. No independence between colours is needed for this auxiliary thinning. Put

```math
 \phi(r)=R\,\mathbb E\min(2,\mathop{\mathrm{Bin}}(r,1/R)),\qquad D(r)=r-\phi(r).
```

Average the second estimate of Section 2 over the thinning and multiply by $R$. This yields

```math
\left|\sum_c \phi(r_c) Z_c\right|
 \le \tau p\sum_c\phi(r_c)+C\tau^{-1}(\sqrt{mR}+a+b)L .
```

The increment of the residual is the probability that at least two successes already occurred before an additional Bernoulli trial,

```math
 d_i=D(i)-D(i-1)=
 \Pr[\mathop{\mathrm{Bin}}(i-1,1/R)\ge2]\le \min(1,i^2/R^2).
```

The bound follows by counting pairs. This quadratic decay is the reason for truncating at two. It gives $\sum_{i\ge1}d_i/i^2\le C/R$ without a logarithmic loss.

## 4. Recovering the residual

Define $\widehat D_c=\sum_{i\le\min(a,b)}d_i 1_{c\in F_i}$. The inclusions from Section 1 give

```math
 0\le \widehat D_c-D(r_c)\le
 \left\lfloor r_c/(1-2\tau)\right\rfloor-r_c\le4\tau r_c .
```

Sum the first estimate of Section 2 against $d_i$. By the triangle inequality,

```math
 \left|\sum_c \widehat D_c Z_c\right|
 \le \tau p\sum_c\widehat D_c+\frac{CmL^2}{\tau^3 R}.
```

Replacing the predictions by $D(r_c)$ costs at most $4\tau(e_p+pe)$ because $|Z_c|\le\xi_c+p$. Add the thinning estimate and use $\sum_c(\phi(r_c)+\widehat D_c)\le(1+4\tau)e$. With $E=|e_p-pe|$ this gives

```math
 E\le 4\tau E+(9+4\tau)\tau pe+
 C\left(\frac{m L^2}{\tau^3 R}
       +\frac{(\sqrt{m R}+a+b)L}{\tau}\right).
```

Set $R=(\sqrt m L/\tau^2)^{2/3}$. Absorbing $4\tau E$ proves the theorem. All randomness after fixing the simultaneous event was used only to average deterministic inequalities.
