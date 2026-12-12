# A constant-factor formula and a test for Erdős 810

*Written research by Cinna Davis and GPT-6.3 Astra, 12 December 2026. [Problem](https://www.erdosproblems.com/810) · [Issue 879](https://github.com/1337isnot1337/solved-conjectures/issues/879) · [Exponent theorem](LATIN-EXPONENT.md)*

This strengthens the exponent calculation to a constant-factor estimate by a **finite optimization at the same order**. It also gives a criterion for the original worst-case problem using the same four-edge count with additional pair bounds. The criterion is an equivalence. We have not established which side holds.

## 1. A deterministic optimization for typical squares

For any set of triples $`F\subseteq X\times Y\times Z`$, identify $`F`$ with its indicator. Use independent uniform variables in their respective parts and count coincidences. Write

```math
 q(F)=\mathbb E F(x,y,z), \qquad
 h(F)=\mathbb E F(x,y,z)F(u,v,z)F(x,v,w)F(u,y,t).
```

For each $`n`$ form the number

```math
 P_n=\max\{q(F):F\subseteq[n]^3,\quad n h(F)\le24 q(F)\}.
```

Equivalently, maximize $`|F|/n^3`$ subject to at most $`24 n^3|F|`$ ordered maps of the displayed pattern into $`F`$. There is no Latin square or randomness in this optimization. The constant 24 is convenient for absorbing coincidences.

**Theorem 1.** Let $`R(L)`$ be the maximum number of selected cells in a Latin square with every fully selected rectangle rainbow. For a uniform Latin square of order $`n`$, with probability tending to one,

```math
 c n^2 P_n\ \le\ R(L)\ \le\ C n^2 P_n
```

for absolute $`c,C>0`$. The lower bound holds for every square with at most $`n^2`$ intercalates. The upper bound has exceptional probability at most $`\exp(-c n^2 P_n)`$ for sufficiently large $`n`$.

**Lower bound.** Use an optimizer as a label template. Independently give the rows, columns and symbols uniform labels in $`[n]`$. Keep a cell if its label triple belongs to the optimizer, then retain it independently with a small fixed probability $`\rho`$. There are at most $`n^3`$ rectangles repeating just one diagonal. Each survives with probability $`\rho^4 h(F)`$. An intercalate survives with probability at most $`\rho^4 q(F)`$. The expected number of retained cells minus the expected number of bad rectangles is at least

```math
 \rho n^2 P_n - 25 \rho^4 n^2 P_n .
```

Take $`\rho=1/4`$ and delete one cell from each remaining bad rectangle as needed. The typical intercalate count is [as stated in the exponent theorem](LATIN-EXPONENT.md#the-finite-inequality-and-the-result).

### A growth estimate for the upper bound

Fix once and for all a finite template $`G`$ of density $`r\in(0,1)`$ with $`h(G)=r^s`$ for some $`s>4`$. This is possible by the [progression-free construction](LATIN-EXPONENT.md#1-range-of-the-invariant). We first record a size bound. For the smallest $`k\ge0`$ with $`r^{(s-1)k}\le1/n`$, use $`k`$ independent labelings by $`G`$ of the three coordinate sets $`[n]`$ and keep all triples meeting the conditions in every labeling. Call the resulting random set $`J`$. Then

```math
 \mathbb E q(J)=r^k,\qquad
 \mathbb E h(J)\le r^{sk}+5r^k/n\le6r^k/n.
```

Indeed there are five possible equalities among variables from the same part. Each occurs with probability $`1/n`$, and on any coincidence survival of the first triple is still necessary. Without a coincidence the seven labels are independent. Some outcome therefore satisfies $`q(J)-n h(J)/24\ge 3r^k/4`$. It is feasible, so

```math
 P_n\ge \tfrac34 r^k\ \ge\ \tfrac34 r n^{-1/(s-1)}.
```

Now take an arbitrary $`U\subseteq[n]^3`$ of density $`a\ge2P_n`$. Let $`k`$ be the largest nonnegative integer with $`ar^k\ge2P_n`$. Intersect $`U`$ with the random label conditions for these $`k`$ copies of $`G`$ and denote the result by $`J`$. This time

```math
 \mathbb E q(J)=ar^k,\qquad
 \mathbb E h(J)\le r^{sk} h(U)+5ar^k/n .
```

For each possible equality fix a first triple of $`U`$. At most $`n^3`$ choices of the remaining four variables satisfy the equality, explaining the factor $`a`$ in the error. For **every** outcome $`h(J)\ge24(q(J)-P_n)/n`$ by the definition of $`P_n`$. It follows that

```math
 r^{sk}h(U)\ \ge\ (24/2-5)ar^k/n,\qquad
 h(U)\ \ge\ L_n a^s,\qquad
 L_n=\frac7n\left(\frac r{2P_n}\right)^{s-1},
```

where we used $`ar^{k+1}\lt2P_n`$.

### Applying the container argument

We give the parameter changes to [Sections 3–5 of the exponent proof](LATIN-EXPONENT.md#3-containers-on-allowed-triples), since here the coefficient $`L_n`$ depends on the order. Fix $`m=p n^2\ge C P_n n^2`$, with $`C`$ sufficiently large, and put

```math
 N_0=\epsilon p n^3,\qquad
 E_0=\tfrac14 n^7 L_n(\epsilon p)^s.
```

At every stage with $`N>N_0`$, $`a=N/n^3\ge\epsilon C P_n\ge2P_n`$ and

```math
 n L_n a^{s-1}\ge7(r\epsilon C/2)^{s-1}.
```

Thus we may absorb all five coincidence terms, obtaining $`E\ge n^7 L_n a^s/4`$ for the four-uniform edge count. With $`R=E/E_0`$ and $`\tau=(\kappa/n) R^{-1/4}`$, the two estimates needed in the iteration are

```math
 \begin{aligned}
 d\tau^{j-1}
 &\ge n^{5-j}L_n(\epsilon p)^{s-1}\kappa^{j-1}
 R^{1-1/s-(j-1)/4}\qquad (2\le j\le4),
 \\ N\tau &\le\epsilon\kappa m R^{-(1/4-1/s)} .
 \end{aligned}
```

The first meets all codegree requirements for large $`C`$. In the second, $`1/4-1/s`$ is a fixed positive constant. The same geometric sum with this exponent bounds both the total number of recorded triples and the logarithm of the total path weight. For a rainbow selection the induced hypergraph is independent. The terminal estimate is unchanged, since $`N_0`$ is the same function of $`p`$, and $`n\log^2 n=o(n^2P_n)`$ by the earlier size bound. Choosing constants in the same order proves Theorem 1.

## 2. A threshold for the unrestricted problem

A **pair density** of a template is the average of $`F`$ over one coordinate while fixing the other two. There are three kinds, one for each choice of the free coordinate.

**Theorem 2.** The following are equivalent.

1. [Erdős 810](https://www.erdosproblems.com/810) has a positive answer. There exists $`\epsilon>0`$ such that every sufficiently large $`n`$ admits an $`n`$-vertex graph with at least $`\epsilon n^2`$ edges and at most $`n`$ colors in which every four-cycle is rainbow.
2. There is a constant $`K\ge1`$ such that for each sufficiently large integer $`N`$ there is a finite template $`F`$ on three nonempty parts of arbitrary sizes with

```math
 \frac1{KN}\le q=q(F)\le\frac K N,\qquad
 h(F)\le K q^5,\qquad
 \text{every pair density is at most }K q .
```

The criterion allows repeated pairs and bad rectangles in the template.

**Forward direction.** First pass to a proper bipartite graph, losing a constant factor in density. For completeness, take a cut with at least half the edges. Make a conflict graph on its edges, joining incident edges of the same color. Two of the other endpoints have at most one such witness in the opposite part, since two witnesses would give a nonrainbow four-cycle. Thus there are at most $`\binom N2`$ conflicts for an original graph of order $`N`$. Picking vertices earlier than all their neighbors in a random order yields an independent set of expected size $`\sum_v 1/(d_v+1)`$. Cauchy–Schwarz gives $`\Omega(N^2)`$ edges in this independent set.

Pad the two vertex classes and the color set to size $`N`$ and take the colored edges as triples. Each pair lies in at most one triple, and the only maps counted in $`h`$ have all four triples identical, since a pair of distinct edges with equal color cannot have both crosses present. If there are $`m`$ triples then $`q=m/N^3`$, $`h=m/N^7`$, and each pair density is at most $`1/N`$. These give the claimed bounds with one constant $`K`$.

**Reverse direction.** Write $`a(x,y)=\mathbb E_z F(x,y,z)`$. Discard all triples above pairs with $`a(x,y)\lt q/2`$. The remaining indicator $`F'`$ has density at least $`q/2`$, and $`h(F')\le h(F)`$. In addition its intercalate count satisfies

```math
 \mathbb E F'(x,y,z)F'(u,v,z)F'(x,v,w)F'(u,y,w)
 \ \le\ 2h(F)/q\ \le\ 2K q^4 .
```

In fact the average of the last two factors over $`w`$ is at most $`\min(a(x,v),a(u,y))`$. It vanishes unless both numbers are at least $`q/2`$, in which case the minimum is at most $`2a(x,v)a(u,y)/q`$.

Build a random set of triples on three parts of size $`N`$ by independently giving each vertex a uniform label in its corresponding template part. A triple is eligible if its labels belong to $`F'`$. Retain each eligible triple independently with a small fixed probability $`\rho`$.

- The expected size is at least $`\rho q N^3/2`$.
- Two distinct triples sharing two vertices have eligibility probability at most $`K q^2`$. Condition on the shared labels and average the square of the corresponding pair density, using its maximum and its mean. Thus the expected number of retained conflicts of this kind is at most $`3\rho^2 K q^2 N^4`$.
- A rectangle on distinct rows and columns with exactly three distinct symbol vertices and one repeated diagonal has eligibility probability at most $`h(F)`$. With ordered variables as above there are at most $`N^7`$ choices, hence at most $`\rho^4 K q^5 N^7`$ such rectangles in expectation.
- If both diagonals repeat with two distinct symbol vertices, the intercalate estimate gives at most $`2\rho^4 K q^4 N^6`$ in expectation.

Since $`1/K\le N q\le K`$, the last three bounds sum to at most $`\rho q N^3/4`$ for some fixed $`\rho>0`$ depending only on $`K`$. Take an outcome with size minus these counts at least $`\rho q N^3/4`$ and delete at most one triple per conflict or bad rectangle. The survivors give a proper bipartite coloring with $`\Omega_K(N^2)`$ edges, using at most $`N`$ colors. Every remaining nonrainbow rectangle would be one of the two counted types, a contradiction. Taking $`N=\lfloor n/2\rfloor`$ and adjoining an isolated vertex if needed gives the required graph at every sufficiently large order.

## 3. Consequences and limits

A positive answer to Erdős 810 would force $`R(L)\ge c n^{7/4}`$ in **every** sufficiently large square of order $`n`$ having at most $`n^2`$ intercalates. Indeed, take the proper graph from the forward direction at order $`N=\lceil n^{1/4}\rceil`$. Its template has $`q=\Omega(n^{-1/4})`$ and $`h=q/N^4\le q/n`$. The lower-bound labeling argument in Theorem 1 works with a template of any dimensions. In particular a sequence of squares of this kind with $`R(L)=o(n^{7/4})`$ would refute the original conjectured existence.

There is a precise condition for a **typical** upper bound of that strength. Namely $`R(L)/n^{7/4}\to0`$ in probability for uniform Latin squares if and only if

```math
 \frac{h(F)}{q(F)^5}\ \longrightarrow\ \infty
 \qquad\text{uniformly over finite templates as }q(F)\downarrow0 .
```

For one direction $`P_n\le(24/n)^{1/5}`$ by the sixth-power inequality. The proposed divergence applied to optimizers then implies $`nP_n^4\to0`$, and Theorem 1 suffices. For the converse, if $`q\to0`$ along templates with $`h\le D q^5`$ for a fixed $`D>0`$, take $`n=\lfloor1/(D q^4)\rfloor`$. Then $`h\le q/n`$ and $`q=\Omega_D(n^{-1/4})`$. The label construction gives $`R(L)=\Omega_D(n^{7/4})`$ with high probability along these orders.

The finite templates in this last equivalence have no pair-density restriction. The reverse direction of Theorem 2 uses that restriction to make the expected number of conflicts small. Thus a failure of divergence alone would not establish the required family of worst-case colorings.
