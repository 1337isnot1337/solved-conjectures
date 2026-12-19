# Simple cycles from dispersed path and tree contacts

Partial result for [Erdős 64](https://github.com/1337isnot1337/solved-conjectures/issues/296), 12 December 2026. This is the eg20 contribution to the separator and passage collaboration. It gives a sufficient condition for a simple lift when many returns compete for the same vertices. It does not supply the configuration in every graph of minimum degree three.

We use the [eg17 interval argument](https://github.com/1337isnot1337/solved-conjectures/blob/03e19e6a78797a9fd7d084e484e3d77db4df58fa/research/erdos-gyarfas-conjecture/EG17-TERMINALS.md#an-interval-from-different-menus), the projection method of [Nostos, Appendix A](https://zenodo.org/records/24635956) and the [tilted operator estimate](TILTED-TURNS-EG20.md). See the [source register](EG20-SOURCES.md) for related work and attribution. This is a written argument without independent review.

## A simple projection lemma with no girth hypothesis

Let $J$ be a nonempty finite loopless multigraph without isolated vertices. Suppose the multiplicity of a neighbor at each vertex $v$ is at most $d(v)/D$, where $d(v)$ is its degree counting multiplicities. Take $Z$ to be $J$ or a two-sheeted cover of $J$ with local bijections on incidences. Let $N$ be the number of darts of $Z$, counting both orientations. Here a turn is **any** ordered pair of consecutive darts, including exact reversal. Give turns of $J$ a weight $`w\in[0,1]`$ invariant under reversing a turn, and use these same weights upstairs.

**Lemma 1.** There are absolute positive constants $C,c$ with the following property. For each $`0\lt\varepsilon\lt1`$ there exists $`\alpha\in[0,1]`$ such that at **every even** length

```math
             C\varepsilon^{-2}\log(2N)\le p\le c\sqrt D
```

there is a cycle in $Z$ with simple projection to $J$ whose mean turn weight differs from $\alpha$ by at most $\varepsilon$. If $J$ is bipartite and for every dart arriving on the first side at least three quarters of its possible successors give designated good turns, one can also insist that at least $p/8$ turns are good.

**Proof.** Let $R$ reverse darts in $Z$. For real $`|s|\le r=1/100`$, use the matrix

```math
         M_s(e,f)=\frac{\exp(s w(e,f))}{d(v)}
```

when $e$ ends at $v$ and $f$ starts there, with zero entries elsewhere. Write $M=M_s$, $b=e^r$ and $\rho=\rho(M)$. The row and column sums lie between $1/b$ and $b$, so $\rho\ge1/b$. The matrix $B=RM$ is a direct sum, by tail vertex, of symmetric perturbations of the averaging projections with norm of the perturbation at most $b-1$. Thus its spectrum lies in $[-0.011,b]$. Apply [Lemma 2 of the tilted turn note](TILTED-TURNS-EG20.md#a-bound-on-powers-in-an-indefinite-inner-product) with $\sigma=1/4$ and $\tau=1/3$. There are real eigenvalues $\lambda_k$ accounting for all moduli at least $\sigma$, signs $\epsilon_k$, a matrix $X$ of eigenvector columns $x_k$ and remainders $E_i$ such that

```math
 M^i=\sum_k\epsilon_k\lambda_k^i x_k x_k^*R+E_i,\qquad
 \|X\|\le A,\qquad \|E_i\|\le A\tau^i .
```

All constants denoted by $A$ are absolute and may increase from line to line. Put $`S_j=\sum_k|\lambda_k|^j\ge\rho^j`$. At even $p$,

```math
             S_p-N\sigma^p\le\mathop{\mathrm{tr}} M^p\le N\rho^p .
```

### Avoiding a repeated projected vertex

Let $F_v$ project onto the darts with tails over $v\in V(J)$. The row sums of $F_v M$ are at most $b$ and its column sums are at most $b/D$ by the multiplicity assumption and the covering property. Consequently

```math
 \|F_v M\|\le b/\sqrt D,\qquad
 \|F_v X\|+\|F_v R X\|\le A/\sqrt D .
 \tag{1}
```

For the second estimate, use $`MX=X\mathop{\mathrm{diag}}(\lambda_k)`$ and $`RX\mathop{\mathrm{diag}}(\lambda_k)=BX`$, where $B$ commutes with $F_v$.

For $i\ge1$,

```math
          \|F_v M^i F_v\|\le b^i/D.
```

Indeed for $i=1$ this compression vanishes. For $i\ge2$ we can dominate by $b^i$ times the compression at $s=0$. In a forward walk, the choice of the penultimate new dart must put its head over $v$. In a backward walk, the last backward step must put its tail over $v$. Each has conditional probability at most $1/D$. This proves the row and column bounds. By (1), $`|\lambda_k|\le b`$ and the expansion of $M^i$,

```math
 \|F_v E_i F_v\|\le A\min(\tau^i,b^i/D)
                    \le A(b\tau)^{i/2}/\sqrt D .
 \tag{2}
```

At two fixed positions separated by gaps $i,j\ge1$ with $i+j=p$, the weight of walks repeating a projected vertex is

```math
            \sum_v\mathop{\mathrm{tr}}(F_v M^i F_v M^j).
```

Expand both powers. Two remainders cost at most $AN\tau^p$ since the ranks of $F_v$ sum to $N$. For the term with $E_i$ and the selected eigenvalues of $M^j$, (2) gives an upper bound in absolute value of $`A(b\tau)^{i/2}S_j/\sqrt D`$. Indeed,

```math
 \sum_v\|F_v x_k\|\cdot\|F_v R x_k\|\le\|x_k\|^2\le A .
```

The other mixed term has the symmetric bound. For the term with two selected eigenvalues set

```math
 H_{km}=\sum_v |x_k^*R F_v x_m|\cdot|x_m^*R F_v x_k|.
```

This symmetric matrix has row sums at most $A/D$. To see this, sum squares over $m$ in the first factor using $`\|F_v X\|`$ and in the second using $`\|F_v R X\|`$. Apply Cauchy–Schwarz over $m,v$ and (1). Thus

```math
 \sum_{k,m} H_{km}|\lambda_k|^i |\lambda_m|^j
 \le\sum_{k,m} H_{km}
       \left(\frac{i}{p}|\lambda_k|^p+\frac{j}{p}|\lambda_m|^p\right)
 \le A S_p/D .
```

By Hölder, $`S_{p-i}/S_p\le(N^{1/p}/\rho)^i`$. For $p\ge C\log(2N)$ we have $`\sqrt{b\tau}\,N^{1/p}/\rho\lt 4/5`$. Summing over at most $p$ choices of the first position for each gap, the fraction of $S_p$ lost to any collision is at most

```math
       A\left(p^2/D+p/\sqrt D+Np^2(\tau/\rho)^p\right).
```

Taking $c$ small and $C$ large makes this less than $1/4$, uniformly for every allowed tilt. This proof uses a bound on the mass of each neighbor. A large raw degree made up of parallel edges to two neighbors would give no useful conclusion.

### One center for all lengths

In the optional bipartite case the unweighted walk has probability at most $`2^{p/2}4^{-3p/8}=2^{-p/4}`$ of fewer than $p/8$ good turns. This follows by specifying the failed steps among $p/2$ visits and using conditional probabilities, even before requiring a closed walk. Thus bad rooted cyclic walks have total weight at most $`N b^p 2^{-p/4}`$. For large $C$ this is less than $S_p/8$.

Now $`f(s)=\log\rho(M_s)`$ is convex, nondecreasing and 1-Lipschitz. Indeed it is the limit as $k$ tends to infinity of $1/k$ times the log of the sum of all entries in $M_s^k$, and each summand before the log is an exponential with slope parameter in $[0,k]$. Put $z=r\varepsilon/16$. The average over $s\in[-r/2,r/2]$ of

```math
                 f(s+z)+f(s-z)-2f(s)
```

is at most $2z^2/r$ by shifting the integrals and using the Lipschitz bound at the ends. Choose $s$ attaining at most this value, once for all lengths. Take $\alpha$ to be the average of the adjacent left and right secant slopes with step $z$. Each is within $\varepsilon/16$ of $\alpha$. For walks with mean weight exceeding $\alpha+\varepsilon$, comparison to the trace at $s+z$ gives a bound on their total weight at $s$ of

```math
 e^{-pz(\alpha+\varepsilon)} N e^{p f(s+z)}
             \le N\rho^p e^{-3pz\varepsilon/4}.
```

Use $s-z$ similarly for the lower tail. Together the two tails cost less than $S_p/4$ for the stated lower bound on $p$, increasing $C$ if necessary. Since $N\sigma^p\lt S_p/8$, a positive weight remains after all exclusions. This proves Lemma 1.

## Contacts on an adjustable path

In a simple graph take distinct vertices $u_0,\ldots,u_t$. For each $1\le i\le t$ take a cell consisting of a finite family of simple paths from $u_{i-1}$ to $u_i$. Different cells are disjoint except for the one common endpoint of successive cells. The length set $A_i$ of each family has gcd of differences one or two. Write $M_i=\max A_i$.

Designate a reference path in each cell with a contact $z_i$ strictly inside it. The reference paths concatenate to $P$. Let $T$ be a tree meeting the entire union of cells exactly in the $z_i$, each a leaf of $T$. Assume

```math
                \sum_i M_i+|E(T)|\le at,\qquad a\ge1 .
```

There is no assumption that $P$ is longest. In particular the successive distances between the contacts in $T$ need not sum to $O(at)$.

For $1\le L\le t$, cut the ordered list of cells into consecutive blocks of $L$ cells with the last possibly shorter. Partition $T$ into at most $3t/L$ vertex-disjoint connected parts of diameter at most $2aL$. Such a partition exists. Root the tree and cut edges whose deeper ends have a single chosen depth residue modulo $\lceil aL\rceil$. The expected number of cuts for a uniform residue is at most $t/L$. The pieces have height at most $\lceil aL\rceil-1$.

For each $i$ let $m_i$ count the contacts having both the same path block and the same tree part as $z_i$, including itself.

**Theorem 2.** For an absolute $C_1$ the following holds for every such partition. If the graph has no cycle of length a power of two, then for every $0\lt\eta\le1$,

```math
 \#\left\{i:m_i\le \frac{\eta^9 L}{C_1 a^4\log^2(2t)}\right\}
                \lt \eta t . \tag{3}
```

In particular, for a uniform contact, letting $U$ be its path block and $V$ its tree part, the conditional entropy in nats satisfies

```math
       H(V\mid U)\le\log\!\big(C_1a^4\log^2(2t)\big)+9 .
```

**Proof.** Suppose at least $\eta t$ contacts satisfy the inequality inside (3). In particular

```math
           L\ge C_1a^4\eta^{-9}\log^2(2t) . \tag{4}
```

Make a bipartite multigraph on blocks and parts with one edge for each such contact. Discard path blocks whose sum of $M_i$ exceeds $8aL/\eta$, losing at most $\eta t/8$ edges. Peel vertices of degree less than $\eta L/16$ until none remain. There are at most $5t/L$ vertices initially, so at most $5\eta t/16$ more edges are lost. The remaining nonempty graph $J$ satisfies Lemma 1 with

```math
            D=C_1 a^4\eta^{-8}\log^2(2t)/16 .
```

At a path block call a turn between contacts $i,j$ good when $`|i-j|\ge\lceil\eta L/512\rceil`$. At most $`2\lceil\eta L/512\rceil`$ successors are bad, at most one quarter by (4) and the degree bound.

### Realizing turns

A turn inside a tree part uses the unique tree path between its contacts. A path block turn takes the segment of $P$ between its contacts, optionally replacing any entire strictly intervening cells by alternatives. A reversal has zero cost. Call the lengths before any replacements the raw lengths. Every possible length is bounded by $\lambda L$, where $\lambda=8a/\eta$.

Each good turn admits a chosen **center** about which all even changes of absolute value at most $\gamma\eta L$ are possible, with $\gamma=2^{-15}$. Indeed there are at least $\eta L/1024$ strictly intervening cells. Let $K$ be the smallest even integer at least $2^{16}a/\eta^2$. At most $\eta L/8192$ of these cells have $M_i\gt K$. Group the remaining cells in groups of $2K$, ignoring the final incomplete group. By (4), taking $C_1$ sufficiently large, there are at least $\eta L/(8192K)$ full groups. By [eg17's different-menu lemma](https://github.com/1337isnot1337/solved-conjectures/blob/03e19e6a78797a9fd7d084e484e3d77db4df58fa/research/erdos-gyarfas-conjecture/EG17-TERMINALS.md#an-interval-from-different-menus), each contributes every even change in $[-K,K]$ about some selection. Explicitly, start with change zero and retain attainable changes in that window. At each new cell choose a reference that enlarges this set if possible. If none does, the set is closed under adding every signed difference of that cell whenever the result stays in the window. Any even target in the window is a sum of such differences by Bézout. Order the summands to oppose the running sum while both signs remain, then proceed monotonically to the target. The diameter bound keeps the running sum in the window, so the target was already attained. If growth never fails, $2K$ increases fill the window. Combining groups gives the claimed center. Make choices for an unordered pair once and use the reverse paths on reversal of the turn. For all other turns take the raw length as center.

For parity, label each edge $i$ of $J$ by the parity of its distance along $P$ from $u_0$ plus its tree depth, both measured at $z_i$. Take the two-sheeted cover whose sheet changes on precisely the odd labels. A cycle upstairs has even total raw length downstairs. Indeed on the path side each raw length is the sum modulo two of two prefix lengths and on the tree side it is the sum of two depths. Each edge label is counted once.

### Hitting an exact power with a simple cycle

Apply Lemma 1 with $w$ the center divided by $\lambda L$ and $`\varepsilon=\gamma\eta/(512\lambda)`$. Here $N\le4t$. Let $p_0$ be the least even integer at least $C\varepsilon^{-2}\log(8t)$, so that

```math
                  p_0\le A a^2\eta^{-4}\log(2t)
```

for an absolute $A$. Choose $C$ large enough also to have $p_0\ge 1024\lambda/(\gamma\eta)$, then choose $C_1$ sufficiently large that $8p_0\le c\sqrt D$. At every even $p\in[p_0,8p_0]$ the lemma supplies a cycle with simple projection, at least $p/8$ good turns and total center within $\gamma\eta Lp/512$ of $\alpha\lambda Lp$ for **the same** $\alpha$. Each good center is at least $\gamma\eta L/2$ since a downward even change of at least that size is possible by (4). In particular $\alpha\lambda\ge\gamma\eta/32$.

The choices for the projected cycle are independent and always give a **simple physical cycle**. Each path block is used once, with the segment between two interior contacts avoiding both outer endpoints of the block. Thus even successive blocks have disjoint chosen paths. Tree parts are vertex-disjoint. Their paths pass through no other contact because contacts are leaves. The two families meet exactly at the ends specified by the cycle. This is where simplicity of the projection matters. For example a closed tour of a triangle and a pentagon meeting at a single cut vertex has length eight and repeats that vertex. Its support has no cycle of length eight.

If the total center is odd then at least one good turn differs in parity from its raw length. Restore that turn to its raw choice and keep it fixed. This moves the total by at most $\lambda L$. The remaining good turns supply every even change up to absolute value at least

```math
           (p/8-1)\,(\gamma\eta L-2)\ge\gamma\eta Lp/16
```

by addition of even intervals and (4). Thus every even integer in

```math
       [(\alpha\lambda-\gamma\eta/64)Lp,\,
        (\alpha\lambda+\gamma\eta/64)Lp]
```

is realized. These intervals overlap for consecutive even $p$ because $p_0\ge1024\lambda/(\gamma\eta)$ and $\alpha\le1$. Their union contains the interval from $\alpha\lambda Lp_0$ to $8\alpha\lambda Lp_0$, which contains a power of two at least four. This proves (3).

Finally $`H(V\mid U)\le\mathbb E\log(L/m_i)`$. For $x\ge0$ apply (3) with $\eta=e^{-x/9}$. The probability that $`\log(L/m_i)\ge\log(C_1 a^4\log^2(2t))+x`$ is at most $e^{-x/9}$. Integration gives the asserted bound.


## Removing the dependence on the number of contacts

A different selection uses [Liu and Montgomery, Theorem 1.1](https://arxiv.org/pdf/2010.15802v2#page=3). It trades the $\log^2(2t)$ factor for higher powers of the other parameters. In particular, for fixed $a$ the entropy bound becomes **independent of order**.

**Theorem 3.** In the setup of Theorem 2, if there is no dyadic cycle, then for an absolute $C_2$ and every $0\lt\eta\le1$,

```math
 \#\left\{i:m_i\le \frac{\eta^{15} L}{C_2 a^7}\right\}
                \lt \eta t,\qquad
 H(V\mid U)\le\log(C_2 a^7)+15 .
 \tag{5}
```

**Proof.** Call the contacts inside the braces light and suppose there are at least $\eta t$ of them. Write

```math
    h=\gamma\eta L,\qquad B=\frac{8a}{\gamma\eta^2},
    \qquad \gamma=2^{-15}.
```

Thus $Bh=8aL/\eta$. We will use $C_2$ sufficiently large, fixed after all the absolute constants below. In particular $L\ge C_2a^7/\eta^{15}$, so the elementary size requirements in the proof that constructs turn centers are satisfied and $h\ge100$.

As before, discard path blocks whose sum of $M_i$ exceeds $Bh$, losing at most $\eta t/8$ contacts. Discard also those with fewer than $\eta L/8$ light contacts, losing at most $\eta t/4$ light contacts since there are at most $2t/L$ blocks. There remain $x\ge\eta t/(2L)$ path blocks.

Refine the given partition of $T$ into connected parts of diameter at most $h/32$. The same random depth cut, with modulus $\lceil h/64\rceil$, adds at most $64at/h$ cuts for some residue. Thus the number $y$ of refined parts satisfies

```math
              y\le 3t/L+64at/h\le 32 Bx .
```

In each remaining path block take its first and last $\lfloor\eta L/32\rfloor$ light contacts. One from each list gives a good turn by the spacing in cell indices. Each list hits at least

```math
             \frac{\eta L/64}{\eta^{15} L/(C_2 a^7)}
                        =\frac{C_2}{64}(\gamma/8)^7 B^7
```

distinct refined parts. By taking half-sized sublists of distinct destinations we may require the two destination sets for this block to be disjoint. Namely, select half the guaranteed number from the first set, delete them from the second and select the same number from what remains. Keep one witnessing contact per destination in each list.

### A dense simple graph of path choices

Let $q=\lceil C_3 B^3\rceil$, where $C_3$ is an absolute constant specified below. Sample the refined parts independently with probability $1/(1024 B q)$. Choose $C_2$ so large that each destination set has expected sample size at least $16q$. By the variance bound for a binomial, the probability of fewer than $q$ in either set for one block is at most $32/(225q)$. The expected number of sampled parts is at most $x/(32q)$. By Markov's inequality applied to the number of failed blocks and the sample size, there is a sample with at most $x/(4q)$ parts and at least $x/2$ successful blocks.

Draw edges on the sampled parts, processing the successful blocks one at a time. Use each block for one edge between its two sets of sampled destinations, choosing a previously unused pair. If some block cannot be processed, a complete bipartite graph with $q$ vertices on each side has already been drawn. Keep this subgraph. If all can be processed, the resulting simple graph has average degree at least $4q$. Either way there is a simple graph $G$ of average degree at least $q$, each edge witnessed by a **different** path block and a specified pair of contacts giving a good turn.

### Hitting a scaled dyadic length

Assign each edge its integer center cost $c_e$ from the turn construction, with independent even changes through radius $h$. In particular $h/2\le c_e\le Bh$. Classify it by

```math
    \left(\left\lfloor 16c_e/h\right\rfloor,
           \ c_e+\mathop{\mathrm{depth}}(z_i)
              +\mathop{\mathrm{depth}}(z_j)\pmod 2\right)
```

using the original rooted tree and its two contacts. There are at most $36B$ classes. One class spans a graph of average degree at least $q/(36B)$. For some $h/2\le b\le Bh$ all its center costs belong to $[b,b+h/16]$ by taking $b$ to be the smallest of them.

For every even simple cycle of length $p$ in this class, the chosen block passages and the tree paths between successive ends form a simple physical cycle by the same disjointness argument as before. Its total center including tree paths is even because each edge has the same parity label, and is between $pb$ and $p(b+3h/32)$. Every even change through radius $p(h-2)$ is possible.

By [Liu–Montgomery, Theorem 1.1](https://arxiv.org/pdf/2010.15802v2#page=3), a graph of sufficiently large average degree $d$ has cycles of every even length in $[\log^8\ell,\ell]$ for some $\ell\ge d/(10\log^{12}d)$. Take $C_3$ large enough that for $d\ge q/(36B)$ this applies and ensures $\ell\ge64B$ and $\log^8\ell\le\ell/8$. Such an absolute $C_3$ exists since $d/\log^{12}d$ eventually exceeds $\sqrt d$. Take a power $2^k$ in $[b\ell/4,b\ell/2]$ and let $p$ be a nearest even integer to $2^k/b$. Thus $p\in[\ell/8,\ell]$ is an available cycle length, with

```math
       |2^k-pb|\le b\le Bh\le ph/8.
```

The distance from $2^k$ to the total center is at most $ph/8+3ph/32$, within the allowed radius, with correct parity. This gives a dyadic cycle, proving the first part of (5). Use the same tail integration as before with $\eta=e^{-x/15}$ for the entropy bound.

## Scope

This treats arbitrary orders of the tree contacts under a dispersion hypothesis at **one** scale. It needs only the total tree length, even if many consecutive contacts are joined by paths that share the same long section of the tree. The argument gives no contradiction when the contacts are highly concentrated in the same pairs of parts at all scales. Nor is a general decomposition into independently adjustable cells proved here. Both are obstacles to applying this criterion in general.
