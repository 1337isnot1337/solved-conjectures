# Finite boxes and the connective constant

[Issue 2462](https://github.com/1337isnot1337/solved-conjectures/issues/2462) · Locality and quantitative rate at https://github.com/1337isnot1337/solved-conjectures/blob/research/research/square-lattice-saw/LOCALITY.md · Source and scope at https://github.com/1337isnot1337/solved-conjectures/blob/research/research/square-lattice-saw/SOURCES.md · Small checks at https://github.com/1337isnot1337/solved-conjectures/blob/research/research/square-lattice-saw/check.py

**Partial result, 14 December 2026.** [ProofAtlas 405 on 14 December](https://www.proofatlas.ai/open-problems/#problem-exact-value-of-the-connective-constant-of-the-square-lattice) asks for the exact square-lattice connective constant. Its value remains open here. We bound the error of replacing the whole lattice by a tube or a finite collection of box polynomials. The proof applies to every fixed dimension $d\ge2$.

Let $c_n$ count nearest-neighbor self-avoiding walks of length $n$ from zero in $`\mathbb Z^d`$. Write $`\mu=\lim c_n^{1/n}`$. In the tube $`\mathbb Z\times\{0,\ldots,m-1\}^{d-1}`$ let $\mu_m$ be the analogous rate with the maximum over starting vertices. Both limits exist by submultiplicativity. All logarithms are to base two.

**25 December.** The research notes on confinement, periodic identifications and excursion scales have different hypotheses and review histories. See https://github.com/1337isnot1337/solved-conjectures/blob/research/research/square-lattice-saw/CONFINEMENT-AUDIT.md for the statements and checks. The square-lattice value remains open.

**22 December.** Cutting at coordinate excursions at https://github.com/1337isnot1337/solved-conjectures/blob/research/research/square-lattice-saw/EXCURSIONS.md improves the planar comparison to an error smaller than inverse width, using Lu’s new displacement estimate. The finite comparison there needs no external displacement estimate.

## Theorem

There are explicit positive algebraic numbers $b_w,U_w$ from finite walk enumerations, for integers $w\ge2$, satisfying

```math
 b_w\le\mu_{2w}\le\mu\le U_w,\qquad
 \log(U_w/b_w)=o\left(\frac{\log w}{w}\right).
```

In particular this gives a rate for strips with free sides in dimension two. The same bounds hold with a cylinder of circumference $2w$ in place of that strip. The strip embeds as a subgraph and cylinder walks lift injectively to plane walks. Intermediate odd widths for strips follow by inclusion.

The lower endpoint uses walks in a box of side $2w$ vertices. A simpler, fully explicit bound valid at every width is

```math
 \mu \le b_w \left[(2d)^2 w^{2d}\right]^{1/w}.
```

The stronger bracket uses, in addition, the distribution of coordinate ranges for walks of lengths at most $w$. Its asymptotic gain uses the [sub-ballisticity theorem of Duminil-Copin and Hammond](https://arxiv.org/pdf/1205.0401#page=1). The finite inequalities hold without that input.

## 1. A bridge test inside a finite box

In the cube $`Q_m=\{0,\ldots,m-1\}^d`$, fix vertices $p,q$ and a coordinate $i$ with $p_i\le q_i$. Sum $`z^{|\gamma|}`$ over self-avoiding walks from $p$ to $q$ in the cube whose $i$-coordinates stay in $[p_i,q_i]$. Denote this polynomial by $B_{p,q,i}(z)$. Length counts edges. We allow equality at either supporting plane, including zero span and the empty walk. Call these walks weak bridges.

Take $m=2w$. Define $z_w$ to be the largest $z$ in $[0,1]$ such that

```math
 z B_{p,q,i}(z)\le1
```

for every test, and put $b_w=1/z_w$. These are finite nonnegative integer polynomials. The positive root of each nontrivial equality is unique. The empty walk gives the cap $1$. Reversals, coordinate permutations, reflections and translations into the cube are allowed when applying a test.

We claim $b_w\le\mu_{2w}$. Fix a test and string together $k$ independently chosen bridges, advancing along $i$. On even copies reverse time and reflect the longitudinal coordinate, so that the transverse ends match. Translate longitudinally and leave one positive axial step between successive copies. Append one such step at the end as well. The occupied slabs are disjoint, and the separator edges are read off from the fixed span, even at span zero. The resulting walks start at $p$, lie in the tube, and recover the ordered choices. For $0<z<1/\mu_{2w}$ their total weight $`(zB_{p,q,i}(z))^k`$ is bounded independently of $k$ by the convergent tube susceptibility. Take $k$ to infinity and then let $z$ increase to $1/\mu_{2w}$. This proves the claim. In particular, for $z=z_w$,

```math
 1\le b_w \le \mu \le 2d,\qquad B_{p,q,i}(z)\le z^{-1}.
```

## 2. Two boundary ends suffice

Fix an entry vertex $p$ on a face of $Q_w$ and an exit vertex $q$ on a face, with the faces specified. Put $z=z_w$. Sum the weights of walks inside the cell joining them. For this pair the sum is at most $w^d z^{-2}$. If only walks of length less than $t$ are used, $(2t+1)^d z^{-2}$ also suffices.

To see this, take the entry face to be $x=0$.

* For opposite faces we already have a weak bridge.
* For the same face split at a vertex $r$ with maximum $x$, breaking ties by first occurrence. Both parts, one reversed, are weak bridges. Ignore their mutual avoidance after the split. For each fixed $r$ the product bound is $z^{-2}$.
* For perpendicular faces let the exit face be $y=0$ and write $a=q_x$. First consider walks with maximum $x$ at most $2a$. Pair **any two** such walks from $p$ to $q$. Follow the first to $q$, take one step in the negative $y$ direction, then follow the second backwards under the map

```math
 (x,y,\mathbf u)\longmapsto (2a-x,-1-y,\mathbf u).
```

The two portions occupy disjoint half-spaces. The pair is recovered by cutting the unique edge crossing from $y=0$ to $y=-1$. Its image is a weak bridge in the $x$ direction from coordinate $0$ to $2a$, with fixed ends. Its extents fit in $Q_{2w}$ after translation. Consequently if this family has mass $F$, then $zF^2\le z^{-1}$, so $F\le z^{-1}$.

For a walk with maximum $M>2a$, split at the first rightmost vertex $r$. The prefix is a weak bridge. In coordinates $x'=M-x$ the suffix starts at $x'=0$, ends on $y=0$ with $x'=M-a$, and has maximum $x'$ at most $M\le2(M-a)$. The preceding pairing bounds its mass by $z^{-1}$ for fixed $r$. This works when $r$ is also on the exit face. For the two perpendicular cases together, use $r=p$ as the index for the unsplit case. A split with $M>2a$ cannot use that index.

Thus all cases cost at most $z^{-2}$ per index $r$, using $p$ for an unsplit walk. There are at most $w^d$ indices, or at most $(2t+1)^d$ for the short walks because $r$ lies within $t$ steps of $p$. The same bounds on counts of vertices apply to the choices of $q$.

## 3. Cutting on a translated grid

Tile the lattice by translates of $Q_w$ on a grid of period $w$, with a uniformly random offset in $Q_w$. Cut the edges crossing between cells. If a walk has $K$ cuts, there are $K-1$ internal pieces when $K>0$. Consecutive cuts can leave an empty piece. Charge each internal piece the step that exits it. At fixed entry and incoming face the total weight, including that step, is at most

```math
 B=(2d)^2 w^{2d},
```

since there are at most $2d$ outgoing directions, the exit cost is $z$, and $z^{-1}\le 2d$. For pieces of fewer than $t$ edges before the exit, the bound is also at most

```math
 A_t=(2d)^2(2t+1)^{2d}.
```

For a fixed grid and $K$ the total weight of all walks with exactly $K$ cuts is bounded by $C_w B^K$ with $C_w$ independent of $n,K$. Indeed the first and last pieces are arbitrary walks in a finite cell, with the first crossing charged to the initial piece. The case $K=0$ is finite too. Given an exit, the next entry is determined. Dropping avoidance between pieces only increases the sum. In particular no list of cut times has to be encoded.

For each edge the probability of a cut is $1/w$, so some offset cuts at most $n/w$ edges. Summing over offsets and such $K$ and taking roots of order $n$ proves the simpler bound.

## 4. An algebraic upper endpoint

Let $t,k$ be positive integers. Let $L$ count internal pieces with at least $t$ edges before their exit. For each grid,

```math
 \sum_{\gamma:\,|\gamma|=n}
 z^n (2A_t)^{-K} w^{-2dL} \le C'_w.
```

Indeed the short alternative at an internal piece has normalized total weight at most $1/2$. The long alternative has normalized total weight at most

```math
 \frac{B}{2A_t w^{2d}}=\frac{1}{2(2t+1)^{2d}}\le\frac14.
```

Their sum is at most $3/4$, so we may sum geometrically over the number of internal pieces. As before, both outer pieces cost a bounded factor for fixed $w$.

Take a uniform $n$-step walk independently of the offset. By the arithmetic-geometric mean inequality first over walks, then averaging logarithms over offsets,

```math
 \log c_n - n\log b_w
 \le \log C'_w + (n/w)\log(2A_t)+2d\log w\,\mathbb E L. \tag{1}
```

Take $n$ a multiple of $t$ and partition the edges into consecutive blocks of length $t$. For a translated-to-zero block $\eta$ write

```math
 R(\eta)=\sum_{i=1}^d
 \left(\max_j\eta_{j,i}-\min_j\eta_{j,i}\right)\le t,
 \qquad M_t(k)=\sum_{\eta:\,|\eta|=t} 2^{R(\eta)/k}.
```

Mark the crossing that **enters** each long piece. Such crossings are separated in edge index by at least $t+1$. Thus each block contains at most one mark. Conditional on the walk, a block sees any crossing with probability at most $R(\eta)/w$, by counting the grid residues traversed in each coordinate. If $P$ is the distribution of a uniformly chosen translated block, it follows that

```math
 \mathbb E L\le\frac{n}{tw}\,\mathbb E_P R.
```

The ordered translated blocks reconstruct the walk. By subadditivity and concavity of entropy, $`H(P)\ge(t/n)\log c_n\ge t\log\mu`$. Comparing $P$ to the probability weights $`2^{R(\eta)/k}/M_t(k)`$ by nonnegativity of relative entropy gives

```math
 t\log\mu+\frac{\mathbb E_P R}{k}\le\log M_t(k).
```

Set $h=\lceil\log w\rceil$ and $D=2dhk$. Replace $\log w$ in (1) by $h$, use these estimates and let $n$ tend to infinity along multiples of $t$. Then

```math
 (w+D)\log\mu \le w\log b_w+\log(2A_t)+\frac{D}{t}\log M_t(k).
```

Consequently one can take

```math
 U_w=\min\left\{b_w B^{1/w},
 \min_{1\le t,k\le w}\left[b_w^w(2A_t)M_t(k)^{D/t}\right]^{1/(w+D)}
 \right\}.
```

Only positive rational powers and finite operations on real algebraic numbers occur here. This bound requires no displacement constants as input.

## 5. Why the log factor improves

The simpler bound already gives $b_w\to\mu$. Fix $\epsilon>0$. By [Duminil-Copin and Hammond, Theorem 1.1](https://arxiv.org/pdf/1205.0401#page=1), the uniform $t$-step walk has $R>\epsilon t$ with probability at most $`2^{-a t}`$ for some $a>0$. Indeed this event requires maximal Euclidean displacement at least $\epsilon t/(2d)$. Fix $k$ with $1/k<a$. Then

```math
 M_t(k)\le c_t\left(2^{\epsilon t/k}+2^{(1/k-a)t}\right).
```

Since $`c_t^{1/t}\to\mu`$, we may fix $t$ large enough that $`k(t^{-1}\log M_t(k)-\log\mu)\le 2\epsilon`$. Use this fixed pair in the upper endpoint for all sufficiently large $w$. We get

```math
 \limsup_{w\to\infty}\frac{w}{\log w}\log(U_w/b_w)
 \le 2dk\left(t^{-1}\log M_t(k)-\log\mu\right)\le 4d\epsilon.
```

This proves the theorem. The gain comes from the range traversed by blocks, even when they meet the same grid seam many times.

## Remaining question

The bracket does not identify a special algebraic number or evaluate the limiting constant. In two dimensions the contribution from long pieces in (1) still pays for every possible exit and split location. Replacing that charge by a bound on the mass of returns to one face across all depths would address the next loss. A critical identity on the honeycomb lattice cannot be transferred merely by changing the local degree.
