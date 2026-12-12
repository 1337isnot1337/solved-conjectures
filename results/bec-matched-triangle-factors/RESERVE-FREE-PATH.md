# BEC packing with mesoscopic red colors and no macroscopic reserve

**Status.** Proved structural partial, directly author-audited. No independent review, Lean verification, or priority claim. Not a resolution of the Bollobás–Eldridge–Catlin conjecture.

**Theorem.** Fix an integer $k\ge1$. For sufficiently large $s$ and $L\ge s+2$, let $R,B$ have order $Ls$, with $\Delta(R)\le s$. Suppose $R$ has a proper coloring whose nonempty color classes all have size at least $\lceil s(\log s)^2\rceil$; there is no requirement for any one color to be macroscopic. Suppose $B$ is partitioned into $s$-vertex clusters and each blue vertex has at most $\eta s$ neighbors outside its own cluster and at most $k$ neighbors in each other cluster, for a sufficiently small positive constant $\eta$. Then $R,B$ pack. The quotient is unrestricted and the red color sizes need not be divisible by $s$. At $L=s+2$ and both actual graph maxima $s$, this is the exact BEC product $Ls+1$.

The [previous mesoscopic theorem](MESOSCOPIC-COLORS.md) used a single color of order $s^2$ to absorb all remainders. Here one first refines the color pools into comparable sizes. An auxiliary graph of low-total-edge color pairs then has a Hamilton path. Carry the divisibility deficit along this path: each original pool donates at most once.

## Find the donation path

By [Sauer–Spencer](https://doi.org/10.1016/0095-8956(78)90006-0) take $L\le3s$, because $\eta\le1/4$ and $\Delta(B)\le s-1+\eta s$ suffice for packing when $L>3s$. Put $m=\lceil s(\log s)^2\rceil$. Split every original independent pool of size $a$ into $\lfloor a/m\rfloor$ independent pools of sizes between $m$ and $2m$. This is possible by assigning $m$ vertices to each of these pools and distributing the remaining fewer than $m$ vertices. Write the resulting pools as $C_1,\ldots,C_h$ before ordering, with $s^2/(2m)\le h\le3s^2/m$ because $s^2\le Ls\le3s^2$.

Join two refined pools $C_i,C_j$ when the red edge count between them is at most $8|C_i||C_j|/s$. For a fixed $i$, the sum of its red cross counts over all other pools is at most $|C_i|s$. Each forbidden pair consumes more than $8|C_i|m/s$ of that sum. Thus at most $s^2/(8m)\le h/4$ pairs at $i$ are forbidden. For large $s$, $h\to\infty$ and the minimum auxiliary degree is at least $3h/4-1\ge h/2$. [Dirac's theorem](https://doi.org/10.1112/plms/s3-2.1.69) gives a Hamilton cycle, hence a Hamilton path. Reindex the pools in its path order. This uses no assumption about independence or uniformity of the original cross counts.

## Pass each remainder to the next pool

Process $C_i$ for $i=1,\ldots,h-1$. At step $i$ its current size $N$ has lost fewer than $s$ vertices to a possible donation to pool $i-1$. The next pool $C_{i+1}$ is untouched. If $N$ is divisible by $s$, do nothing. Otherwise let $r=N\bmod s$ and choose a uniform $r$-subset $X$ of the current pool. The red cross count to the untouched donor is still at most $8|C_i||C_{i+1}|/s$, where the sizes on the right are the original refined sizes. Hence at least half of the donor pool has at most $16|C_i|/s$ red neighbors in the current pool. Since $|C_i|\le N+s$ and $N\ge m-s$, the probability that any such donor vertex avoids $X$ is bounded below by an absolute positive constant. In detail, at each draw conditional on prior avoidance the forbidden fraction is at most $16|C_i|/[s(N-s)]\le32/s$ for sufficiently large $s$. Multiplying at most $s$ continuation factors gives an avoidance probability at least $\exp(-64)$. The expected safe donor set therefore has size at least $\exp(-64)m/2$.

We also require that for every red vertex $u$ there be at most $t_0=\lceil D s/(\log s)^2\rceil$ neighbors in $X$, with a fixed sufficiently large constant $D$. The tail bound for a uniform subset of size at most $s$ of a pool of size $M$ is
```math
\Pr\bigl[\lvert X\cap N_R(u)\rvert\ge t_0\bigr]\le
\left(\frac{e s^2}{t_0 M}\right)^{t_0}.
```
It follows by a union bound over subsets of size $t_0$ of a neighborhood with at most $s$ elements. For $M=N\ge m-s$, choose $D$ so the base is at most $1/2$ for large $s$. The probability any red row fails is then $o(1)$ after union over at most $3s^2$ vertices. Failing samples account for $o(m)$ of the expected safe count, since the full donor has at most $2m$ vertices. Choose a satisfying sample with safe set size at least $\exp(-64)m/4$.

Choose $Y$ of size $s-r$ from this safe set. The same tail bound, now with $M\ge\exp(-64)m/4$, and a possibly larger fixed $D$, guarantees a choice with at most $t_0$ neighbors of every red vertex. The group $X\cup Y$ is independent of size $s$. Remove $X$ and $Y$ from their respective original pools. The pool at $i$ has size divisible by $s$ and needs no further action. Thus the procedure does not depend on knowing future remainder sizes and no pool donates more than once.

The final pool at $h$ has divisible size by subtraction from the total $Ls$, because all other remaining pools and the removed padding groups are divisible in size. Every remaining refined pool is independent and has size at least $m-2s$, since its only losses were its donation and own remainder. Each small padded group is independent of size $s$ and meets every red neighborhood in at most $t=2t_0=O(s/(\log s)^2)$ vertices.

## Lift using the weighted cluster layout

The [mesoscopic layout-to-packing proof](MESOSCOPIC-COLORS.md#a-weighted-sampling-bound) applies from this point. Its layout and local-lemma sections only require that each big independent red block occupy $\Omega((\log s)^2)$ blue clusters, and that every red vertex have at most $O(s/(\log s)^2)$ neighbors in each one-cluster small block. In particular they do not use a macroscopic color. The first condition holds from $m-2s$ and the second holds from the sampling audit. To recall the lifting steps: randomly assign entire blue clusters; weighted sampling controls blue incidences into the big blocks, the probability weights at each blue slot toward the small blocks, and the weights at red vertices on small–small pairs. All tests hold simultaneously by exponential tails in $(\log s)^2$. The canonical [permutation local lemma](https://doi.org/10.37236/981) then yields the within-block bijections because both endpoint weight bounds are small for sufficiently small $\eta$.

## Audit and source boundaries

The good-pair graph is formed on the refined, similarly sized pools, not the original color names. Its degree count is valid even if the red edge mass is adversarially concentrated. Each next donor pool is untouched at the moment it is used; only the current pool could have shrunk, by fewer than $s$. Its remainder determines the next deficit but does not require any additional donation from a previously finalized pool. Divisibility of the last block comes from exact total size. The construction used only the stated big- and small-block invariants in the lift and allows unbounded numbers of mesoscopic red colors.

The primary bounds of [Lin–Yang v1](https://arxiv.org/abs/2612.05794v1) and [Kim–Liu v1](https://arxiv.org/abs/2612.10346v1) do not imply this exact balanced-degree regime with both degrees growing. The [prior-art audit](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7649945044) records the scope of Kun's announcement, Ishihara's strict inequality and the unavailable forthcoming bounded-chromatic manuscript. Dirac and the canonical lopsided local lemma are established inputs; the reserve-free remainder route is the partial construction here. No priority is asserted.
