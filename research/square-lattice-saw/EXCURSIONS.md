# Cutting walks at coordinate excursions

[Box construction](README.md) · [Local comparisons](LOCALITY.md) · [Small checks](excursions.py) · [Issue 2462](https://github.com/1337isnot1337/solved-conjectures/issues/2462)

**Partial result, 22 December 2026.** The exact square-lattice connective constant in [Erdős 528](https://www.erdosproblems.com/528) remains undetermined here. The new estimate concerns how fast finite boxes approximate it.

The earlier proof pays for every crossing of a translated grid. A walk can cross one line many times in a small region. We can wait for a coordinate to move a prescribed distance and then adjust the cut times. One cut suffices at a reversal. Two cuts let us handle a walk that continues in the same direction after backtracking. In either case each new endpoint lies on a supporting face of **each** incident piece.

## Result

Use the notation of the [box proof](README.md). In dimension $d\ge 2$, let $\mu$ be the connective constant and $`b_w`$ the algebraic lower bound obtained from weak bridges in cubes of side $2w$ vertices. Let $`\mu_{2w}`$ be the growth rate in the tube of transverse width $2w$. In the plane this is a strip with free sides. Let $`\lambda_w`$ denote the rate for walks which forbid a return whenever the part from the old visit through the new visit fits in any translate of a cube of side $w$ vertices. All logarithms below are to base two unless indicated otherwise.

For $w\ge4$ define

```math
 h=\left\lfloor\frac{w-1}{3}\right\rfloor,\qquad
 B=(2d)^4 w^{3d},\qquad L=\lceil\log(2B)\rceil.
```

For a walk $\eta$ let $R(\eta)$ be the sum of its coordinate ranges. For any integers $1\le t\le h$ and $k\ge1$, put

```math
 M_t(k)=\sum_{\eta}2^{R(\eta)/k},\qquad D=4Lk,\qquad
 V_w(t,k)=\left(b_w^h M_t(k)^{D/t}\right)^{1/(h+D)}.
```

Sum over all $t$-step self-avoiding walks from zero. Then

```math
 b_w\le\mu_{2w}\le\mu\le\lambda_w\le V_w(t,k). \tag{1}
```

This is a finite algebraic bracket. The lower comparisons and the corresponding bounds for locally lattice graphs in [the locality proof](LOCALITY.md) apply unchanged. The new finite inequality is the last one.

**Planar rate.** Take $t=h$ and $`k=\lceil 2h^{1/3}\rceil`$. Using [Lu, v2, Theorem B](https://arxiv.org/pdf/2612.12470v2#page=3), for some $a>0$,

```math
 0\le\log\frac{V_w(t,k)}{b_w}
 =O\left(\frac{\exp(-a\sqrt{\log w})}{w}\right). \tag{2}
```

In particular the bracket width on the log scale is smaller than $`1/(w(\log w)^A)`$ for every fixed $A>0$ and all sufficiently large $w$. This uses a recent preprint. Equation (1) needs no displacement theorem.

## 1. Choosing the cuts

A piece includes both endpoint vertices. Consecutive pieces share a vertex and partition the edges. For a real sequence on an integer time interval, its span is its maximum minus its minimum. An endpoint is extreme if its value equals either the minimum or the maximum on that piece.

**One coordinate.** Take an integer sequence $x$ with steps of absolute value at most one. Start at its first time $`s_0`$. After $`s_j`$, let $`s_{j+1}`$ be the first time the value differs from $`x(s_j)`$ by $h$. Stop if there is no such time. Let $N$ be the number of completed intervals. Call these intervals and the final remainder blocks for this paragraph. Each lies within distance $h$ of its starting value.

At each arrival $`s_j`$ with $1\le j\le N$, change the sign for the following description if necessary so that the arrival is from below. Write $`c=x(s_j)`$. The preceding block has maximum $c$. Use the block beginning at $`s_j`$ to choose cuts.

* If it ends with a move to $c-h$, or is the final remainder, cut at a maximum of this block.
* If it ends with a move to $c+h$, take a minimum at time $q$ of the block. Take a maximum at time $p$ on $`[s_j,q]`$. Cut at $p$ and $q$.

Omit duplicate cuts and cuts at the two outer endpoints. The sequence is now in at most $2N+1$ pieces, each of span at most $3h$. Indeed, there is a cut in each block after the first, counting an outer endpoint if it was selected. Every completed block after the first selects a cut strictly before its terminal time. In the reversal case the selected value is at least $c$, while the terminal value is $c-h$. In the continuation case the minimum is at most $c$ and the terminal value is $c+h$. Thus a piece uses edges in one block or two consecutive blocks. The starting values of consecutive blocks differ by $h$.

Every interior cut is extreme on both incident pieces. In the first case the maximum is at least $c$. The preceding block is at most $c$, and any block following the one under consideration starts at $c-h$ and stays at most $c$. In the second case $x(p)\ge c$ dominates the preceding block and the part through $q$. The value $x(q)\le c$ is minimal on its block, and the next block starts at $c+h$ and stays at least $c$. When $p=q$, the common value is $c$. It is a maximum on the piece to the left and a minimum on the piece to the right. They only use the two adjacent pieces, so changing the sign separately at each arrival is legitimate.

**All coordinates.** Start with the whole walk. Process the coordinates in order, applying the preceding procedure separately within each current piece. Any endpoint that was extreme on one side remains extreme upon restricting that side. Thus each final piece fits in a translate of the cube $`Q_w`$, since $3h\le w-1$. Each endpoint other than the first and last times of the walk is extreme in some coordinate of the piece. The two coordinates can differ.

Write $K$ for the final number of pieces. In coordinate $i$ let $`N_i`$ count the completed intervals used when that coordinate was processed. They have disjoint edges for fixed $i$, each lasts at least $h$ steps, and

```math
 K-1\le 2\sum_i N_i.
```

Now partition the **original** sequence of edges into successive time blocks $`\eta_j`$ of length $t\le h$, allowing a shorter last block. In a fixed coordinate, a time block has edges in common with at most two completed intervals. Meeting three would require the whole middle interval and at least two more edges. Split each completed displacement at time-block boundaries and use the triangle inequality. Each part costs at most the corresponding coordinate range of that time block. Summing over the coordinates proves

```math
 h(K-1)\le4\sum_j R(\eta_j). \tag{3}
```

## 2. Summing the pieces

Put $`z=1/b_w`$. For a walk counted by $`\lambda_w`$, each final piece is self-avoiding. A return in that piece would be contained in a translate of $`Q_w`$. Consider an internal piece with its initial vertex fixed. Its total mass, summed with weight $z$ per edge over all possible such pieces of all lengths, is at most $B$.

Indeed, there are at most $`w^d`$ translates of $`Q_w`$ containing the initial vertex, at most $`w^d`$ choices for the final vertex in a translate and at most $`(2d)^2`$ choices of supporting directions. With this information fixed the mass is at most $`w^d z^{-2}`$ by the [two-boundary-end argument](README.md#2-two-boundary-ends-suffice). Here a supporting plane can be inside the chosen cube. For opposite directions the piece is already a weak bridge, even at zero span. For equal directions shift the common supporting plane to a cube face. For perpendicular directions shift both supporting planes to cube faces. These shifts preserve both fixed endpoints up to the prescribed translation and keep the walks in a cube of the same side. The cited bounds now apply. Since $`z^{-1}\le 2d`$, the product is at most $B$.

Each outer piece has bounded total mass for fixed $w$, because its length is less than $`w^d`$. A piece determines the start of the next. Ignoring all avoidance constraints between distinct pieces, the mass for $K\ge 2$ pieces is at most a constant depending on $w,d$ times $`B^{K-2}`$. One piece also costs a bounded amount. No cut times need to be recorded separately because the pieces determine the walk. By (3), summing a geometric series in $K$ gives, uniformly in $n$,

```math
 \sum_{\omega} z^n 2^{-(4L/h)\sum_j R(\eta_j)}
 \le \sum_{\omega} z^n 2^{-L(K-1)}
 \le C_{w,d}. \tag{4}
```

The sums run over the allowed $n$-step walks starting at zero. Choose ties deterministically, for example by taking the first attaining time.

## 3. Cancelling the range weights

Take $n=mt$. Each translated time block is self-avoiding, since a block has at most $h$ steps and fits in the cube. The ordered translated blocks recover the walk. Dropping constraints between blocks gives

```math
 \sum_{\omega} 2^{\sum_j R(\eta_j)/k}\le M_t(k)^m.
```

Let $\theta=h/(h+D)$. Use Hölder's inequality on the negative range weight in (4) to the power $\theta$ and the positive weight just displayed to the power $1-\theta$. Their range exponents cancel exactly. Writing $`a_n`$ for the number of allowed walks, we get

```math
 a_n \le \left(C_{w,d} b_w^n\right)^\theta M_t(k)^{m(1-\theta)}.
```

Take roots of order $n$ and let $m$ tend to infinity. This proves (1).

## 4. Why the planar rate is faster than inverse width

Use $t=h$ and $`k=\lceil 2t^{1/3}\rceil`$. By Lu's Theorem B with parameter $2/3$, for some $c>0$ and all large $t$, the uniform planar $t$-step walk satisfies

```math
 \Pr\{R>t\delta_t\}\le\exp(-t^{2/3}),
 \qquad \delta_t=2\exp(-c\sqrt{\log t}).
```

Indeed $R$ is at most twice the diameter in the maximum norm. A change of log base only changes $c$. Also $R\le t$ always, so

```math
 M_t(k)/c_t\le 2^{t\delta_t/k}+2^{t/k}\exp(-t^{2/3})
 \le 2^{t\delta_t/k}+1.
```

Using the classical Hammersley–Welsh estimate $`\log c_t-t\log\mu=O(\sqrt{t})`$ yields

```math
 k\left(t^{-1}\log M_t(k)-\log\mu\right)
 \le\delta_t+O(t^{-1/6}).
```

Finally $`V=V_w(t,k)\ge\mu`$ by (1). Its defining equality gives

```math
 h\log(V/b_w)=4Lk\left(t^{-1}\log M_t(k)-\log V\right)
 \le 4L\left(\delta_t+O(t^{-1/6})\right).
```

Since $`L=O_d(\log w)`$ and $t=h$ grows proportionally to $w$, reducing the positive constant in the exponential absorbs the log factor. This proves (2).

## Sources and scope of the excursion argument

The [1961 paper, p. 254, item 5](https://www.renyi.hu/~p_erdos/1961-22.pdf#page=34) discusses both counts and displacement. I use the exact-value question as formulated in [Erdős 528](https://www.erdosproblems.com/528) and [ProofAtlas 399, v36 correction 7](https://www.proofatlas.ai/open-problems/#problem-exact-value-of-the-connective-constant-of-the-square-lattice). The square-lattice case is the full ranked question and only one dimension of the Erdős question. A value would identify the critical fugacity for the square-lattice polymer by reciprocation. The irreducible bridge equation alone leaves the return weights at arbitrarily large scales unevaluated.

I checked the two repository catalogues, the [previous partial result](https://github.com/1337isnot1337/solved-conjectures/pull/2480), [its source audit](SOURCES.md), the forum, the problem index, recent papers and claims on 22 December. The searches covered counts, growth, finite memory, critical fugacity, bridges, displacement, strips, tubes, confinement and locality. I used arXiv, OpenAlex including forward citations, Crossref, DataCite, Hexagon, Palomar, OEIS and public GitHub records. The GitHub checks included Omega, Principia, formal-conjectures, Open Math Agents, Formalpedia, the Justin Sun Prize, Lee Marshall's results, personal proof repositories and the optimization problem tracker. These are bounded checks. Indexed searches can miss records, Conjectures.io timed out, and Semantic Scholar rate-limited a citation query.

* [OEIS A387897](https://oeis.org/A387897) gives numerical digits. [A156816](https://oeis.org/A156816) describes a nearby algebraic number. The [Lean proposal](https://github.com/google-deepmind/formal-conjectures/pull/7077) proves limit existence. None identifies the exact value.
* [Tomar's upper bound](https://hexagonmath.org/2611.00474v2) and [recent lower-bound work](https://github.com/teorth/optimizationproblems/pull/1040) concern enclosures. The [21 December ratio-limit claim](https://doi.org/10.5281/zenodo.25477912) would identify another sequence converging to the same unknown number. I do not rely on these claims.
* [Grimmett and Li](https://doi.org/10.1016/j.disc.2018.08.013) study locality of connective constants. [Lu, v2](https://arxiv.org/abs/2612.12470v2) studies counts, displacement and time-limited memory. The local exclusion in (1) is spatial. For (2) I use Lu's Theorem B as stated, together with the classical counting estimate recalled in that paper. I have not independently checked Lu's proof.

I found no exact evaluation or matching excursion estimate in this screen. The proposed contribution is the supporting-face partition, its finite comparison and the planar consequence for spatial width. OpenAI Codex developed the argument. A separate Codex session reviewed the [written proof](https://github.com/1337isnot1337/solved-conjectures/blob/9ac01e2d18ea8235fd71e1802379bb865f33f8f4/research/square-lattice-saw/EXCURSIONS.md) on 22 December 2026. It checked the endpoint cuts, the factor four, the supporting-face comparison and reflected-pair injection, the geometric sum, the cancellation by Hölder and the planar rate given the quoted displacement bound. I clarified the terminal times and the coincident cuts following that review. The finite comparison does not require Lu's estimate. The planar consequence uses the statement of Theorem B in v2. The review did not independently verify the proof in that preprint. No external referee report, formal verification or priority claim.

## Checks and scope

Run `python3 research/square-lattice-saw/excursions.py` with assertions enabled. It tests the cuts on all eight-step one-dimensional sequences with increments in $`\{-1,0,1\}`$ at three scales, on every seven-step planar self-avoiding walk at three scales, on every four-step nearest-neighbor walk in three dimensions at two scales, and on a longer path with repeated reversals. These are finite tests of the cut and range arguments. The checks on the reviewed version covered 19,683 one-dimensional cases, 6,516 planar cases, 2,592 three-dimensional cases and a 300-step zigzag. The proof uses no computed data.

The old bracket needed only a logarithmic time-block length for its stated quantitative rate. This estimate uses time blocks of length proportional to the spatial width. It makes no claim of an efficient numerical algorithm. The comparison controls the error from finite width and does not evaluate the limiting constant.
