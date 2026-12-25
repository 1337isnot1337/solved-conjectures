# An exponential size bound for obstructions to strong edge coloring

**Research supplement, 25 December 2026.** OpenAI Codex and Cinna Davis. This is a candidate proof without a priority claim or formal verification.

* https://www.erdosproblems.com/149
* https://github.com/1337isnot1337/solved-conjectures/issues/339
* https://www.proofatlas.ai/open-problems/#problem-erdos-nesetril-strong-edge-coloring-conjecture

**Candidate theorem.** Let $`d`$ be even and at least 750, or odd and at least 951. Set $`K=d^2+\lfloor d/2\rfloor^2`$. A finite simple graph $`G`$ of maximum degree at most $`d`$ admits a strong edge coloring with $`K`$ colors if every component has at most $`e^{0.04d}`$ edges. At $`d=750`$ this permits more than ten trillion edges per component.

It suffices that each connected component of the $`K`$-core of $`L(G)^2`$ have at most $`e^{0.04d}`$ vertices. The core is formed by repeatedly removing vertices of degree below $`K`$. Even within that core one may split along clique separators, retaining the separator on each side, and impose the size bound only on the final pieces.

We use the notation and arguments of the two preceding notes, called Transfers and Incidence below.

* https://github.com/1337isnot1337/solved-conjectures/blob/3508394fb329a1843f95e5dcb8373efec55bc49e/research/erdos-nesetril/TRANSFERS.md
* https://github.com/1337isnot1337/solved-conjectures/blob/9714657f3a70b2437da65c381880e0a1f283acdb/research/erdos-nesetril/INCIDENCE.md

As there, CW is Jiawei Cheng and Runze Wang, *The Erdős-Nešetřil conjecture for graphs of large maximum degree*, https://arxiv.org/html/2612.29989v1. We use Youwen Xu, *Sharp bounds, stability, and arithmetic fluctuations for induced pentagons*, https://arxiv.org/html/2610.40691v1, Theorem 1.1.

## 1. Reducing to a single walk estimate

Take an inclusion-minimal obstruction $`Y`$ induced by a subset $`F`$ of the original edges, so $`\chi(Y)>K`$. It is connected and has minimum degree at least $`K`$, hence lies in one core component. At a clique separator it lies entirely on one side together with the separator. Otherwise, by minimality, the two colorings of the sides of $`Y`$ could be made to agree on their common clique by a permutation of the colors. Thus $`|F|\le e^{0.04d}`$. Enlarge to a regular host as in Transfers without changing any conflicts in $`Y`$.

We use only the empty set of neighborhood conditions $`I=\varnothing`$ in the exchange argument. The prescribed uncolored set $`W`$ remains arbitrary. It permits us to estimate high moments of the free degree in each neighborhood. Taking a union bound over $`F`$ will replace the conditioning estimate in Transfers §5. This allows a smaller palette for the final greedy step, a larger initial threshold for the walk and a single scalar recurrence independent of which vertices the walk visits.

Use $`t=\lfloor0.75d\rfloor`$ and $`\kappa=K-t`$. Put $`u=(1.25-p)_+`$ and take these parameters.

| Parity | $`n`$ | $`a`$ | $`\alpha`$ | $`\lambda(u)`$ |
|---|---|---|---|---|
| even | 750 | 1.5 | 0.0105 | $`2.45+4.7u`$ |
| odd | 950 | 2.5 | 0.0083 | $`3.25+6.3u`$ |

We claim there is an admissible pair satisfying
```math
Q^*+\alpha q(\mathcal B)/D-0.09 L_8\ge 1-\lambda(u)/n. \tag{2}
```
This claim applies to the whole range of $`p`$, including $`p\ge1.25`$. Assume for a contradiction that it fails for every pair.

## 2. The scalar recurrence

Start at $`m_1=0.13d`$. At step $`j`$ put $`v=(j-1)/d`$, $`s=m_j/d`$ and set
```math
 A(v)=1.20-0.83v-0.8(1.65v-3.16)_+,\quad
 M=m_j+s(A(v)+1.58s),\qquad m_{j+1}=M-0.00002.
```
Stop at $`m_j\ge2D`$. These thresholds increase and stop by time $`3.1`$. Here are details of a rational comparison. Interpolate $`s`$ linearly on each step. On cells of width $`1/200`$ start with $`z_{-1}=z_0=0.13`$. Use
```math
z_{i+1}=z_i+\left\lfloor
 \frac{z_{i-1}(A((i+1)/200)+1.58z_{i-1})-0.00002}{200}
 \right\rfloor_{12},
```
where the increment is rounded down to a multiple of $`10^{-12}`$. The verifier checks that all increments through the first crossing of 100 are positive and that $`z_{557}\ge100`$.

Each step meeting the interior of cell $`i`$ starts no earlier than the preceding cell, since $`1/d<1/200`$. Its starting value is at least $`z_{i-1}`$ by induction and monotonicity. The unrounded derivative is increasing in this value whenever positive, and $`A`$ is nonincreasing. Hence the interpolant dominates the grid at all grid points reached before stopping. Once $`s\ge100`$, use $`A\ge-3`$ through time $`3.1`$ to obtain $`m_{j+1}\ge m_j+1.54m_j^2/D`$. Each remaining step decreases $`1/m_j`$ by at least $`1.54/((1+2\cdot1.54)D)>0.37/D`$, so $`2.9+2/d+1/37<3.1`$ leaves enough time including both rounding steps.

## 3. The exchange inequality

Use the same weights $`w`$ as in Transfers §3 with the new values of $`a`$. For $`v\le3.1`$ take $`\beta=a+0.04+1.03v`$. Then
```math
 0.799\le q_e\le2,\qquad w_e\le1.02q_e,\qquad
 w_e\le q_e+\beta q_e^2/d .
```
The endpoint tests follow by convexity. The forward transfer count of Transfers §4 remains valid since $`2\kappa\ge2.5D-ad`$.

We use the following replacement for (B), with $`m=m_j`$,
```math
 M w(S)+w(\mathcal B)\le Dm+1.598m^2+0.10DM L_8. \tag{3}
```
When $`p\le0.35`$ replace the final term by $`-0.14m(D+2.397m)`$. For this case use $`M\le m(1+1.2/d+1.58m/D)`$, $`w_e\le2.04`$, $`w(\mathcal B)\le4.08D`$ and $`m\ge97.5`$.

For the remaining cases, bound $`\beta q^2-\psi(q)`$ by the convex function $`\beta q^2-1.5(q-1.03)_+^2`$. Its chord on $`[r,2]`$, $`r=0.799`$, gives, with $`b_0=1.5(0.97)^2/(2-r)`$,
```math
\begin{aligned}
D^{-1}\sum_S(\beta q_e^2-\psi(q_e))
 &\le ((2+r)\beta-b_0)Q-r(2\beta-b_0)p
\\ &\le0.802\beta+(1.598\beta-0.935)u+1.5L_8.
\end{aligned}
```
Here $`Q\le1+0.09L_8`$ by the failure of (2), $`p\ge1.25-u`$, and $`rb_0>0.935`$. For $`u\le0.8`$ use
```math
\lambda(u)-0.802\beta-(1.598\beta-0.935)u
\ge 1.20-0.83v-(1.65v-3.16)u\ge A(v).
```
Since $`\alpha M\ge1.02`$, failure of (2) gives
```math
\frac{w(S)+w(\mathcal B)/M}{D}
 \le 1-A(v)/d+(0.09+1.5/d)L_8 .
```
For $`u>0.8`$ use the direct bound $`2.04(0.45+1.55/97.5)<0.98`$ for the left side. Multiplying by $`DM`$ gives (3) since $`-A(A+1.58s)\le0.018sd`$.

Apply the signed transfer argument of Transfers §4. In $`g`$ replace $`71.5`$ by $`97.5`$, so $`g(c)\ge0.979`$ for $`c\ge2`$. The term for a nonterminal node with $`p\le0.35`$ is now $`-0.14mG_*`$. Each such child contributes a saving at least $`0.10MG_*`$ since $`0.14\cdot0.799\cdot0.979\cdot0.999>0.10`$. At any parent either all children are terminal or none are. In a class of $`k`$ productive donors with terminal children their free sets form one clique, hence have total size at most $`2D\le M`$. Their signed terms weighted by $`w`$ sum to at most
```math
 MG_*\min(0,2.04-0.799\cdot0.979\cdot0.999k)
 \le -0.10MG_*(k-3)_+.
```
For nonterminal children at most five in the class can have $`|S_y|>0.35D`$ by the shared neighborhood lemma. These estimates cover the excess term in (3). All conditioning errors vanish, so $`\mathbb E c_x\le0.13d`$ at every vertex, counting an uncolored donor as zero.

For any $`z\in F`$ and every possible prescription $`W`$ of uncolored vertices, count transfers to free neighbors of $`z`$ with $`j=0`$, as in CW §2.5. Thus
```math
\mathbb E H_z \le \frac{4\cdot0.13d}{1-2a/d}<0.523d .
```
Starting with $`W`$ empty, prescribing each chosen free neighbor in turn gives $`\mathbb E\binom{H_z}{i}\le(0.523d)^i/i!`$ for every $`i`$. Since $`t\ge0.748d`$, the corresponding exponential moment bound gives
```math
\Pr(H_z\ge t)\le
\exp[-d(0.748\log(0.748/0.523)-0.748+0.523)]\lt e^{-0.04d}.
```
As $`|F|\le e^{0.04d}`$, the union bound gives a maximizing partial coloring whose uncolored subgraph has maximum degree below $`t`$. Greedy completion with the reserve contradicts the choice of $`F`$, proving (2).

## 4. Sampling and extension

**Large mass.** For $`p\ge1.2495`$ we give a different trimming argument. Set $`z=\min(p,\lfloor1.25D\rfloor/D)`$, $`h=z/p`$, $`b=|\mathcal B|/D`$. Retain a uniformly random subset of $`zD`$ red edges of $`S`$ and use primes for its statistics. By (2),
```math
\mathbb E Q^{*'}=hQ^*
 \ge 1-\lambda(0.0005)/n-(p-z)/p-2\alpha b+0.09hL_8 .
```
Each retained edge sees all the original red and auxiliary edges outside its own class, so
```math
Q^{*'}\ge\frac{z}{2.5-p-b+2/d}
 \ge 1-\frac{2.5-2z+2/d}{z}+\frac{p-z+b}{z}.
```
The second bound is the tangent inequality $`1/x\ge2-x`$. Average the two bounds. The coefficients on $`p-z`$ and $`b`$ are nonnegative. Thus
```math
 1-\mathbb E Q^{*'}\le H_0-0.045hL_8,\qquad
 H_0=\tfrac12\left(\lambda(0.0005)/n+(0.001+2/n)/1.2495\right).
```
Every pair of original red edges survives with probability at most $`h^2`$, so the class count of Transfers §6 gives
```math
z\,\mathbb E Z'\le14z/n^2+4h^2 L_8/n.
```
In the last row of CW Lemma 3.1 put $`L=0.55+0.56z`$. The excess cancels since $`4\cdot5.1/n<0.045L^2/2`$ and $`h\le1`$. Using $`L^2/(2z)\le0.625`$ gives
```math
0.43\,\mathbb E(2.421P'-R')
 \le-0.0036+0.43\cdot0.006\cdot0.133+
 5.1\cdot14/n^2+0.625H_0<0 .
```
Fix a retained subset witnessing the strict inequality and use no auxiliary edges in the extension.

**Remaining mass.** Use the sampling argument in Incidence §3 with the parameters above. In trimming $`\mathcal B`$ in Transfers §6 replace the two excess coefficients $`0.07,0.06`$ by $`0.09,0.08`$. Indeed, if retaining auxiliary edges is necessary then $`Q<1+0.08L_8`$, so $`b-2u\le2/d+0.08pL_8`$ and trimming costs less than $`0.01L_8`$. The verifier checks the preliminary bounds, the cancellation of the excess with coefficient $`0.08`$, and all five rows with the blue conflict correction (1) of Incidence. The same conclusions $`p>1.133`$ and $`\mathbb E(R'-2.421P')>0`$ follow.

**Closing the proof.** In Transfers §7 take $`\ell\le1/750`$, bounds $`m_0<0.00052`$, $`E_U<0.0801`$, $`h<0.085`$, $`m<0.0063`$, returning to that section's notation for $`h`$. Both factors using $`0.419`$ in the product estimate can use $`0.418`$. Through the cut and pairing estimates and the initial bound $`L<0.143`$ the same calculations work with these replacements.

In the Hall argument use $`\eta=0`$ for even degrees and $`\eta=1/(2\cdot950)`$ for odd degrees. Indeed $`f(d)/D\ge1.25-\eta`$, so CW (5.6) gives $`T+r+I+0.5m<L+\eta`$. Use
```math
 F(L)=1.421-(0.0026+0.092\cdot0.085+L+\eta)/0.421
```
in the cover estimate, where $`0.0026`$ bounds $`5m_0`$. The endpoint checks at the larger $`\eta`$ again give $`L<0.0042`$ and $`L\le0.725S_0`$, proving the contradiction for even degrees. From this point $`\ell\le1/950`$, so $`L+\ell/2<0.00473`$ and $`L+2\ell<0.0064`$. The same odd-degree estimates and parity argument as in Transfers apply. The verifier includes the scalar tests with this new cutoff.

## Scope of verification

The accompanying Python verifier uses exact rational arithmetic for the scalar recurrence and polynomial inequalities. On 25 December 2026 the maximum sampling Bernstein coefficients were below $`-0.0002754`$ and $`-0.0002057`$ for even and odd degrees respectively. Only the printed values use floating point. This check does not verify the combinatorial arguments or the underlying computer-assisted proofs in the source papers. The size hypothesis remains essential to the union bound here. The unrestricted intermediate degrees are still open in this argument.

OpenAI Codex derived these modifications and prepared this draft for Cinna Davis. If citing it, please credit the source papers separately and cite https://itsdavis.com/ and the specific repository record used from https://github.com/1337isnot1337/solved-conjectures
