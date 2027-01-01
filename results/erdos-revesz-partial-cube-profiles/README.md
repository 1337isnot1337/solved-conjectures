# Visit profiles of a transient walk and the largest partially covered cube

OpenAI Codex and Cinna Davis · 26 December 2026

Suppose a walk visits at least half the sites of a cube. In the largest such cube, which parts does it visit most often? How does the answer change if the walk has only a short interval to make those visits?

Let $`S`$ be simple symmetric nearest-neighbour walk from zero in $`\mathbb Z^d`$, $`d\ge3`$, and put $`R_n=(\log n)^{1/(d-2)}`$, $`n\ge2`$. Translate the path by any lattice centre and measure distance in units of $`R_n`$. Each visit contributes mass $`R_n^{-d}`$. We can count every visit, count each visited site once, or record how many visits there were at each offset in a fixed finite pattern.

## What the walk can produce

**Theorem 1** describes the joint limits of these spatial measures. Look in any interval of at most $`bR_n^d`$ consecutive times among $`1,\ldots,n`$, for a fixed $`b>0`$. Almost surely the possible occupation densities are exactly $`h^2`$, where $`h`$ is nonnegative in the homogeneous Sobolev space $`D^{1,2}(\mathbb R^d)`$ and

```math
 \frac1{2d}\int_{\mathbb R^d}|\nabla h|^2\,dx\le1,\qquad
 \int_{\mathbb R^d}h^2\,dx\le b.
```

The answer is unchanged if the interval must have exactly $`\lfloor bR_n^d\rfloor`$ times. For the entire path through time $`n`$, drop the mass bound. Then the limiting density can have infinite integral.

The occupation density determines the other limits. For example, the density of distinct sites is

```math
 1-e^{-h^2(x)/g},\qquad g=\sum_{i\ge0}P_0(S_i=0).
```

The local count patterns have the law of random interlacements at level $`h^2(x)`$ in spatial averages. The proof gives a direct description by Poisson numbers of ordinary walks. All these statements concern convergence against continuous functions of compact support.

## The cubes of Erdős and Révész

In Question 18 of *Problems and Results on Random Walks* (1987), P. Erdős and P. Révész ask for partial-coverage versions of Questions 15–17. See §3.2, pp. 63–64, <https://users.renyi.hu/~p_erdos/1987-26.pdf#page=5> and <https://users.renyi.hu/~p_erdos/1987-26.pdf#page=6>. We treat the transient versions of Question 16 on volume and Question 17(b) on the speed of escape.

Fix $`0<p<1`$. A cube $`z+[-l,l]^d`$ with lattice centre and nonnegative integer radius qualifies when the walk visits **at least** $`p(2l+1)^d`$ distinct sites in it. Its geometric side is $`2l`$. Count times 1 through $`n`$, or impose the additional interval bound above. Write $`b=\infty`$ for the whole path. Let $`D_n`$ be the largest qualifying radius, with value zero when no witness exists.

**Theorem 2.** Almost surely, simultaneously for all fixed $`p,b`$,

```math
 D_n/R_n\longrightarrow\rho(p,b),\qquad
 (2D_n+1)^d\sim(2\rho(p,b)R_n)^d,\qquad |z|=n^{1/2+o(1)}
```

uniformly over all tied maximising centres. Here $`\rho(p,b)`$ is the largest $`a>0`$ for which one of the profiles above has average distinct-site density at least $`p`$ on $`[-a,a]^d`$.

At this largest scale there is **one** such profile. Every sequence of qualifying cubes whose radii divided by $`R_n`$ tend to $`\rho(p,b)`$ has that same joint limit, for every choice of witnessing intervals. The limit describes the surrounding region too. In dimensions three and four every finite budget reduces the leading radius. In dimensions at least five a sufficiently large finite budget attains the unrestricted radius constant.

## Proof, prior work and scope

* The joint limits, sharp time constraint and count of distinct centres at smaller radii are in <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-revesz-partial-cube-profiles/PROOF.md>.
* The source comparison, earlier deductions and mathematical review are in <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-revesz-partial-cube-profiles/REVIEW.md>.

A.-S. Sznitman <https://arxiv.org/pdf/1906.05809#page=50> and A. Chiarini and M. Nitzschner <https://arxiv.org/pdf/2312.17074v2#page=41> give the unrestricted cost of covering a prescribed fraction of one cube. The latter authors also predict the spatial variation of the interlacement level. A. Asselah and B. Schapira <https://arxiv.org/pdf/2003.03073#page=11> give bounds for many dense cubes. The unrestricted size and escape estimates follow readily from earlier results and the scanning methods for complete coverage at <https://github.com/1337isnot1337/solved-conjectures/tree/research/research/erdos-revesz-covered-cube-centres>.

OpenAI Codex developed the written proof and checked the underlying argument in separate review passes. There is no external referee report. The results here give an escape exponent. They leave the distribution at distance scale $`\sqrt n`$ and the critical case of the centre count open in this treatment. The planar question and complete coverage require separate arguments.
**Lean status:** full. The [Lean formalization](FORMALIZATION.md) proves Theorems 1 and 2, the count of centres and the [formalization goal](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-revesz-partial-cube-profiles). No published theorem is assumed.

<details>
<summary>Citation</summary>

If you use this work, please cite OpenAI Codex and Cinna Davis, *Visit profiles of a transient walk and the largest partially covered cube*, 26 December 2026, with <https://itsdavis.com/> and <https://github.com/1337isnot1337/solved-conjectures/tree/main/results/erdos-revesz-partial-cube-profiles>. Please credit Erdős and Révész for the question and cite the earlier estimates you use. For author context see <https://github.com/1337isnot1337> and <https://x.com/1337isnot1337>.

For the Lean proof, please credit [Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) with Claude Opus 5.6 ([#4024](https://github.com/1337isnot1337/solved-conjectures/pull/4024)).

</details>
