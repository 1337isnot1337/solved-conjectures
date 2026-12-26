# Conditional recoloring and simultaneous singleton contacts for Property B

OpenAI Codex and Cinna Davis

## The question and the results

Let $`H`$ be a finite family of $`m`$ distinct $`n`$-sets on a finite vertex set $`V`$. A proper two-coloring gives each edge both colors. Write $`m(n)`$ for the smallest possible $`m`$ without such a coloring. Erdős and Lovász suggested order $`n2^n`$ for the minimum at chromatic number three. The minima agree for $`n\ge2`$. In an edge-minimal obstruction, two-color after removing an edge and give one vertex of that edge a third color. Every incident edge now has two colors or more. See page 610 of <https://users.renyi.hu/~p_erdos/1975-34.pdf#page=2> and the problem index <https://www.erdosproblems.com/901> .

We give a sufficient condition for two-colorability above the square-root scale and describe the structure forced by failure of two-colorability. The sufficient condition concerns random marks on the monochromatic edges of an initial coloring. The structural conclusions concern both the mixed edges of that coloring and the original uncolored family. Whether every family in the stated size range is two-colorable remains open here.

Use natural logarithms. Fix parameters and an edge budget as follows.
```math
 0<\theta<1,\qquad 0<\delta<\min\{1/6,\theta/2\},\qquad
 L=\log n,\quad b=\log L,\quad B=L^{1-\theta},\quad T=0.8L,
```
```math
 M=m2^{-n}\le\sqrt n\,L^\delta,\qquad R_*=\frac{L M^2}{n}\le L^{1+2\delta}.
```
All asymptotics are for $`n\to\infty`$ with fixed parameters. For example one may take $`B=L^{2/3}`$ and any fixed $`0<\delta<1/6`$.

Draw a bias uniformly from
```math
 \mathcal I=\left[\frac12-\frac L{8n},\frac12+\frac L{8n}\right]
```
and then color vertices independently with that probability of red. A **typical cut** means an event of probability $`1-o(1)`$ in this joint experiment. Equivalently up to changing the error, for all but an $`o(1)`$ relative measure of biases the conditional probability tends uniformly to one, by Markov's inequality. The exceptional biases may depend on $`H`$ and $`n`$. The conclusions do not single out $`1/2`$ or any other prescribed bias.

### Theorem 1. A sufficient condition using random marks

One may use all edges in the test below. More generally one may first set aside a fixed family $`\mathcal P\subseteq H`$ subject to the following condition. Before the cut, specify $`J_E\subseteq E`$ with $`|J_E|\ge (1-o(1))n`$ uniformly for $`E\in\mathcal P`$. For an independent subset $`D`$ at bias $`\max\mathcal I`$ require, for some fixed $`\epsilon>0`$ and every $`x`$,
```math
 \Pr\{\exists E\in\mathcal P,\ x\in J_E,\ E\setminus\{x\}\subseteq D\}
 \le n^{-1-\epsilon}.                                                   \tag{1}
```
Taking $`\mathcal P`$ empty is always allowed.

In each color let $`G`$ be the monochromatic edges of that color in $`H\setminus\mathcal P`$. For a subset $`X`$ of the color class, mark points of the class outside $`X`$ independently with probability $`B/n`$. Write $`r_x(X)`$ for the probability that some edge of $`G`$ through $`x`$ receives no mark. A possible mark at $`x`$ itself counts. These probabilities refer to the given cut.

Call $`X`$ favorable if it satisfies
```math
 |E\cap X|\le n/4\quad(E\in G),\qquad
 \sum_{E\in G}\frac{|E\cap X|}{n}\le L^{3\delta},\qquad
 r_x(X)\le L^{-3}\quad(x\notin X\text{ in the class}).                  \tag{2}
```
If $`H`$ has no proper two-coloring, then on a typical cut at least one color has **no** favorable set. Consequently, along any sequence where both colors simultaneously have favorable sets with probability bounded below by a positive constant, every sufficiently large family is two-colorable. In particular it suffices that both monochromatic maximum degrees in the test be at most $`e^B/L^3`$ with such probability. Indeed the union bound gives (2) with $`X=\varnothing`$.

In a color without a favorable set, start from $`X=\varnothing`$ and repeatedly add any $`x\notin X`$ with $`r_x(X)>L^{-3}`$, recomputing the probabilities after each addition. Stop as soon as either of the first two bounds in (2) is exceeded. If no further addition is possible and neither bound has been exceeded, the current set is favorable, a contradiction. Thus every run reaches a first violation. Through and including that step each added point has degree in $`G`$ exceeding $`e^{3B/4}/L^3`$, since each incident edge had at least $`3n/4`$ markable points just before that step. On a typical cut $`|G|\le n^{4/5}`$, as proved below. Thus at least $`n^{1/5}`$ different points must be added, by either bound. They need not have been eligible for addition at the same time.

### Theorem 2. Mixed edges of a typical cut

Suppose $`H`$ has no proper two-coloring. On a typical cut one can take a color without a favorable set in Theorem 1, call it red, and write $`A`$ for its vertex set and $`p`$ for its bias after this possible exchange. Write $`q=1-p`$. A **link at $`x`$ for $`F`$** is $`E\setminus\{x\}`$ for an edge $`E`$ with $`E\cap F=\{x\}`$. A point $`x\in F`$ is active in a set if it has a link for $`F`$ contained in that set. Links always use the full family $`H`$.

There is a probability law on actual mixed edges $`F`$ of this cut. With $`C=F\cap A`$, every edge in its support satisfies the following conditions.

* $`B/4\le |C|\le 2L`$. Every $`x\in C`$ has an all-red edge meeting $`F`$ just there. No all-red edge meets $`F`$ in two or more points.
* At least $`(1-O(b/B))n`$ points of $`F`$ are active in $`A`$.

For every nonempty $`I\subseteq A`$, the law satisfies
```math
 \Pr(I\subseteq C)\le 2(T/n)^{|I|}.                                    \tag{3}
```

In particular there are at least $`\tfrac12(n/T)^{B/4}`$ different projections $`C`$, by applying (3) to each whole projection. This law describes sets forbidden in a recoloring. It does not supply a set meeting the red edges.

Here is a further requirement one can impose on the support. Use either
```math
 (s,\beta)=(b^2,1-12/b)
 \quad\text{or}\quad (s,\beta)=(Db,1-12/D)
```
for any fixed $`D\ge100`$. For a fresh independent subset at bias $`y`$, let $`P_F(y)`$ be the probability that at least $`\beta n`$ points of $`F`$ are active. For some integer $`h`$ depending on the edge, set
```math
 B/3\le h\le 0.82L,\qquad y=1-qe^{(h-s)/n},\qquad a_s=m y^{n-1}/n .
```
Then
```math
 e^{-2s}a_s\le P_F(y)\le a_s/\beta.                                   \tag{4}
```

### Theorem 3. Many centers in one earlier draw

Under the same noncolorability hypothesis, choose either pair $`(s,\beta)`$ above. There exist a single $`p\in\mathcal I`$ with $`|p-1/2|=o(L/n)`$ and a single integer $`h`$ as above. Use the same $`y,a_s`$ for all centers. Then $`y<p`$ and $`|y-1/2|\le2L/n`$. Draw **one** independent subset $`A'`$ at bias $`y`$ and put $`\mathcal D=\{E\in H\mid E\subseteq A'\}`$. With probability at least $`c e^{-s}a_s/R_*`$ there is a family $`\mathcal C\subseteq H`$ of distinct centers such that
```math
 |\mathcal C|\ge c m/R_*,\qquad n/3\le|\mathcal D|\le C_0 n R_* e^s.        \tag{5}
```
Here and below $`c,C_0`$ are positive absolute constants that may change from line to line. In particular $`R_*\gg1`$ follows in this setting. All the following conditions hold together.

* Each $`F\in\mathcal C`$ has at least $`\beta n`$ active points in $`A'`$. At least $`n/3`$ distinct points have contacts $`E\cap F=\{x\}`$ with distinct $`E\in\mathcal D`$. At most $`n^{1/2+o(1)}`$ members of $`\mathcal D`$ miss $`F`$ entirely. The exceptions may vary with $`F`$, and different centers may reuse neighbors.
* Each such $`F`$ satisfies $`c e^{-s}a_s/R_*\le P_F(y)\le a_s/\beta`$ under a fresh draw.

Moreover, for every nonempty $`S\subseteq V`$ of size $`r`$,
```math
 \frac{|\{F\in\mathcal C\mid S\subseteq F\}|}{|\mathcal C|}
 \le C_0 R_* b^2 r^2(1/2+L/n)^r .                                      \tag{6}
```

For $`s=b^2`$ there are additional simultaneous conclusions. Write $`d_F(x)`$ for the number of edges meeting $`F`$ just at $`x`$. All but $`O(n/b)`$ points of each center satisfy
```math
 \frac{c e^{-s}m}{n R_* b}\le d_F(x)\le\deg_H(x)\le 1000 L b^2 m/n.        \tag{7}
```
At least $`n/4`$ distinct contact points per center satisfy (7) even with the upper bound replaced by $`O(Lm/n)`$, giving $`\gg n^2/(R_* L)`$ distinct contact vertices overall. Define
```math
 X(A')=\{x\notin A'\mid \exists E\in H,\ E\setminus A'=\{x\}\}
```
and let $`X_F(A')`$ require also that the witnessing edge be disjoint from $`F`$. Then
```math
 |X(A')|\gg \frac{n^2}{R_* L},\qquad
 \max_{F\in\mathcal C}|X_F(A')|\le n^{3/2+o(1)}.                         \tag{8}
```
These are counts of distinct missing vertices. One may choose a witnessing edge for each of them. For each center all but $`n^{3/2+o(1)}`$ of those edges meet $`F\cap A'`$, since at most $`n`$ missing vertices belong to $`F`$.

Thus at least an inverse power of $`\log n`$ of all edges can serve as centers together, even as the active fraction tends to one. The draw itself may be rare.

## 1. Prior work and proof strategy

Radhakrishnan and Srinivasan proved a lower bound of order $`2^n\sqrt{n/\log n}`$. Cherkashin and Kozik give a proof using the random greedy order studied by Pluhár in Theorem 1 and Algorithm 1 of <https://arxiv.org/pdf/1310.1368#page=1> and <https://arxiv.org/pdf/1310.1368#page=2> . For non-two-colorable $`n`$-uniform hypergraphs, Ferber and Shapira prove the sharp lower bound $`n\binom{2n-1}n`$ on ordered pairs of edges intersecting in exactly one point and characterize equality in Proposition 1.1 and Theorem 1 of <https://arxiv.org/pdf/1903.04968#page=1> and <https://arxiv.org/pdf/1903.04968#page=2> .

The dyadic queries and the capped second moment below adapt the unrefereed square-root bound of OpenAI Codex and Cinna Davis in <https://github.com/1337isnot1337/solved-conjectures/blob/e27443ab956ecdcfd5eef8e22b917834d36c2bf2/results/erdos-901-property-b/ROUNDS.md#L58-L224> . Their separate contact results specify distinct neighbors across centers and repeated intersections in arrays. See <https://github.com/1337isnot1337/solved-conjectures/blob/8719546c2329d682717d0e9bc0e274c0bda7f4ee/research/erdos-901-property-b/CROSS-CENTERS.md#L16-L52> and <https://github.com/1337isnot1337/solved-conjectures/blob/8719546c2329d682717d0e9bc0e274c0bda7f4ee/research/erdos-901-property-b/SPREAD.md#L13-L43> . An [earlier contact theorem](https://github.com/1337isnot1337/solved-conjectures/blob/8719546c2329d682717d0e9bc0e274c0bda7f4ee/research/erdos-901-property-b/CONTACTS.md) controls intersections between neighbors of an individual edge. Theorem 3 below requires the neighbors for many centers to occur in one random subset and allows reuse.

We first bound certain events defined by rank intervals on an edge. The queries see only colors. A queried red point can still meet its interval, so the likelihood must allow both answers. We choose the earlier cut using the mean over **unqueried** points, and choose the cap to match the number of available contacts. We then condition priorities to hit monochromatic edges. An extra short interval of priorities controls the loss from points forbidden to flip. Finally we use ordinary priorities over a longer interval to expose mixed edges and transfer their exterior rank conditions to a common draw. We prove the estimates used in this argument below.

## 2. The rank intervals

Work first in one fixed orientation, with independent uniform ranks $`T_x`$ on $`[0,1]`$ and $`A=\{x\mid T_x\le p\}`$. The opposite orientation uses ranks $`1-T_x`$ and bias $`1-p`$. Conditional on the colors, the red priorities $`1-T_x/p`$ are independent uniforms, with smaller priorities preferred. A vertex is **blocked** if it is the sole vertex of its color in some edge.

Each color has at most $`n^{4/5}`$ monochromatic edges with high probability since $`mp^n\le n^{3/4}L^\delta`$ uniformly. The sum of blocked fractions over monochromatic edges in each color is at most $`L^{3\delta}`$ with high probability. Each blocked incidence on a red edge requires an ordered singleton intersection costing $`p^n q^{n-1}`$, so the expected sum is at most $`m^2p^nq^{n-1}/n=O(M^2/n)=O(L^{2\delta})`$.

Choose fixed $`\xi>0`$ with $`6\delta+3\xi<1`$ and put
```math
 a=L^{-2\delta-\xi},\qquad K=(4\delta+\xi)b,\qquad
 \kappa=4\delta+2\xi<2/3 .
```
Take a cutoff $`t=B`$ or $`T`$. For a test edge $`F`$ expose all ranks outside $`F`$. Let $`\alpha`$ be the fraction of points active in $`A`$. At an active point $`x`$ let $`s_x`$ be the least maximum rank on an active link. Put
```math
 \ell_t=p(1-t/n),\qquad v_x=\max(\ell_t,s_x),\qquad
 b_x=\min(v_x,p(1-K/n)).
```
At inactive points set $`b_x=v_x=p`$. We ignore ties of probability zero. Define
```math
 D_F^t=\{T_x\ge b_x\text{ for every }x\in F\},\quad
 u_x=n\log((1-v_x)/q),\quad t_x=n\log((1-b_x)/q),\quad
 \mu=\frac1n\sum_{x\in F}t_x .
```
The thresholds, including $`\mu`$, depend only on the exterior. A red $`x`$ in the box must be active, and either have priority at most $`K/n`$ or have priority at most $`t/n`$ and win against an entire link. We have $`0\le u_x\le t_x\le(1+o(1))t`$ and $`t_x-u_x\le n\log(1+pK/(nq))\le\kappa b`$.

**Box estimate.** On a typical cut, writing $`C=F\cap A`$ separately for each edge, we have in both orientations
```math
 \sum_{F\in H}\mathbf1_{\{|C|\ge2\}}\Pr(D_F^B\mid p,A)=o(1),\qquad
 |\{F\in H\mid C=\varnothing,\ \alpha\ge a\}|=0 .                        \tag{9}
```
The second assertion bounds the fraction of blocked points in each blue edge by $`a`$. Indeed, if $`F`$ is all blue, a blocked $`x\in F`$ has a witnessing edge blue only at $`x`$. This edge meets $`F`$ only at $`x`$ and supplies an all-red link. Conversely any such link blocks $`x`$.

### Ordinary rank estimates at either cutoff

Put $`R_\nu=n^{-1}\sum_{x\text{ active}} e^{\nu u_x}`$. Uniformly in $`p`$,
```math
 \sum_F q^n\mathbb E R_1=O((1+t)M^2/n),\qquad
 \sum_F q^n\mathbb E R_{1/2}=O(M^2/n).                                   \tag{10}
```
Indeed let $`d_F`$ count all singleton contacts of $`F`$. The expected active fraction is at most $`d_F p^{n-1}/n`$. For $`0<z\le n\log((1-\ell_t)/q)`$ the expected fraction with $`u_x\ge z`$ is at most $`d_F(1-qe^{z/n})^{n-1}/n`$. Relative to the first bound this costs $`e^{-z+O((zL+z^2+z)/n)}`$ by expanding the logarithm. Integrate against $`\nu e^{\nu z}`$, use $`\sum_F d_F\le m^2`$ and $`pq\le1/4`$.

Conditional on the exterior, $`D_F^t`$ has probability $`q^n e^\mu`$. Inside the box the indicators of red are independent with probabilities $`1-e^{-t_x/n}\le t_x/n`$. For $`\alpha<a`$ we count only boxes with at least two red points, at cost at most $`q^n e^\mu\mu^2/2`$. If $`\alpha>0`$ put $`R_{1/2}=\alpha e^w`$. Jensen gives $`\mu\le\alpha(\kappa b+2w)`$, so
```math
 \frac{e^\mu\mu^2}{R_{1/2}}
 \le \alpha(\kappa b+2w)^2 e^{\alpha\kappa b-(1-2\alpha)w}
 =O(a b^2).
```
Here $`w\ge0`$ and $`ab=o(1)`$. The case $`\alpha=0`$ has no cost. The total by (10) is $`O(b^2 L^{-\xi})=o(1)`$.

For $`\alpha\ge a`$ count all boxes, including empty red parts. Discard $`R_1>L^3e^\mu`$. Also discard boxes with any actual red point having $`t_x>\mu+9b`$. For the latter, use the conditional red probabilities and $`t_x\le2t`$ to bound the cost per exterior by $`q^n 2t L^{-9+\kappa}R_1`$. The total costs by (10) are respectively
```math
 O(L^{-3}(1+t)L^{2\delta}),\qquad
 O(t L^{-9+\kappa}(1+t)L^{2\delta}),
```
both $`o(1)`$. On the remaining exteriors $`n^{-1}\sum_x e^{t_x}\le 1+L^\kappa R_1\le L^4 e^\mu`$. Thus every nonempty $`J\subseteq F`$ satisfies
```math
 \sum_{x\in J}(t_x-\mu)\le |J|(4b+\log(n/|J|)).                         \tag{11}
```
All these discarded masses are under ordinary ranks. Markov's inequality makes their conditional masses given $`p,A`$ negligible on a typical cut.

## 3. Color queries for the short cutoff

We now prove (9) with $`t=B`$. We may assume $`m>0`$. Run one tree for each integer $`0\le h\le 2B`$. Ultimately the tree will count the remaining boxes with $`h=\lfloor\mu\rfloor`$, but no query is conditioned on this fact. Set
```math
 a_h=\begin{cases}
 a&h=0,
 \\ 1/(10b)&1\le h<10b,
 \\ 1/2&h\ge10b,
 \end{cases}
 \qquad \tau=a_h/b^2,\quad \lambda=h+11b,\quad
 \rho=q(e^{\lambda/n}-1)/p .
```
For the exteriors of interest $`\alpha\ge a_h`$. Indeed (11) on the active set gives
```math
 (1-\alpha)\mu\le4b\alpha+\alpha\log(1/\alpha)\le 4b\alpha+1/e .
```
If $`h\ge1`$ and $`\alpha<1/(10b)`$, the left side is at least $`1-o(1)`$ and the right side at most $`0.4+1/e`$. For $`h\ge10b`$ and $`\alpha<1/2`$ the left side exceeds $`5b`$ while the right side is at most $`2b+1/e`$.

### Construction and estimates

Query only colors, always at a fresh vertex along each path. If $`j_F`$ members of $`F`$ have been queried and $`c_F`$ answered red, give $`F`$ the likelihood
```math
 Y_F=(q+p\rho)^{-j_F}\rho^{c_F}.
```
It is a positive mean-one martingale since $`0<\rho=O(L/n)<1`$. All paths use the same colors. Any one path can be followed using just its own answers.

Start with the full family at depth $`i=0`$ and total refinement $`s_0=0`$. At each node freeze the entry family $`\mathcal G`$, skip empty families and set
```math
 b_0=\lceil10b\rceil,\quad u=b_0+s_0,\quad
 w=\frac1m\sum_{F\in\mathcal G}Y_F(\text{entry}).
```
If $`u>\lfloor L/32\rfloor`$ count every member there and stop at this leaf. Otherwise take
```math
 H_0=10^4 u,\quad J_0=\left\lfloor\frac{\tau n}{128\cdot2^i}\right\rfloor,
 \qquad d=\frac{10^{16}u\,2^i}{\tau n}.
```
During the round use updated likelihoods in
```math
 S=1+\frac{\sum_{F\in\mathcal G}Y_F}{mw},\qquad
 W_x=\frac{\sum_{F\in\mathcal G,\ x\in F}Y_F}{mwS}.
```
Query any fresh $`x`$ with $`W_x>d`$ by a fixed rule until none remains. Count at that terminal history all members with at most $`J_0`$ queries on them **in this round**. In particular at every still unqueried $`x`$ their incident sum of $`Y_F`$ is at most $`mwS d`$.

Write $`W`$ for the selected fraction just before each answer and $`Q`$ for the running sum of $`W^2`$ in the round. At each level $`1\le r\le r_{\max}=\lceil4\log_2 n\rceil`$, divide $`(0,H_0]`$ into $`2^r`$ intervals of length $`\varepsilon=H_0 2^{-r}`$, open on the left. Group steps by the **new** value of $`Q`$, known before the answer. At the end of each nonempty block start a child with the full prefix through its endpoint, depth $`i+1`$ and refinement $`s_0+r`$. Retain those $`F`$ with at most $`J_0`$ queries on them in the round so far and at least $`J_0/(2r^2)`$ in this block. Continue the parent independently of decisions in the child. Block endpoints are stopping times because the next fraction and decision to query are predictable. An empty block gives no child. For fixed $`s_0`$ there are at most $`4^{s_0}`$ labels, by compositions of $`s_0`$ and the interval choices.

We claim that with probability $`1-o(1)`$ for all trees and rounds, $`Q\le H_0`$ throughout each round and each child has weight at most $`w e^{-400(u+r)}`$. On this event every reached label has entry weight at most $`e^{-400s_0}`$. Every test is counted somewhere. To see coverage, follow the intervals containing the $`(J_0+1)`$-st query on the test if it occurs. At the finest level the width is below $`d^2`$, so exactly $`J_0`$ preceding member queries fall before the interval. At level zero there were none before it. The increases come from left halves when the tracked step is in the right half. Since $`\sum_{r\ge1}1/(2r^2)<1`$, some such left half retains the test in its child. Recursion ends at finite depth. At any counted history the total number queried on the test is at most $`\sum_{i\ge0}\tau n/(128\cdot2^i)<\tau n/32`$.

Here is the probability estimate. Condition only on entry into a specified node and its entry history. A one-step multiplier of $`S`$ is $`1+WX`$, where
```math
 X=\frac{\mathbf1_{\rm blue}+\rho\mathbf1_{\rm red}}{q+p\rho}-1.
```
It has centered increment since $`\mathbb E X=0`$. Uniformly for large $`n`$, $`2/3\le |X|\le1.5`$, the range length is at most $`2.5`$, and $`\mathbb E X^2=pq(1-\rho)^2/(q+p\rho)^2\ge2/3`$. With
```math
 V_0=\sum (WX-\log(1+WX))
```
the process $`\sqrt S\, e^{V_0/16}`$ is a supermartingale. Its multiplier $`(1+z)^{7/16}e^{z/16}`$ is concave on $`-1<z\le1.5`$ by the sign of $`(8+z)^2-112`$ in the second derivative. Also $`z-\log(1+z)\ge z^2/5`$ there by differentiation, so $`Q\le12V_0`$. Since $`S`$ starts at two and stays at least one, stopping at first crossing bounds the probability of $`Q>H_0`$ by $`\sqrt2 e^{-H_0/192}`$. All query times are bounded by $`|V|`$.

For a specified block omit its first step. The remaining steps have total squared fractions at most $`\varepsilon`$, and inclusion of a step in this sum is predictable. Write $`Z`$ for their sum of $`WX`$. The conditional exponential moment for each centered term with exponent parameter $`t'`$ is at most $`\exp((t')^2 W^2)`$ by Hoeffding's lemma. Multiplication and optimization give
```math
 \Pr\{ Z>100\sqrt{\varepsilon(u+r)}\}\le e^{-2500(u+r)} .
```
For a fixed member $`F`$ tilt through the block endpoint by the ratio of its endpoint likelihood to its entry likelihood. For missing blocks stop just before crossing the interval's upper endpoint or at round end, and count no child. The conditional density multiplier on each fresh query in $`F`$ is $`1+X`$, and elsewhere it is one. Thus the new conditional mean of $`X`$ is $`\mathbb E X^2`$ on member queries and zero elsewhere. After subtracting predictable drift the same lower-tail bound holds under the tilt, since the range length is unchanged.

Uniformly $`i\le s_0\le L/32`$ in expanded nodes and $`1/\tau`$ grows at most as a power of $`L`$, so $`J_0\ge \tau n/(256\cdot2^i)\gg L^3`$. Membership in the child leaves at least $`J_0/(4r^2)`$ member steps even after omission. The drift is then at least
```math
 \frac{J_0 d}{6r^2}\ge \frac{10^{16}u}{1536r^2}
 >200\sqrt{\varepsilon(u+r)} .
```
For the last inequality use $`r^2\sqrt{1+r}\,2^{-r/2}\le10^3`$, by bounding $`r\le16`$ directly and taking successive ratios thereafter. Thus membership together with $`Z\le100\sqrt{\varepsilon(u+r)}`$ costs at most $`e^{-2500(u+r)}`$ under the tilt. Multiplying by the starting weights and summing bounds expected child weight on this event by $`w e^{-2500(u+r)}`$. Markov's inequality and the ordinary upper tail give failure probability at most $`2e^{-2100(u+r)}`$ for the claimed child bound. Summing over $`2^r`$ blocks, $`4^{s_0}`$ labels, the crossing probabilities and $`O(B)`$ trees gives $`o(1)`$ since $`b_0\ge10b`$.

### The cost at a counted history

Fix a label and a counted $`F`$. Given its history and the ranks outside $`F`$, the queried members $`J`$ have independent uniform ranks on their indicated color intervals. All unqueried members are fresh. Put $`j=|J|`$, and let $`v`$ be the mean of the $`t_x`$ on $`F\setminus J`$. Each queried red rank in a retained box must have $`t_x\le\mu+9b\le\lambda`$, so the conditional chance of meeting its threshold is at most $`\rho`$. Blue answers cost nothing. Thus the cost after integrating the inside ranks is bounded by
```math
 \rho^{c_F}q^{n-j}e^{(1-j/n)v}
 =q^nY_F\exp\{v+(j/n)(\lambda-v)\}.                                     \tag{12}
```
By (11) applied to $`J`$ and to its complement,
```math
 \mu-v\le \frac{j}{n-j}(4b+\log(n/j))=o(1),\qquad v\le\mu+5b ,
```
with zero first error at $`j=0`$. These bounds use $`j\le\tau n/32`$ and $`\tau\le b^{-2}`$. In particular $`(j/n)(\lambda-v)\le o(1)`$. We keep $`v`$ in the main exponent. Replacing it there by $`\mu`$ without controlling the increase could lose a large factor.

At leaves the sum of (12) costs $`o(1)`$ since $`m q^n e^{2B}\le n^{3/4+o(1)}`$, there are $`O(B)`$ trees and the sum over $`s_0>\lfloor L/32\rfloor-b_0`$ of $`4^{s_0}e^{-400s_0}`$ beats these factors. Here we retain only the local entry bound before conditioning.

At an expanded terminal put $`k=\lfloor v\rfloor`$ and use the following deterministic choices for each $`h,k`$.
```math
 \begin{array}{c|c|c|c}
 \text{range}& z& D_h &\text{number of pairs in range}\\ \hline
 h=0 &0&e^2&O(1)
 \\ 1\le h<10b&\max(0,k-\kappa b-2)&e^3 L^\kappa&O(b^2)
 \\ h\ge10b& k-2&e^3&O(Bb)
 \end{array}
```
Here $`h=0`$ gives $`v\le\mu/(1-j/n)<2`$ by nonnegativity. In the other ranges $`k`$ has $`O(b)`$ choices per $`h`$ by the preceding mean estimates. With $`y=1-qe^{z/n}`$ we have $`0.4<y\le p`$ and
```math
 q^n e^v\le D_h(1-y)^n.                                                 \tag{13}
```
At least $`\tau n/2`$ unqueried members have a link with all ranks at most $`y`$. For zero shift use $`\alpha\ge a_h`$ directly. Otherwise the largest $`\lceil\tau n\rceil`$ unqueried values have total excess above $`v`$ of at most $`o(n)`$ by (11) and $`\mu-v\le o(1)`$. If fewer than $`\lfloor\tau n\rfloor`$ values were at least $`v-1`$, the remaining values would contribute a deficit of order $`n`$, contradicting the mean. At those large values $`u_x\ge t_x-\kappa b\ge z`$ in the middle range. In the last range $`t_x\ge v-1>\kappa b`$ forces $`u_x=t_x`$, giving the assertion there too.

## 4. A capped second moment and the bias integral

For any set $`A_y`$ of vertices with ranks at most $`y`$, let $`U`$ count its contained edges and $`m_x`$ count these edges through $`x`$. For any fixed cap $`c>0`$ define
```math
 \Phi_c(U)=\frac{U^2}{c+U},\quad
 \gamma_x=\frac{c m_x(U-m_x)}{(c+U)(c+U-m_x)},\quad
 \Gamma_c(A_y)=\sum_x\gamma_x .
```
Two facts will be used. First, if $`A_1\subseteq A_2`$, then $`\Gamma_c(A_1)\le2\Gamma_c(A_2)`$. Indeed, using counts on $`A_1`$ put $`g_x=c(U-m_x)/(c+U-m_x)`$. For any $`n`$-set $`D`$ the part of $`\sum_x m_xg_x`$ on $`D`$ is at most $`U\sum_{x\in D}g_x`$. The part outside is at most
```math
 \frac{cU}{c+U}\sum_{x\notin D}m_x
 =\frac{cU}{c+U}\sum_{x\in D}(U-m_x)
 \le U\sum_{x\in D}g_x .
```
Divide by $`c+U`$, increase to $`A_2`$ on the right using monotonicity of both $`U/(c+U)`$ and $`g_x`$, then average over edges contained in $`A_2`$. Empty families are immediate.

Second, for ordinary independent ranks, put $`f(y)=\mathbb E\Phi_c(U)`$. Differentiating the finite product measure one vertex at a time gives
```math
 y f'(y)-n f(y)=\mathbb E\sum_x
 \left(\Phi_c(U)-\Phi_c(U-m_x)-\frac{m_x}U\Phi_c(U)\right)
 =\mathbb E\Gamma_c(A_y).
```
Indeed $`yf'(y)`$ sums the expected losses upon deleting present vertices, $`\sum_x m_x=nU`$, and direct subtraction gives $`\gamma_x`$ with zero convention at $`U=0`$. Since $`0\le f(y)\le m y^n`$, integration on any interval inside $`(0,1)`$ yields
```math
 \int y^{-n}\mathbb E\Gamma_c(A_y)\,\frac{dy}{y}\le m .                 \tag{14}
```
The derivative uses the edge size $`n`$ even when $`c`$ is smaller.

For a terminal pair $`h,k`$ take $`c=\tau n`$. Keep only the local requirement that at most $`n^{4/5}`$ all-red edges miss $`F\setminus J`$. This follows from the typical color count and is determined by the exterior and the queried colors. After integrating the box, use the ordinary conditional rank law again on $`F`$, with no box restriction. In particular the ranks on $`F\setminus J`$ are redrawn independently. With probability at least $`1/2`$, at least $`c/10`$ of the points identified after (13) now have rank at most $`y`$, by a binomial tail. Their links give distinct early edges meeting $`F`$ at distinct singletons. On this redraw
```math
 U\ge c/10,\qquad U-m_x\ge c/11\quad(x\in F\setminus J),\qquad
 \sum_{x\in F\setminus J}m_x\ge U/2 .
```
The last inequality uses $`y\le p`$ and $`n^{4/5}=o(c)`$. Thus
```math
 \sum_{x\in F\setminus J}\gamma_x\ge\frac{cU}{2(c+U)}\frac1{12}\ge c/264.
```

We may therefore multiply the bound from (12) and (13) by $`528/c`$ times the conditional expectation of this last sum. Drop the exterior restrictions after this comparison. Once integrated, each redraw gives the same ordinary law given the history, so linearity allows one sample for the sum over tests. In that sample, summing first over unqueried vertices gives
```math
 \sum_{F\text{ counted}}Y_F\sum_{x\in F\text{ unqueried}}\gamma_x
 \le mwS d\,\Gamma_c(A_y).
```
This uses the terminal incidence bound. Thus for the label and $`h,k`$ at fixed $`p`$ we have an upper bound
```math
 O(1)\frac{m D_h (1-y)^n d}{c}
 \mathbb E[\mathbf1_{\{\text{reached},\ w\le e^{-400s_0}\}} w S\Gamma_c(A_y)] .  \tag{15}
```

Given entry, $`S-1`$ is a convex combination of ratios of terminal to entry likelihood for the full entry family, with coefficients $`Y_F(\text{entry})/(mw)`$. Each tilt changes the red probability on fresh queries in its chosen member to $`p\rho/(q+p\rho)\le p`$ until terminal time. Couple with ordinary ranks by giving each vertex one independent uniform for its color and another for its quantile within that color. Use the lower red threshold only where the tilted path calls for it. The path may change, but every modified rank only increases relative to the ordinary array. The same coupling preserves the entry information. By the first potential fact the tilted expectation of $`\Gamma_c`$ is at most twice the ordinary one given entry. Hence the expectation in (15) is at most $`3e^{-400s_0}\mathbb E\Gamma_c(A_y)`$ by conditioning at entry and then dropping the entry restrictions. We never condition this comparison on success in other branches or on a global color count.

For fixed $`h,k`$ the cap and $`z`$ are independent of $`p`$, and $`dy/dp=e^{z/n}\ge1`$. Use $`(1-y)^n\le4^{-n}y^{-n}`$, the density $`4n/L`$ of the original bias and (14). The label sum uses $`i\le s_0`$ and
```math
 \sum_{s_0\ge0} 4^{s_0}e^{-400s_0}(b_0+s_0)2^{s_0}=O(b).
```
Substitution of $`d`$ and $`c`$ into (15) now gives $`O(b D_h M^2/(\tau^2 n L))`$ per pair. Summing in the three ranges of the table gives respectively
```math
 O(b^5L^{-1+6\delta+2\xi}),\qquad
 O(b^9L^{-1+6\delta+2\xi}),\qquad
 O(b^6L^{-\theta+2\delta}).
```
All tend to zero. This is the step requiring an average over the bias.

On the simultaneous good event for the colors the trees cover every test and the retained local conditions hold. We bounded expected masses using only those local conditions. Conditional expectation and Markov's inequality therefore give the first part of (9). For $`C=\varnothing`$ the box holds automatically, and the condition $`\alpha\ge a`$ involves only the colors. Its integer count must vanish on a typical cut. This proves (9).

## 5. Conditional priorities and recoloring

Call a transversal of the red edges safe if every member is unblocked and it contains no entire red projection $`F\cap A`$ of any mixed edge. Define safety in blue in the same way. If both colors have safe transversals, prune each to an inclusion-minimal one. Every surviving point then has a private monochromatic edge, so each transversal has size at most the corresponding monochromatic count, less than $`n`$ on a typical cut. Flipping both transversals leaves both colors on every formerly monochromatic edge and cannot make a mixed edge monochromatic. Thus in a noncolorable family some side has no safe transversal on a typical cut.

We show on a typical cut that **any** favorable $`X`$ on one side yields a safe transversal on that side. Use red notation. Exclude blocked vertices and $`X`$ from the selection, and let $`f_E`$ be the fraction excluded in each $`E\in G`$. By (2), (9) in the opposite orientation and the blocked incidence estimate,
```math
 f_E\le1/4+a,\qquad \sum_{E\in G} f_E\le 2L^{3\delta}.
```

Assign independent uniform priorities to all red vertices, including excluded ones. Condition on a hit on every $`E\setminus X`$ for $`E\in G`$, meaning a priority at most $`B/n`$ somewhere in that set. This conditioning has positive probability. Blocked points outside $`X`$ still participate in the hits. Select every unexcluded point that wins the minimum priority on a whole $`E\in G`$ at priority at most $`B/n`$, or lies on such an edge and has priority at most $`K/n`$.

### The comparison

For $`S`$ outside $`X`$, let $`H'_0`$ require hits on the edges of $`G`$ disjoint from $`S`$. For $`x\in S`$ let $`H'_x`$ require hits on all incident edges of $`G`$, still counting hits only off $`X`$. Product association for the increasing events in the marks gives
```math
 \Pr\left(\bigcap_{x\in S}H'_x\ \middle|\ H'_0\right)
 \ge\prod_{x\in S}\Pr(H'_x)\ge (1-L^{-3})^{|S|}.
```
For an event that, with priorities on $`S`$ fixed, can only be hurt by decreasing the other priorities, its probability given all hits is at most its ordinary probability times $`(1-L^{-3})^{-|S|}`$. Indeed drop the $`H'_x`$ from the numerator, use opposite monotonicity for $`H'_0`$ and the event on the other coordinates, and use independence of $`H'_0`$ from the priorities on $`S`$. The association used here follows by conditioning on one coordinate at a time, since increasing functions of one variable have nonnegative covariance by comparison with an independent copy. The same argument allows a blocked singleton outside $`X`$. For a singleton in $`X`$ the factor is one because no hit uses its priority.

If $`E\in G`$ is missed, its winner must be excluded and every unexcluded priority there exceeds $`K/n`$. For each possible excluded winner apply the comparison with factor at most two. For its priority $`t'\le K/n`$, the other priorities cost at most $`e^{-(1-f_E)K}`$. Above $`K/n`$ integrate $`(1-t')^{n-1}`$ to get at most $`e^{-K}/n`$. Summing over excluded winners and over edges bounds the miss probability by
```math
 \sum_{E\in G}2 f_E(K+1)e^{-(3/4-a)K}
 =O\left((1+b)L^{3\delta-(3/4-a)(4\delta+\xi)}\right)=o(1).
```
Here $`ab=o(1)`$. This is why the short interval of priorities is included.

### Edges set aside and forbidden projections

Write $`m_0=2^n\sqrt n L^\delta`$. With high probability the red count is at most $`L m_0p^n`$ by Markov's inequality. By (9) and the uniform size condition on $`J_E`$, on good cuts each designated red edge has at least $`(1-\eta_n)n`$ unblocked eligible points in $`J_E`$ for a deterministic $`\eta_n=o(1)`$. Independently of the priorities give every point an extra coin with success probability $`\lambda'/n`$, where
```math
 \lambda'=\frac{\log(m_0p^n)+4b}{1-\eta_n}.
```
Use successes only on unblocked eligible points of designated red edges. Each such edge is missed with probability at most $`e^{-(1-\eta_n)\lambda'}`$, so the total miss probability is at most $`L^{-3}`$. If there are no designated edges simply omit the coins and take $`\lambda'=0`$.

Use the union of the selections before pruning. For any prescribed set of $`j`$ red points the conditional probability of selecting them all is at most $`(D'/n)^j`$, with $`D'=2B+\lambda'`$. Indeed for the ordinary selection their priorities must be at most $`B/n`$, and the comparison costs at most $`2^j`$. Sum over assignments of the two kinds of selection and use independence of the extra coins. Uniformly $`D'\le(3/4+o(1))L`$ since $`\log(m_0 p^n)`$ lies between $`(1/4+o(1))L`$ and $`(3/4+o(1))L`$.

If a mixed projection $`C=F\cap A`$ is selected, then $`|C|\ge2`$ by blocking. First rule out the presence of **any** all-red edge $`E`$ meeting $`F`$ in $`j\ge2`$ points. For fixed $`E,F`$ the crude conditional bound just given, averaged over colors with $`E`$ red, is at most
```math
 p^n(D'/n)^j(q+pD'/n)^{n-j}.
```
Summing over pairs costs at most
```math
 m^2(pq)^n (D'/(nq))^2 e^{(p/q)D'}=o(1).                              \tag{16}
```
This estimate holds even with $`D'=T`$.

If an extra coin is used for $`x\in C`$ and the preceding case is absent, some eligible designated edge meets $`F`$ only at $`x`$ and has its link red. The existence of such a link depends only on the exterior colors, with probability at most $`n^{-1-\epsilon}`$ by (1) and monotonicity. Charge one such $`x`$, use its coin and bound selection on all other points crudely. Summing over $`F,x`$ and memberships in $`C`$ costs at most
```math
 m q^n n^{-1-\epsilon}(p/q)\lambda' e^{(p/q)D'}\le n^{-\epsilon+o(1)} .
```
Indeed $`e^{\lambda'}=m_0 p^n n^{o(1)}`$ when coins are used, $`B=o(L)`$ and $`(pq)^n\le4^{-n}`$.

It remains to count projections selected by ordinary priorities alone. Those with $`|C|>L^2`$ have total expected bound at most
```math
 m q^n\sum_{j>L^2}(3B)^j/j!=o(1)
```
by the factorial tail. For smaller projections each selected point must have won on a red edge meeting $`F`$ just there, or have a short priority on such an edge. Thus $`D_F^B`$ holds. At fixed colors and fixed priorities on $`C`$, decreasing outside red priorities raises outside ranks, which can only hurt this box. Blue ranks within their color interval are immaterial. The comparison with $`S=C`$ gives an upper bound
```math
 (1-L^{-3})^{-|C|}\Pr(D_F^B\mid p,A)
 \le (1+o(1))\Pr(D_F^B\mid p,A)
```
whenever $`C`$ is eligible for the ordinary selection. Otherwise the ordinary selection probability is zero. Sum by (9).

All bounds averaged over colors above are bounds on nonnegative quantities depending on the cut alone, valid for every favorable $`X`$ there. Markov's inequality makes them small on a typical cut without a union over choices of $`X`$. Thus with positive conditional probability we have a safe transversal. This proves Theorem 1 and shows that a side lacking a safe transversal can be used for Theorem 2. The family set aside was removed only from the test. The transversal still covers its monochromatic edges.

## 6. Ordinary priorities over a longer interval

Work in both fixed orientations before selecting a side lacking a safe transversal. Use all red edges, ordinary unconditioned priorities and $`X=\varnothing`$. Select all unblocked winners on whole red edges and all unblocked points on them of priority at most $`K/n`$. The same excluded-winner estimate applies without any conditioning, since all missed edges still have an excluded winner and no unexcluded short priority. With probability $`1-o(1)`$ all winners have priority at most $`T/n`$, by $`mp^n e^{-T}\le n^{-1/20}L^\delta`$. On coverage in a side lacking a safe transversal the selection contains some whole mixed projection. Its size is at least two. Intersect with the event that all winners pass the cutoff and apply (16) with $`D'=T`$, using the unconditional probability of the necessary priority inequalities. This excludes, up to probability $`o(1)`$, the case that an all-red edge meets the witnessing edge $`F`$ twice or more. Every point of $`C`$ then has an all-red edge meeting $`F`$ just there, and $`D_F^T`$ holds.

If all red ranks in this box were at least $`\ell_B`$, the short box $`D_F^B`$ would also hold. This possibility has probability $`o(1)`$ by (9) and the typical cut estimate. Hence at least one red rank is below $`\ell_B`$. Apply the ordinary discards in Section 2 at $`t=T`$. For the point just found,
```math
 \mu+9b\ge t_x\ge n\log(1+pB/(nq))=(1+o(1))B .
```
Thus $`\mu\ge B/2`$ and (11) on the active set gives $`1-\alpha=O(b/B)`$.

Conditional only on the exterior and the long box, the red count in $`F`$ has independent indicators with total mean $`(1+O(L/n))\mu`$, by expansion of $`1-e^{-t_x/n}`$. This calculation precedes imposing any restrictions on individual red ranks. Since $`B/2\le\mu\le (0.8+o(1))L`$, the probability of a count outside $`[B/4,2L]`$ is $`e^{-\Omega(B)}`$ by Chernoff bounds. The total box mass with $`\alpha\ge a`$ is at most a power of $`L`$, since $`e^\mu\le1+L^\kappa R_1\le (a^{-1}+L^\kappa)R_1`$ and (10) applies. The count exception therefore costs $`o(1)`$.

Put $`h=\lfloor\mu\rfloor`$, which lies in the stated range. By (11) applied to all positive deviations from the mean, their sum is at most $`(4b+1)n`$, and the negative deviations have the same total magnitude. Thus at least $`\beta n`$ points have $`t_x\ge h-s`$. Since $`h-s\gg b`$, each of these satisfies $`u_x=t_x`$ and has a link completed by $`y=1-qe^{(h-s)/n}`$. This is an exterior condition. The upper bound in (4) follows by counting at most $`m`$ possible links in a fresh draw and dividing by $`\beta n`$. For a fixed $`p,h,F`$ the probability of the box with that exterior condition and mean level is at most $`q^n e^{h+1}P_F(y)`$. Where the lower bound in (4) fails, use $`q^n e^h=e^s(1-y)^n`$ and $`y>0.4`$. The total cost over all $`F,h`$ is
```math
 O(L e^{-s}M^2/n)=o(1).
```

The union of the exceptions in both orientations has probability $`o(1)`$ in the joint experiment. Outside that union at least one side lacks a safe transversal, and every such side supplies a witness. By Markov's inequality, on a typical cut the conditional probability of avoiding all exceptions is at least $`1/2`$. Choose a side lacking a safe transversal and condition the ordinary priorities on this success. Take the first witnessed edge in a fixed ordering. For any prescribed $`I\subseteq A`$, inclusion in its projection requires all priorities on $`I`$ to be at most $`T/n`$ under the original independent priorities. Division by the success probability gives (3) for every nonempty $`I`$. This proves Theorem 2.

## 7. Selecting a common bias and a common draw

We retain a long box from Section 6 with a few extra restrictions. All initial exclusions are made in both fixed orientations.

### Preparing the possible centers

First restrict which edges may serve as centers. Keep every edge as a possible neighbor throughout. For $`r=1,\ldots,n`$, repeatedly choose an $`r`$-set lying in more than
```math
 m b^2 r^2 (1/2+L/n)^r
```
remaining centers, if one exists, and discard all centers containing it. Make these choices deterministically before drawing ranks. At each $`r`$ there are at most $`1/(b^2r^2(1/2+L/n)^r)`$ choices. A long box requires every rank of its center to be at least $`\ell_T`$, and $`1-\ell_T\le1/2+L/n`$. Thus by the union bound the probability of a long box on any discarded center is $`O(b^{-2})`$. After restriction the number of centers containing any $`r`$-set is bounded by the displayed threshold.

Next let $`W`$ consist of vertices of degree greater than $`1000 L b^2m/n`$. Then $`|W|\le n^2/(1000 L b^2)`$ by total degree. With probability $`1-o(1)`$ the red count on $`W`$ is at least $`p|W|-n/(10b)`$ by Hoeffding's inequality. A retained long box on $`F`$ with $`|F\cap W|\ge n/b`$ has at most $`2L`$ red points in $`F`$, forcing an excess over the mean on $`W\setminus F`$ of at least $`n/(4b)`$ for large $`n`$. This costs at most
```math
 \exp(-n^2/(8b^2 |W|))\le n^{-125}
```
when the event is possible. It is independent of all ranks on $`F`$ being at least $`\ell_T`$. The sum of the probabilities of that inside condition is at most $`m(q+pT/n)^n\le n^{1.55+o(1)}`$. We can therefore exclude centers with $`|F\cap W|\ge n/b`$ in advance. The same exclusion with $`32`$ in place of $`b`$ in the definition of $`W`$ and the deviation bounds may be imposed simultaneously.

By Section 6 the probability of having at least one remaining witness in the union of the two orientations is $`1-o(1)`$ on average over the initial bias. If the average failure probability is $`\zeta_n`$, restrict to the central subinterval of relative width $`\sqrt{\zeta_n}+1/b`$. Its average failure is still $`o(1)`$. Some fixed initial bias there has success probability $`1-o(1)`$, and one fixed orientation then has success probability at least $`1/3`$. Use its bias $`p`$, so $`|p-1/2|=o(L/n)`$. We have used the union bound before choosing the orientation. No product law is asserted after choosing a favorable orientation separately on each outcome.

At this fixed bias the red count is at most
```math
 u=L\,2^n\sqrt n\,L^\delta\max(p,q)^n=n^{1/2+o(1)}
```
except with probability $`o(1)`$ by Markov's inequality. For each remaining $`F`$ and possible $`h`$, let $`G_{F,h}`$ be the exterior event that $`h\le\mu<h+1`$ for the long box, (11) holds and at most $`u`$ red edges miss $`F`$. For this $`h`$ write
```math
 y_0=1-qe^{h/n},\qquad y=1-qe^{(h-s)/n},\qquad
 a_0=m y_0^{n-1}/n,\qquad a_s=m y^{n-1}/n .
```
Both biases are within $`2L/n`$ of $`1/2`$ and $`y<p`$. Integrating the logarithmic derivative of $`(1-qe^{(h-s)/n})^{n-1}`$ in $`s`$ gives
```math
 a_s/a_0=e^{s+O(L^2/n)}
```
uniformly, since the derivative is $`(1-1/n)(1-y)/y=1+O(L/n)`$.

For $`s=b^2`$ impose one more exterior condition in $`G_{F,h}`$, namely $`|X_F(A_y)|\le 4nu/(h-s)`$ where $`A_y=\{x\mid T_x\le y\}`$. To justify the restriction, first expose just the exterior subset at $`y`$. It determines $`X_F(A_y)`$. Each distinct missing point there independently enters the red set by $`p`$ with probability
```math
 (p-y)/(1-y)=1-e^{-(h-s)/n}\ge (h-s)/(2n).
```
Each entering point completes a different edge missing $`F`$, since that edge had just that one missing point. Above the proposed cutoff the binomial mean exceeds $`2u`$, so at most $`u`$ completions costs at most $`e^{-u/4}`$. This calculation precedes imposing the other exterior conditions. On the specified mean level the independent inside probability of the long box is at most $`q^n e^{h+1}`$. Summing the product with the tail over $`F,h`$ costs $`o(1)`$ since $`m q^n e^{0.82L+1}`$ is polynomial in $`n`$.

### A level with many exterior events

The probability of at least one retained witness remains bounded below. Each requires $`G_{F,h}`$ and has box cost at most $`q^n e^{h+1}`$ given the exterior. Summing over $`O(L)`$ levels gives a single $`h`$ for which
```math
 \sum_F\Pr(G_{F,h})\gg\frac1{L q^n e^h}
 \gg \frac{m a_0}{R_*}.                                                \tag{17}
```
Indeed $`(q^n e^h)a_0=m[y_0(1-y_0)]^n/(ny_0)\le C_0 R_* /(Lm)`$. Keep just the centers with $`\Pr(G_{F,h})\ge c_1 a_0/R_*`$ for a sufficiently small absolute $`c_1>0`$. This loses at most half the lower bound. As in Section 6, $`G_{F,h}`$ ensures $`\beta n`$ active points at $`y`$. This proves the fresh-draw bounds for each kept center using $`a_0\asymp e^{-s}a_s`$.

### Transferring the exterior events to one sample

Take one full sample of ordinary ranks at the selected parameters. For $`E\in H`$ let $`r_E`$ be its maximum rank and write $`[z]_+=\max(0,z)`$. Define
```math
 V_1=\sum_{E\in H}\left[n\log((1-r_E)/q)-h+1\right]_+ .
```
Integration of the tail gives
```math
 \mathbb E V_1=m\int_0^\infty[1-qe^{(h-1+z)/n}]_+^n\,dz\le C_0 n a_0 .
```
Indeed the integrand starts at $`O(y_0^n)`$ and, until it vanishes, its logarithmic derivative is $`-(1-y')/y'\le-1/2`$ with $`y'=1-qe^{(h-1+z)/n}`$.

For a kept $`F`$ condition just on an exterior satisfying $`G_{F,h}`$. Put $`d_x=[t_x-h+1]_+`$ and $`S_1=\sum_{x\in F}d_x`$. Then $`S_1\ge n`$ and $`\max d_x=O(L)`$. If $`d_x>0`$, we have $`t_x=u_x`$ since $`h-1>\kappa b`$. Choose a link attaining the minimum maximum rank. Whenever $`T_x\le\ell_T`$, its corresponding edge has maximum rank at most $`v_x`$ and contributes at least $`d_x`$ to $`V_1`$. These edges are distinct for different $`x`$. The sum of the $`d_x`$ kept by these independent indicators has mean $`\ell_T S_1\ge0.4 S_1`$ and variance $`O(L S_1)`$. Thus with conditional probability $`1-o(1)`$ it is at least $`n/5`$ by Chebyshev's inequality.

Of the $`\beta n`$ or more active points, at least $`n/3`$ have rank at most $`y`$ and at least $`n/3`$ have rank greater than $`y`$, with conditional probability $`1-o(1)`$ by binomial tails since $`\beta\ge0.88`$ for large $`n`$. The first group gives actual distinct singleton contacts with early edges and the second gives distinct members of $`X(A_y)`$. Every early edge missing $`F`$ was counted among the at most $`u`$ red edges missing $`F`$ because $`y<p`$.

Let $`Z`$ count kept centers satisfying $`G_{F,h}`$ and both inside requirements on the same sample. No independence across centers is needed. By (17) and the implication $`Z>0\Rightarrow V_1\ge n/5`$,
```math
 \mathbb E Z\gg m a_0/R_*,\qquad \Pr(Z>0)\le C_0 a_0 .                    \tag{18}
```
In particular $`Z\le m`$ gives $`R_*\gg1`$. Discard outcomes with $`0<Z<c_2 m/R_*`$, losing at most $`C_0 c_2 m a_0/R_*`$ in expectation. Also discard $`|\mathcal D|>C_2 n R_* e^s`$ for the edges in $`A_y`$. Since $`\mathbb E|\mathcal D|=m y^n=n y a_s`$, this loses at most
```math
 \frac{m\mathbb E|\mathcal D|}{C_2 n R_* e^s}
 =O\left(\frac{m a_0}{C_2 R_*}\right).
```
Choose $`c_2`$ small and $`C_2`$ large to retain at least half the lower bound in (18). Since $`Z\le m`$, the retained event has probability $`\gg a_0/R_*`$. Taking its successful centers gives (5), and the preliminary exclusion of shared subsets divided by $`|\mathcal C|`$ gives (6). The stated conclusions ask only for existence of a family with the specified properties of $`A_y`$ and $`H`$. Passing from the full ranks to $`A'=A_y`$ therefore preserves this lower bound, even though the test with $`V_1`$ uses more information.

### Counting distinct points

Take $`s=b^2`$. The upper degree bound in (7) was imposed outside fewer than $`n/b`$ points per center. Points below the lower cutoff there have individual activation probability at most $`c e^{-s}a_s/(R_* b)`$ by a union bound over their links. If more than $`13n/b`$ points were below the cutoff, activation of $`\beta n`$ points would activate at least $`n/b`$ of them. Markov's inequality would give $`P_F(y)\le c e^{-s}a_s/R_*`$, impossible for $`c`$ smaller than the fresh-draw lower bound constant. This proves (7).

Use also the simultaneous degree exclusion with $`32`$ in place of $`b`$. Each group of size at least $`n/3`$ retains at least $`n/3-n/32-13n/b\ge n/4`$ points with degree $`O(Lm/n)`$ and still satisfying the lower cutoff. A vertex occurs in at most its degree many centers. Dividing the incidence count $`\ge n|\mathcal C|/4`$ by the degree bound gives $`\gg n^2/(R_* L)`$ distinct vertices in each group. The exterior bound $`4nu/(h-s)\le n^{3/2+o(1)}`$ proves the rest of (8). This completes the proof of Theorem 3.

## 8. What the conditions leave open

### The edge budget does not ensure favorable marking

Fix an integer $`t_0>1/\theta`$. For large $`k`$ put $`d=\lfloor c\log k\rfloor`$, $`n=kd`$ with $`c>0`$ sufficiently small. Take $`\lfloor\sqrt n\rfloor`$ disjoint components. Each consists of $`d`$ blocks, each containing $`2^k`$ disjoint $`k`$-sets, with all blocks disjoint. Take as edges the unions of one choice in every block of a component. There are at most $`2^n\sqrt n`$ edges. Coloring each $`k`$-set with both colors gives Property B.

At every initial bias, take a color of probability at least one half. The probability of at least $`t_0`$ monochromatic choices of this color in one block is at least a constant $`c_{t_0}>0`$ for large $`k`$, by comparison with a binomial variable of parameters $`2^k,2^{-k}`$ whose law tends to Poisson of mean one. Choose $`c`$ so small that $`\sqrt n\,c_{t_0}^d\to\infty`$. Independence then gives, with high probability, a component with at least $`t_0`$ choices in every block. Retain exactly $`t_0`$ such choices per block.

For each point of a retained choice, an unmarked edge through it exists unless its own choice has a mark or all retained choices in some other block have marks. The probability of these exceptions is at most
```math
 B/d+d(B/d)^{t_0}=o(1)
```
since $`B/d=O(L^{-\theta})`$. For the test using all edges, each such point has $`r_x(\varnothing)=1-o(1)`$. Removing mark eligibility can only increase these probabilities. A favorable set would therefore have to contain every point of a retained edge. This is impossible. Yet no two original edges meet in a singleton, so the example lacks the projection structure of Theorem 2. In fact all these edges may be set aside under (1) with $`J_E=E`$, since a link at $`x`$ requires all other points of its own $`k`$-set.

### Simultaneous contacts alone can occur in a colorable family

The following example tests (5), the activation and fresh-draw conclusions, and the degree bounds. It illustrates why (6) imposes a separate constraint.

Put $`r_0=\lfloor n/L\rfloor`$, $`d=\lceil n/L\rceil`$, $`k=n-d`$, $`g=\lceil(\log_2 n)/2\rceil`$, $`t_0=n-r_0-g`$ and $`N=\lfloor 2^n\sqrt n/4\rfloor`$. Use disjoint groups $`U_1,\ldots,U_{r_0}`$ of size $`k`$, a set $`Q`$ of size $`g`$ and two separate pools of $`n^4`$ points each, all disjoint. Take $`N`$ distinct centers balanced across the groups, each a whole $`U_i`$ plus a $`d`$-set from the first pool. There are enough choices by $`\binom{n^4}d\ge(n^4/d)^d`$.

Independently choose $`N`$ neighbors. Each contains $`Q`$, one independent uniform point of each group and a uniform $`t_0`$-set of the second pool. The probability of duplicates is at most $`N^2/\binom{n^4}{t_0}=o(1)`$. With probability $`1-o(1)`$ each group point appears in between $`N/(2k)`$ and $`2N/k`$ neighbors by binomial tails. Every neighbor meets each center just once. Giving both colors to every group and to $`Q`$ properly colors the family.

Fix either allowed $`s`$. Take $`h=\lceil B\rceil`$ and $`p=1-\tfrac12e^{-h/n}`$, so $`y_0=1/2`$ and $`y=1-\tfrac12e^{-s/n}`$. Here $`R_*\asymp L`$ and $`e^{-s}a_s\asymp n^{-1/2}`$. Conditional on $`Q\subseteq A_y`$, an event of probability $`\asymp n^{-1/2}`$, first expose the other ranks. Write $`f_i=|U_i\cap A_y|/k`$ and let $`v`$ count early points in the second pool. With probability $`1-o(1)`$,
```math
 0.4\le f_i\le0.6\quad\text{for all }i,\qquad
 \tfrac12\le\prod_i(f_i/y)\le2,\qquad
 (v)_{t_0}/(n^4)_{t_0}=(1+o(1))y^{t_0},
```
where $`(a)_t`$ is the falling factorial. The first assertion follows from Hoeffding's inequality. The product has mean one and second moment $`(1+(1-y)/(ky))^{r_0}=1+O(1/L)`$. For the last assertion, with high probability $`|v/n^4-y|\le n^{-3/2}`$, and expanding the logarithms gives error $`O(t_0 n^{-3/2}+t_0^2/n^4)`$.

Conditional on these ranks, the independent choices of neighbors give expected early count
```math
 N \left(\prod_i f_i\right)\frac{(v)_{t_0}}{(n^4)_{t_0}}
 \asymp N y^{n-g}\asymp n e^s .
```
For any specified point of $`U_i`$, the mean number of neighbors choosing it and early elsewhere is that expression divided by $`k f_i`$, of order $`e^s`$. Binomial tails and a union bound over fewer than $`n^2`$ points give positive counts everywhere and early count of order $`n e^s`$ with probability $`1-o(1)`$. Averaging over designs and applying Markov to conditional failure gives one fixed family with the distinctness and degree bounds above and conditional success $`1-o(1)`$ given $`Q\subseteq A_y`$. This calculation needs no independence between the early indicators of overlapping edges in a fixed family.

There are then no early centers. Every early neighbor hits every center. At least $`k\ge\beta n`$ points per center are active, with $`0.4k\ge n/3`$ actual contacts. The same event gives the fresh probability lower bound for every center. Group points have $`d_F(x)\asymp m/n`$ and degree $`O(Lm/n)`$, with only $`d=o(n/b)`$ other points per center. Thus the contact and degree conclusions under discussion hold even with $`N`$ centers. But every nonempty subfamily of these centers has some whole $`U_i`$ common to at least a $`1/r_0`$ fraction, violating (6) at $`r=k`$. Also the chance of any whole $`U_i`$ having all ranks at least $`\ell_T`$ in the initial experiment is at most $`r_0(1-\ell_T)^k=o(1)`$.

### Remaining question

The proof of (9) pays for $`O(Bb)`$ pairs of levels in the last range. Taking $`B`$ of order $`L`$ would exhaust the gain from averaging the bias. The examples also show why large mark probabilities or simultaneous contacts considered separately do not give a contradiction. It remains to force favorable sets on both sides with probability bounded away from zero, or to exclude the full collection of necessary conditions by other means. No unrestricted logarithmic improvement at the square-root scale or determination of the order of $`m(n)`$ follows here.

## Review and scope

An independent OpenAI Codex review checked the written proof, including the likelihood for each answer in a color query, the change of measure in the capped second moment, and the transfer to one common random draw. The review identified the need to stop at the first violation in the peeling argument and to state both directions of the blocked-point equivalence. The presentation above incorporates those changes.

The factor $`L`$ in $`R_*`$ is retained throughout. The choice of one integer level in Section 7 costs a factor of order $`L`$. Integrating estimates on successive bias intervals of width of order $`1/n`$ does not permit summing the corresponding point estimates without paying for that width. The conclusion (5) uses the fixed-level bound. The joint event in Theorem 3 may be rare.

This is a written research result without formal verification or external refereeing. The references in Section 1 explain the earlier bounds, and the unrestricted order question remains open.
