# What weighted common-neighbor counts can force

For a simple graph, an $`n`$-set $`S`$ of vertices and a color $`c`$, let $`L(S,c)`$ count the vertices joined in color $`c`$ to every member of $`S`$. A monochromatic copy of $`K_{n,n}`$ exists exactly when some load is greater than $`n-1`$.

Call a host *fractionally forcing* if there is a fixed probability distribution on $`(S,c)`$ for which every edge coloring has weighted average load greater than $`n-1`$. Let $`F_n`$ be the fewest edges in such a host. This tests any proof by a single nonnegative weighted sum of the load inequalities. The weights must be fixed before seeing the coloring. Equivalently, by finite minimax, there is no random coloring in which all the individual expected loads are at most $`n-1`$.

We determine $`F_n`$ to within the cost of one column. The lower bound below applies only to this sufficient criterion for forcing. It does not give a lower bound for the unrestricted size Ramsey number.

## The formula

Use $`\binom ab=0`$ for nonnegative $`a<b`$. Let $`P(k)`$ be the probability that $`n`$ specified edges all receive red in a uniformly random balanced split of $`k`$ edges, with a fair swap of colors. Put $`P(k)=0`$ for $`k<n`$. Thus for $`k\ge n`$,

```math
P(k)=\frac{\binom{\lfloor k/2\rfloor}{n}+\binom{\lceil k/2\rceil}{n}}{2\binom{k}{n}}.
```

Let $`q`$ maximize $`P(k)/k`$ over positive integers. For large $`n`$ the maximizer is unique and odd. Set $`d=(q-1)/2`$, $`p=P(q)`$, $`\rho=p/q`$, $`T=(n-1)/\rho`$, and

```math
p_* = P(q-1)\left(1+
\mathbf{1}_{d\ \mathrm{odd}}\frac{n(n-1)}{2qd(d-n+1)}\right),
\qquad
D=T-q(q-n)\frac{p_*}{p}+\binom q2.
```

For all sufficiently large $`n`$ we have

```math
D-o(1)\le F_n\le D+q.
```

In particular $`F_n=T-q^2/2+O(n^3)`$ and $`F_n\sim(e/2)n^3 2^n`$. Also every fractionally forcing graph with at most $`T`$ edges has a set of $`q`$ vertices joined to all but polynomially many of its nonisolated outside vertices. Only polynomially many edges are outside this complete bipartite subgraph.

The leading constant for the usual upper bound is classical. See Conlon, Fox and Wigderson, Proposition 2.1 and the following remark, https://arxiv.org/pdf/2111.05420#page=4. Pikhurko uses a fractional formulation and complete bipartite optimization for a fixed smaller side in Theorems 6 and 10 of https://arxiv.org/abs/math/0101197. Here both sides grow. We analyze a specific load criterion on arbitrary finite hosts, including the saving from edges within the small side.

## Optimizing a column

Averaging a balanced split after deleting one random edge gives $`P(2j-1)=P(2j)`$ for $`2j-1\ge n`$. In particular $`P(k)\le 2^{-n}`$, by sampling without replacement from the even case. For odd $`k\ge 2n-1`$, set $`z=k+2`$. Direct cancellation gives

```math
\frac{P(k+2)/(k+2)}{P(k)/k}-1
=\frac{-2z^2+(n^2+3n-2)z-2n(n-1)}{(z+1-2n)z^2}.
```

The larger root lies strictly between $`(n^2+3n-6)/2`$ and that integer plus one for large $`n`$, by substitution. The smaller root is below $`2n-1`$. Thus $`q`$ is the largest odd integer below the larger root. Adjacent odd ratios at the maximum differ from one by at least a constant times $`n^{-6}`$, since the numerator is a nonzero integer. Even indices lose a factor $`(k-1)/k`$ relative to the preceding odd index whenever the value is positive. By unimodality along odd indices, for an absolute $`c>0`$,

```math
P(k)\le (1-cn^{-6})\rho k\quad(k\ne q).
```

We have $`q=n^2/2+O(n)`$. Expanding the product for $`P(q+1)`$ gives $`\log(2^n p)=-n(n-1)/(2(q+1))+O(n^3/q^2)=-1+O(1/n)`$.

## The split host

On a clique of order $`q`$, the minimum probability that a uniform center, a uniform leaf set and an independent uniform color yield a star of that color is $`p_*`$. Indeed a red degree $`j`$ contributes $`(\binom jn+\binom{2d-j}n)/(2\binom{2d}n)`$. This is minimized at $`d`$ by discrete convexity. If $`d`$ is odd at least one degree must differ, and moving one degree by one gives the displayed correction by Pascal's identity.

These minima are attainable. For even $`d`$ take cyclic distances one through $`d/2`$ in red. For odd $`d`$ use distances one through $`(d-1)/2`$ and add a matching covering all but one vertex from the cycle of step $`d`$ modulo $`2d+1`$. This also supplies a random coloring, by permuting vertices and swapping colors, with probability $`p_*`$ for every specified star.

Join an independent set of size $`b`$ to this clique. Average uniformly over both colors and all $`n`$-sets inside the clique. Each outside center contributes at least $`p`$ by convexity, and the clique contributes at least $`(q-n)p_*`$. The least integer $`b`$ with $`bp+(q-n)p_*>n-1`$ gives at most $`D+q`$ edges.

## Locating the small side

For the converse assume a fractionally forcing host with $`m\le T`$ edges. Larger hosts already satisfy the lower bound. Put $`L=n-1`$, let $`H`$ consist of vertices of degree greater than $`L2^n/8`$, and let $`h=|H|=O(n^2)`$. Call the remaining vertices outside. For each outside vertex $`x`$ write $`N_x=N(x)\cap H`$ and $`k_x=|N_x|`$. Symmetrize the forcing weights in the two colors.

In the first random coloring split each outside star into $`H`$ independently and as evenly as possible, with a fair swap. Color edges within the two parts independently and fairly. Any load whose leaf set meets the outside has expectation at most $`L/8`$. There are at most $`L2^n/8`$ possible centers, and at each center the probability is at most $`2^{-n}`$ by the balanced split bound for the relevant number of edges and independence of the remaining edges.

Hence the weights give positive mass to leaf sets inside $`H`$. Condition on them and denote the resulting distribution on sets by $`\nu`$. Under every random coloring used below the loads meeting the outside have expectation at most $`L`$, so the conditional weighted average must still exceed $`L`$. In the first coloring this gives

```math
L < h2^{-n}+\sum_{x\ \mathrm{outside}}P(k_x)\nu(S\subseteq N_x)
\le h2^{-n}+\rho m\le h2^{-n}+L .
```

The total loss from all inequalities after the first is less than $`h2^{-n}`$. Thus there are $`O(n^4)`$ edges internal to the two parts and only $`O(n^{10})`$ edges across the cut at columns of degree different from $`q`$, by the gap in the column estimate. Here and below, an error denoted $`E`$ has absolute value bounded by $`n^C2^{-n}`$ for an absolute constant $`C`$ that can vary.

The total contribution from degree $`q`$ columns is at least $`L-E`$. By averaging there is one neighborhood $`X`$ of size $`q`$ with $`\nu(S\not\subseteq X)\le E`$. In a second coloring, at each degree $`q`$ column independently balance the edges into $`X`$ and the other edges into $`H`$ separately. All other choices are as before. The same outside load bound holds by independence between groups. On $`S\subseteq X`$ each such column contributes at most $`\rho |N_x\cap X|`$. The exceptional sets cost at most $`E`$ in total, since each contribution is at most $`2^{-n}`$ and there are $`O(n2^n)`$ full columns. Comparing again with $`L=\rho T`$ gives

```math
\sum_{k_x=q}|N_x\setminus X|\le E/\rho=n^{O(1)}.
```

Every vertex of $`H\setminus X`$ would now have polynomial degree. Consequently $`H=X`$. Except for polynomially many edges, the host consists of full columns on this one set.

## The first two marginals

On all full columns use the same law of a balanced split conditioned on one of the following events, sampling independently between columns and swapping colors fairly. Require a particular vertex to be in the larger or the smaller part, or two particular vertices to be together or apart. Keep all other edges fair and independent. Each event has probability at least $`1/4`$, so loads meeting the outside have expectation at most $`L/2`$. The polynomially many exceptional edges contribute at most $`E`$ to the conditional average over $`S\subseteq H`$. Since the number of full columns is at most $`L/p`$, the conditional average per full column divided by $`p`$ is at least $`1-E`$. Averaging over complementary events with their original probabilities gives exactly one for that ratio, so each is $`1+E`$.

For a vertex $`y`$ conditioned to lie in the larger part, this ratio for a fixed $`S`$ containing $`y`$ equals $`q/(q+1-n)`$, by counting the other $`n-1`$ leaves. For sets missing $`y`$ the ratio is constant, and under uniform $`S`$ the two cases average to one. Their difference is at least a constant times $`1/n`$. It follows that

```math
\nu(y\in S)=n/q+E.
```

Condition next on $`y,z`$ being apart. The ratio is zero when both are in $`S`$. When exactly one or neither belongs to $`S`$, the ratios are $`1+O(1/n)`$. Indeed, conditioning on a monochromatic $`S`$ leaves the two remaining part sizes within $`n+1`$ of each other, and the chance of separation for those two cases is $`1/2+O(n/q)`$ by sampling the unassigned vertices. The unconditional separation chance is $`1/2+O(1/q)`$. Writing the three ratios as $`a+b|S\cap\{y,z\}|+c\mathbf{1}_{\{y,z\}\subseteq S}`$ gives $`c=-1+O(1/n)`$. Comparing with uniform sets and using the first marginals proves

```math
\nu(y,z\in S)=\frac{n(n-1)}{q(q-1)}+E\qquad(y\ne z).
```

## Internal edges

Use the random clique coloring above restricted to edges within $`H`$. Balance the outside columns as in the first coloring. For any $`j\le n`$ specified edges at a clique center the probability of one prescribed color is at most $`2\cdot 2^{-j}`$, by sampling from at most $`d+1`$ of $`2d`$ neighbors without replacement. The edges to different outside leaves are independent of these and each other. Thus the outside load test still holds.

Write $`a=p_*/p=1+O(1/n^2)`$ since $`P(q-1)/p=1-n(n-1)/((q+1-n)(q-n))`$. A vertex of $`H`$ of internal degree $`q-r`$ has $`r\ge 1`$ forbidden leaves, counting itself. Let $`u`$ be the probability under $`\nu`$ of avoiding these leaves. Its internal contribution less the charge for half its degree, in units of $`\rho`$, is

```math
qa u-(q-r)/2\le (q-n)a-(q-1)/2+E.
```

For $`r=1`$ this follows from the first marginal. For $`r=2`$ the probability to hit the forbidden set is at least $`(2n-O(1))/q`$ by the pair estimate. For $`3\le r\le 3n`$ use three forbidden leaves and inclusion-exclusion to obtain at least $`(3n-O(1))/q`$. In both cases the additional loss exceeds $`(r-1)/2`$ in the displayed units for large $`n`$. For $`r>3n`$ use $`u\le(q-r)/q+E`$, obtained by averaging the fraction of the $`n`$ leaves in the neighborhood. This gives the inequality since $`r(a-1/2)>na-1/2`$.

Sum over the $`q`$ centers. Each outside column contributes at most $`\rho k_x`$. Each internal edge has been charged once, so

```math
L<\rho\left(m+q(q-n)a-\binom q2+E\right).
```

This proves the claimed lower bound.

OpenAI Codex developed this calculation for Cinna Davis in the Erdős 560 investigation at https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-8076641280. A second Codex agent independently checked the split probabilities, the two marginal identities and the internal edge charges. This is an internal review of a written argument without Lean verification. If you use it, please cite https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-560-size-ramsey/STARS.md and https://itsdavis.com/.
