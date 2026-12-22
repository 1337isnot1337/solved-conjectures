# A superpolynomial lower bound for locally Ramsey graphs

Cinna Davis with OpenAI Codex, 11 December 2026. Written proof, with [review notes](REVIEW.md). Lean [verifies the theorem](../../lean/Conjectures/LocRamLower.lean) by a different argument.

Let $`r=\lceil\log_2 n\rceil`$. Color the pairs of an $`n`$-element set red and blue. A set is locally Ramsey at order $`r`$ if it contains a red clique of order $`r`$ and a blue clique of order $`r`$. Let $`m(n)`$ be the least $`m`$ for which there is a coloring in which **every** set of size $`m`$ has this property. All unmarked logarithms below are natural.

**Theorem.** For all sufficiently large $`n`$,

```math
\log m(n)\ge
\frac{(\log r)^{3/2}}{32\sqrt{\log\log r}}.
```

In particular $`m(n)`$ grows faster than every fixed power of $`\log n`$. This answers the question in the [concluding remarks of Alon, Bucić and Sudakov](https://arxiv.org/pdf/2004.04718#page=10) and the [power-100 question of Alon and Sudakov](https://arxiv.org/pdf/0706.4099#page=7). [Balogh, Bucić, Luo and Methuku](https://github.com/methuku-git-hub/locally-ramsey-lean) already answered the cubic question of [Erdős 805](https://www.erdosproblems.com/805) by proving a lower bound with exponent $`7/2`$ up to logarithmic factors.

We use a tree to sample vertices from the given coloring. At an internal node, a random observation changes the sampling distributions in two child branches. The two changes have the correct means, so each branch separately retains its prescribed marginal. A minimax lemma lets us assign a color to the pair of branches. An entropy argument then bounds the chance that a transversal of the branches is a clique with many pair assignments against it. The order in which information is exposed is important to this argument. Finally we prune the tree to get a large set missing a clique of one color.

## 1. A two-distribution lemma

Take any two probability measures $`P,Q`$ on finite sets $`X,Y`$. Work on their positive supports. Color every pair in $`X\times Y`$ red or blue. The sets may be copies of the same set. In the application we assign any color to the diagonal.

For nonnegative functions $`f,g`$ on the respective spaces write

```math
C_c(f,g)=\sum_{x,y}P(x)Q(y) f(x)g(y)\mathbf1_{\{\mathrm{color}(x,y)=c\}} .
```

A density on a probability space will mean a nonnegative function of integral one. Fix a real $`T\ge2`$. A **test** is a pair of densities $`p,q`$ relative to $`P,Q`$, each bounded by $`T`$. A **signal** is a finite random choice $`z`$ with law $`\lambda`$ of two densities $`a_z,b_z`$, each bounded by $`10T`$, such that

```math
\mathbb E_z a_z(x)=1,\qquad \mathbb E_z b_z(y)=1
```

at every point. Thus $`a_zP,b_zQ`$ are probability measures with means $`P,Q`$. Given a signal and a test, set $`A_z=\int a_zp\,dP`$ and $`B_z=\int b_zq\,dQ`$.

**Lemma 1.** There is a color $`c`$ and a signal such that for every test,

```math
\mathbb E_z\left[ |A_z-1|+|B_z-1|+
                 \min\{1,C_c(a_zp,b_zq)\}\right]\ \ge\ 1/100 .
```

Thus an attempt to avoid the assigned color has to change the probabilities of observing some signal values, or put appreciable mass on pairs of that color. The two endpoints may have completely different underlying measures.

**Proof.** Call the left side the score. Suppose the assertion fails for both colors. For each color $`c`$ there is then a finite law $`\beta_c`$ of tests such that **every** signal has mean score at most $`1/50`$ against that law. To see this, approximate the compact set of tests by a finite net with score error at most $`1/100`$ uniformly for all signals. Such a net exists by continuity on the product of the test space with the compact space of pairs of densities bounded by $`10T`$, followed by averaging. The vectors of scores on this net form a convex set since finite mixtures of signals are signals. It misses the open orthant in which every coordinate exceeds $`1/50`$. A separating linear functional has nonnegative coefficients, since the orthant is unbounded in every positive coordinate direction. Normalizing their sum to one gives the required law.

Write $`\epsilon=1/50`$. For either law let $`\bar p,\bar q`$ be the mean densities. For every $`S\subset X`$ the signal using $`a_\pm=1\pm(\mathbf1_S-P(S))`$ with equal probability, and $`b_\pm=1`$, has first score term $`|\int_S p\,dP-P(S)|`$. Therefore the total variation distance of $`\bar pP`$ from $`P`$ is at most $`\epsilon`$. The corresponding conclusion holds on $`Y`$.

For each law separately put

```math
p^*=\frac{p}{\max(1,\bar p)},\qquad
\overline{p^*}=\min(1,\bar p).
```

The mean of the trimmed functions lies between zero and one and has integral at least $`1-\epsilon`$. Use the analogous trimming on $`Y`$. We can turn the law of tests into a signal on the same outcomes. With $`\theta=7/8`$ set

```math
a_p=\theta p^*+
\left(1-\theta\int p^*\,dP\right)
\frac{1-\theta\overline{p^*}}{1-\theta\int\overline{p^*}\,dP}.
```

Define $`b_q`$ identically on the second space. Each is a density with pointwise mean one. The denominator is at least $`1/8`$, so each is bounded by $`T+8\le10T`$. In particular $`a_p\ge\theta p^*`$ and $`b_q\ge\theta q^*`$.

Draw two independent tests $`(p_1,q_1),(p_2,q_2)`$ from the red and blue laws, respectively. Let

```math
A=\int p_1^*p_2^*\,dP,\qquad B=\int q_1^*q_2^*\,dQ .
```

By independence $`\mathbb E A\ge1-2\epsilon`$, using $`uv\ge u+v-1`$ for $`u,v\in[0,1]`$. Also $`\theta A\le\int a_{p_2}p_1\,dP`$. Applying the first score term to the red test and the signal obtained from the blue law gives $`\mathbb E(\theta A-1)_+\le\epsilon`$. Since $`\theta(A-1)_+\le(\theta A-1)_++1-\theta`$, we have

```math
\mathbb E(1-A)_+\le2\epsilon+\frac{\epsilon+1-\theta}{\theta},
```

and the same for $`B`$. Hence

```math
\mathbb E\min(1,AB)
\ge1-2\left(2\epsilon+\frac{\epsilon+1-\theta}{\theta}\right)>1/2 .
```

Now apply the color term of the red score with the signal from the blue law, and the blue score with the signal from the red law. The two integrals before clipping dominate $`\theta^2 C_c(p_1^*p_2^*,q_1^*q_2^*)`$ in the respective colors. The sum of the two clipped quantities is at least $`\theta^2\min(1,AB)`$ since the colors partition $`X\times Y`$. Its expectation is at most $`2\epsilon`$, a contradiction. This proves Lemma 1.

## 2. The cost of one avoided color

All probability spaces used below are finite. Write $`D(P'\Vert P)`$ for relative entropy with natural logarithms, $`\sum_x P'(x)\log(P'(x)/P(x))`$. Terms of zero mass are omitted. All comparisons are absolutely continuous. We use the chain rule, obtained by splitting the log of a joint density ratio into its marginal and conditional terms. Its nonnegativity consequence gives data processing under projection. Mutual information $`I(X;Y)`$ is relative entropy against the product of the marginals. Conditional information includes the average over the conditioning variable. We use Pinsker's inequality in the form $`\lVert P'-P\rVert_1\le\sqrt{2D(P'\Vert P)}`$, with $`\ell^1`$ norm equal to twice total variation.

Consider the signal in Lemma 1. Its two reversed conditional laws are

```math
\lambda_x(z)=\lambda(z)a_z(x),\qquad
\lambda_y(z)=\lambda(z)b_z(y).
```

The mean-one conditions make these probability measures. Take any other joint law $`\mathbb Q`$ of $`X,Y,Z`$, using these letters also for the random variables, under which the pair $`(X,Y)`$ is never of the assigned color. Assume absolute continuity with respect to the law drawing the signal and then drawing the endpoints independently from the updated measures. Let its $`X,Y`$ marginal densities relative to $`P,Q`$, respectively, be $`p,q`$. Put

```math
\begin{aligned}
c_0 &= D(\mathbb Q_Z\Vert\lambda),
\\ d_X &= D(\mathbb Q_{X,Z}\Vert \mathbb Q_X\lambda_x),\qquad
d_Y = D(\mathbb Q_{Y,Z}\Vert \mathbb Q_Y\lambda_y),
\\ J &= I_{\mathbb Q}(X;Y\mid Z).
\end{aligned}
```

In the first divergence defining $`d_X`$, the reference law first draws $`x`$ from the new marginal and then uses $`\lambda_x`$. The convention for $`d_Y`$ is the same.

**Lemma 2.** Writing $`F_X=D(\mathbb Q_X\Vert P)`$ and $`F_Y=D(\mathbb Q_Y\Vert Q)`$, we have

```math
1/100\le12\sqrt{c_0+d_X+d_Y+J}
+\frac{6(F_X+F_Y+2)}{\log T}.
```

**Proof.** Choose densities $`p',q'`$ bounded by $`T`$ with

```math
\delta_X=\lVert p'-p\rVert_{L^1(P)}\le\frac{2(F_X+1)}{\log T}
```

and the corresponding bound for $`\delta_Y`$. Indeed, $`\{p>T\}`$ has $`P`$-mass at most $`1/T`$. Projecting relative entropy to this binary event gives $`F_X\ge \mathbb Q_X(p>T)\log T-\log 2`$. Clip at $`T`$ and distribute the removed mass on the unused capacity below $`T`$.

For each $`z`$, write $`P'_z,Q'_z`$ for the two conditional marginals under $`\mathbb Q`$ given $`Z=z`$, choosing arbitrary probability measures on null outcomes. Set

```math
e_X(z)=\lVert a_zp'P-P'_z\rVert_1,\qquad
e_Y(z)=\lVert b_zq'Q-Q'_z\rVert_1 .
```

Then

```math
\mathbb E_\lambda e_X\le\delta_X+\sqrt{2d_X}+\sqrt{2c_0}.
```

In fact the cost of replacing $`p'`$ by $`p`$ averages to $`\delta_X`$ by the mean-one condition. The remaining comparison is first to $`\mathbb Q_{X,Z}`$ and then to $`\lambda(z)P'_z`$, giving the two square roots. The same argument holds for $`Y`$.

In Lemma 1 with $`p',q'`$, the first two terms are at most $`e_X+e_Y`$. The clipped color term is at most the probability of that color under $`P'_z\otimes Q'_z`$ plus $`2(e_X+e_Y)`$. This is immediate if $`e_X+e_Y\ge1`$, and otherwise follows by subtracting the two product measures one factor at a time. Averaged under $`\mathbb Q_Z`$, this product probability is at most $`\sqrt{2J}`$ by avoidance, Pinsker and Cauchy–Schwarz. Changing to $`\lambda`$ costs at most $`\sqrt{2c_0}`$. Thus the score is bounded above by

```math
3(\delta_X+\delta_Y)+3\sqrt{2d_X}+3\sqrt{2d_Y}
+7\sqrt{2c_0}+\sqrt{2J}.
```

Cauchy–Schwarz and $`2(9+9+49+1)\le12^2`$ prove Lemma 2.

## 3. Many pairs, with no repeated information charge

Here is a sampling procedure at one node. There are $`b\ge2`$ children, numbered in order. Start them with arbitrary probability measures on the same finite vertex set. The coloring on ordered pairs is symmetric with the diagonal colored arbitrarily. Use $`T=\exp(b^4)`$.

Process the pairs $`(i,j)`$, $`i\lt j`$, **in lexicographic order**. Row $`i`$ consists of the pairs with first index $`i`$. For each pair apply Lemma 1 to the two current measures, choose the assigned color and the signal **before** drawing its outcome, and replace the measures by $`a_zP,b_zQ`$. No other measure changes. Choices of signals and colors can be fixed deterministically for each possible past. They use only earlier signal outcomes. The row for $`i=b`$ is empty.

After all signals, independently draw one vertex $`X_i`$ from each final measure. We shall only use the vertices at a fixed subset $`I`$ of the children. Each current measure is a martingale over the successive signals because each update has the correct mean.

**Lemma 3.** There is an absolute $`\gamma>0`$ such that for any color, fixed $`I`$ and real $`N\ge0`$, the probability that all the pairs of the drawn vertices on $`I`$ have that color while at least $`N`$ pairs of indices in $`I`$ were assigned the opposite color is at most

```math
\exp(1-\gamma N).
```

**Proof.** The event is denoted by $`E`$. Assume its probability is positive. Denote by $`\mathbb P`$ the original law and by $`\mathbb Q`$ the law conditioned on $`E`$. On the signals and the vertices in $`I`$, their relative entropy is

```math
\ell=D(\mathbb Q\Vert\mathbb P)=\log(1/\mathbb P(E)).
```

Reveal each signal in order. At the end of row $`i`$, reveal $`X_i`$ if $`i\in I`$. Under $`\mathbb P`$ this is the same joint law as drawing all vertices at the end. No later signal involves $`i`$ or uses its drawn vertex. In particular, given the history $`H`$ of reveals so far, each unrevealed $`X_j`$, $`j\in I`$, has under $`\mathbb P`$ the current measure $`P_j`$. This follows from the martingale property. Previously revealed vertices, conditional on the signals already seen, convey no information about the remaining signals. We call such an unrevealed index in $`I`$ active.

### Accounting for the changes in a marginal law

For each active index at a given history define

```math
F_j(H)=D(\mathbb Q_{X_j\mid H}\Vert P_j).
```

Its expectation is at most $`\ell`$, by projecting to $`(H,X_j)`$ and using the chain rule. Use as potential the sum over active indices of the expectations of these nonnegative quantities.

At a signal reveal, work conditionally at the history just before it. Its entropy cost is $`c_0=D(\mathbb Q_{Z\mid H}\Vert\lambda)`$. For an active endpoint $`j`$ let $`d_j`$ be the corresponding divergence in Lemma 2, using its current measure and the conditional law at this history. The expected change of its potential term, given this history, equals

```math
d_j-c_0.
```

Indeed under $`\mathbb P`$ the two orders of drawing the signal and this vertex give the same joint law, $`\lambda(z)a_z(x)P_j(x)`$ for the first endpoint, and analogously for the second. Under $`\mathbb Q`$, expanding the relative entropy of this pair first in vertex order and then in signal order gives $`F_j(H)+d_j=c_0+\mathbb E_{\mathbb Q}[F_j(H,Z)\mid H]`$.

For any other active index $`k`$ the expected change is the mutual information of $`X_k`$ with the signal given the history, since $`P_k`$ does not change. At a vertex reveal, the potential loses the term for the revealed vertex. This term is exactly the entropy cost of that reveal. Each other active index gains the mutual information of its vertex with the newly revealed vertex given the history.

Sum all changes with expectations under $`\mathbb Q`$. Let $`B`$ be the sum of the information gains just described for the active indices **other than** the endpoints of a signal or the vertex being revealed. Let $`D_*`$ be the sum of the expected $`d_j`$ over active endpoints of all signals. The potential starts nonnegative and ends at zero. At most two active endpoints pay the negative term $`-c_0`$ at any signal. The sum of expected signal costs and vertex reveal costs is $`\ell`$ by the chain rule. Hence

```math
D_*+B\le 2\ell .
```

### Where each conditional mutual information goes

For a pair $`i,j\in I`$, $`i\lt j`$, we need the mutual information $`J_{ij}`$ of $`X_i,X_j`$ conditional on the history **immediately after** its signal, including that signal. During the remainder of row $`i`$ no signal involves $`j`$. The vertex $`X_j`$ is still unrevealed. Its information gains on the remaining signals of this row and on the reveal of $`X_i`$ sum to the information it has about this entire sequence, conditional on the history immediately after the pair's signal. Since that sequence includes $`X_i`$, these gains sum to at least $`J_{ij}`$.

For fixed $`j`$, different $`i`$ charge different rows. For fixed row $`i`$, different $`j`$ charge different marginal terms. All the charged terms belong to $`B`$, giving

```math
\sum_{i\lt j,\ i,j\in I} J_{ij}\le B .
```

### Bounding the number of contrary assignments

Apply Lemma 2 conditionally before each signal with both endpoints in $`I`$, whenever its assignment is opposite to the color in $`E`$. The decision to assign that color is already known, and $`\mathbb Q`$ gives the assigned color probability zero. In this application $`J`$ depends on the history just before the signal. Its expectation is $`J_{ij}`$.

For $`S=c_0+d_i+d_j+J`$ use $`12\sqrt S\le1/200+7200 S`$. It follows that the indicator of a contrary assignment for this pair is bounded by

```math
1\,440\,000\, S+
\frac{1200(F_i(H)+F_j(H)+2)}{\log T}.
```

Here the right side also bounds the zero indicator on all other histories, defining the same information quantities without any avoidance assumption. Summing expectations, the $`S`$ terms before their coefficient total at most $`\ell+D_*+B\le3\ell`$. The remaining terms total at most $`1200 b^2(\ell+1)/\log T`$. Thus

```math
N\le 5\,000\,000(\ell+1).
```

This proves Lemma 3 with $`\gamma=1/5\,000\,000`$.

## 4. Sampling a tree of vertices

Let $`u=\log r`$ and $`v=\log u`$. All subsequent choices are for sufficiently large $`n`$. Take the integers

```math
\begin{aligned}
b&=\lfloor r^{1/8}\rfloor, &
k&=\left\lceil\exp(\sqrt{uv})\right\rceil, &
h&=\lceil u^3\rceil,
\\ d_R&=\left\lfloor\frac{u}{2\log(kh)}\right\rfloor, &
d_B&=\left\lfloor\frac{u}{2\log h}\right\rfloor, &
d&=d_R+d_B .
\end{aligned}
```

In particular $`2\le h\lt k\lt kh\lt b`$ and both depths tend to infinity. Use the complete rooted $`b`$-ary tree of depth $`d`$, with $`L=b^d`$ leaves, so $`\log L=O(u^2/v)`$.

Start the root with the uniform law on the $`n`$ vertices of any given coloring. At each internal node, start all its children with copies of the incoming measure and run Section 3. Pass the resulting measures down to the children. Use independent randomness in the subtrees given those measures. Draw a vertex at each leaf from its incoming law, independently conditional on all signals.

Two facts about this procedure will be used.

1. Given the signals at a node and its ancestors, any prescribed descendant leaf of a child has that child's current measure as its law, by successive averaging. Leaves in distinct child subtrees are then independent. Thus Lemma 3 applies at any node to any **fixed** transversal taking one prescribed leaf from each of any fixed list of distinct children.
2. Every leaf atom has probability at most $`(10T)^{(b-1)d}/n`$ conditional on all signals. At each level at most $`b-1`$ updates affect a given branch. Since $`\log T=b^4`$,

```math
2\log L+(b-1)d\log(10T)=O(u^2/v+b^5u/v)=o(\log n).
```

Consequently the probability of a duplicate vertex among the leaves is $`o(1)`$ by conditional independence and the union bound.

We also exclude the following two kinds of transversal at any node.

- A blue clique on $`kh`$ leaves with at least $`(kh)^2/(4k)`$ red assignments among its child pairs.
- A red clique on $`h`$ leaves all of whose child pairs were assigned blue.

For a fixed transversal of the relevant size $`s`$ either forbidden event has probability at most $`\exp(1-\gamma sh/4)`$ by Lemma 3, since $`\binom h2\ge h^2/4`$. There are at most $`L`$ internal nodes and at most $`L^s`$ choices at each. As $`\log L=o(h)`$, the sum of these probabilities tends to zero. Fix a realization with distinct leaf vertices and no forbidden transversal.

## 5. Pruning the realized tree

At every internal node the assignments on its children form a red-blue coloring of a complete graph of order $`b`$. Give the node one of two types.

- Use type R if every set of $`kh`$ children has at least $`(kh)^2/(4k)`$ red pairs. Keep all $`b`$ children available. A blue clique in the leaves below this node meets fewer than $`kh`$ child subtrees, by the first exclusion.
- Otherwise, in a witnessing set of $`s=kh`$ children the red graph has fewer than $`s^2/(4k)`$ edges. It has an independent set of size at least $`s^2/(s+2e)>s/(1+h/2)\ge k`$. The estimate follows by counting the vertices preceding all their neighbors in a random order and using Cauchy–Schwarz. Use type B and keep $`k`$ such children available, with all their pairs blue. A red clique meets fewer than $`h`$ of the available child subtrees, by the second exclusion.

At any node we may descend through a single child without counting a branching level. An R tree of height $`a`$ has only R branching levels, each using all $`b`$ available children, and every path branches exactly $`a`$ times before reaching a leaf. Single-child descents are allowed above or between branchings and below the last one. Define B trees using the $`k`$ available children at B nodes. Height zero is always possible.

Let $`a_R,a_B`$ be the maximum respective heights attainable below a given node, allowing the node itself to branch. Their sum is at least the remaining depth. This holds at a leaf. If the remaining depth is $`j>0`$, the two parent maxima dominate the corresponding maxima at each available child by single-child descent. If their sum were less than $`j`$, every available child would have the very same two maxima as the parent, by the induction bound $`j-1`$. Branching in the parent's type would then increase the corresponding height by one, a contradiction.

At the root there is therefore an R tree of height at least $`d_R`$ or a B tree of height at least $`d_B`$. Use exactly the stated height by continuing through one child when the desired number of branchings has occurred.

- In the R case there are $`b^{d_R}`$ leaves. A blue clique has at most $`(kh)^{d_R}\le\sqrt r`$ vertices by multiplication of the branching bounds.
- In the B case there are $`k^{d_B}`$ leaves. A red clique has at most $`h^{d_B}\le\sqrt r`$ vertices.

The leaf vertices are distinct. Finally,

```math
d_R\log b=(1/16+o(1))\frac{u^{3/2}}{\sqrt v},\qquad
d_B\log k=(1/6+o(1))\frac{u^{3/2}}{\sqrt v}.
```

Indeed $`\log b\sim u/8`$, $`\log k\sim\sqrt{uv}`$ and $`\log h\sim3v`$. The smaller of the two set sizes still has logarithm at least $`u^{3/2}/(32\sqrt v)`$. Since the starting coloring was arbitrary, the theorem follows.

The argument needs no input theorem on locally Ramsey graphs. In particular it works as well for a target $`r`$ proportional to $`\log n`$ with any fixed positive proportionality constant. The [upper bound](PROOF.md) leaves a gap between the powers $`3/2`$ and $`2`$ of $`\log r`$ in the logarithm of the threshold.
