# A fractional majority bound from pairs, triples and the acyclic remainder

A set $S$ of vertices of a finite loopless digraph is **majority-stable** if each $v\in S$ has at most half of its out-neighbors in $S$. We use the original outdegrees, allow opposite arcs and exclude repeated arcs. A fractional majority coloring assigns nonnegative masses to majority-stable sets, covering each vertex to total mass at least one. Write $`\chi^*_{\rm maj}`$ for the minimum sum of the masses.

**Theorem.** Every such digraph $D$ satisfies

```math
\chi^*_{\rm maj}(D)\le \frac{15324957719}{4361333625}\lt 3.514.
```

If $D$ has a directed cycle factor, meaning vertex-disjoint directed cycles covering all vertices, then

```math
\chi^*_{\rm maj}(D)\le \frac{4100625}{1244386}\lt 3.296.
```

For any nonnegative vertex weights, a cover of cost $K$ guarantees a majority-stable set of at least $1/K$ of the total weight, by averaging. Integral three-colorability would imply $`\chi^*_{\rm maj}\le 3`$. The converse is not used. The bounds here leave both [the integral question](https://arxiv.org/pdf/1608.03040v1#page=1) and the fractional questions of $3$ and $8/3$ in [Ben-Ameur and Maddaloni, §7](https://arxiv.org/pdf/2610.11997v1#page=19) open.

## Strategy and prior work

[Anastos, Lamaison, Steiner and Szabó](https://arxiv.org/abs/1911.01954) used random selection and deletion. [Ben-Ameur and Maddaloni, Theorems 1 and 2](https://arxiv.org/pdf/2610.11997v1) obtained $523/140$ in general and $19683/5740$ with a cycle factor. We use their cycle packing, exclusive pairs, comparison of strict upper tails, and correction on an acyclic remainder. We make two changes.

* On odd cycles, replace the unmatched vertex and one pair with a triple. This gives every cycle vertex the same lower bound on its average protection as an alternating matching on an even cycle.
* Process the acyclic remainder in reverse topological order. A vertex that was sampled but declined can give its predecessors an extra chance to survive. We quantify this gain on one part of the remainder. The other part is itself majority-stable and can be covered more cheaply.

If a random majority-stable set contains every vertex with probability at least $c$, we can give each set its probability divided by $c$ as mass. The cycle-factor case will follow this way. In general we will add some mass before scaling.

## Sampling

Choose a maximal family of vertex-disjoint directed cycles, taking a factor if available. Write $C$ for their union and $R$ for the remaining vertices. The induced digraph on $R$ is acyclic. Let $b=19/45$.

Split each even cycle into consecutive pairs, each directed triangle into a triple, and each longer odd cycle into one consecutive triple and consecutive pairs. Choose the starting point uniformly and independently on each cycle. Each vertex in $R$ forms a singleton block.

Given the decomposition, sample a set $X$ independently between blocks. Select a singleton with probability $b$. From a pair select either endpoint with probability $b$ each, otherwise neither. From a triple select one or two vertices. Let $w_{ij}$ denote the probability of choosing exactly the pair $i,j$.

| Triple | Pair | $w_{ij}$ |
| --- | --- | --- |
| Directed triangle | Each pair | $b-1/3$ |
| Three consecutive vertices on a longer cycle | Each consecutive pair | $b^2/4$ |
| Same | Two endpoints | $3b-1-b^2/2$ |

Give the single-vertex outcome $i$ probability $b-\sum_{j\ne i}w_{ij}$. In each triple the three pair masses sum to $3b-1$, so all masses sum to one and each vertex has marginal $b$. In units of $1/8100$ the three rows give $720,361,1438$, respectively, while $b^2=1444/8100$. Thus $0\le w_{ij}\le b^2$ and the singleton masses are nonnegative.

Call a vertex a **preliminary survivor** if it is in $X$ and at most half of its out-neighbors are in $X$. It stays safe in every subset of $X$ containing it.

## Comparing strict upper tails

**Lemma.** Given the decomposition, for any fixed $n$ vertices and integer $t\gt n/2$, the chance that at least $t$ are in $X$ is at most $\Pr(\mathrm{Bin}(n,b)\ge t)$.

An intersection of size one contributes a Bernoulli trial of parameter $b$. For two vertices from a triple, the count has mean $2b$ and probability $w_{ij}$ of two. It is a mixture of two independent trials and an exclusive pair, with weight $w_{ij}/b^2$ on the independent trials. A whole triple contributes $`1+\mathop{\mathrm{Bernoulli}}(3b-1)`$.

First replace whole triples, one at a time, by an exclusive pair and an independent singleton. The probabilities of counts zero and two each increase by $\delta=(1-2b)(1-b)$, while that of one decreases by $2\delta$. Next replace each exclusive pair by two independent trials, with the same change for $\delta=b^2$. In either replacement, if $W$ is the contribution from the other blocks, the change in the upper tail is

```math
\delta\bigl(\Pr(W=t-2)-\Pr(W=t-1)\bigr).
```

To see that it is nonnegative, let $\ell=2$ or $3$ be the number of positions being replaced. Condition on the pair mixture types and all exclusive-pair outcomes in $W$. Count each remaining whole triple as a deterministic one on two positions and a Bernoulli trial on the third. Then $W=i+J$, where $m$ two-position contributions give $i\le m$, and $J$ is the sum of $s=n-\ell-2m$ independent trials of parameters at most $b$ (including $3b-1\le b$). We have $j=t-1-i\gt s/2$. Changing any one success in a pattern of $j$ successes into a failure can only increase that pattern's probability. Summing over the changes gives

```math
j\Pr(J=j)\le(s-j+1)\Pr(J=j-1)
```

when $1\le j\le s$. Since $j\ge s-j+1$, this suffices. If $j\gt s$ the upper mass is zero. Averaging proves each replacement valid and hence the lemma.

We will also use this two-position calculation for an exclusive pair with unequal marginals $p_1,p_2\le b$. Replacing it by independent trials of those parameters uses $\delta=p_1p_2$. The same argument applies even when $W$ still includes whole triples. This is a comparison at the specified strict threshold.

## Preliminary survival on the cycles

For $d\ge 1$ put $k=\lfloor d/2\rfloor$ and

```math
L_d(q)=b\bigl[(1-q)\Pr(\mathrm{Bin}(d,b)\le k)
                  +q\Pr(\mathrm{Bin}(d-1,b)\le k)\bigr].
```

A vertex in $R$ of outdegree $d$ survives preliminarily with probability at least $L_d(0)$ by independence and the lemma. A sink survives with probability $b$.

For $v\in C$, fix the decomposition and condition on $v\in X$. At most one other member of its block is selected. An out-neighbor in the same block has conditional marginal zero for a pair and $w_{vj}/b\le b$ for a triple. If there are two such out-neighbors, apply the unequal-pair calculation to replace their exclusive count by independent trials. This cannot decrease the probability of failure. All other blocks are independent of the conditioning.

Raise each resulting internal trial to probability $b$, except for the cycle successor if it is internal. Write the successor's conditional probability as $(1-Q)b$, realized by suppressing an independent $b$-trial with probability $Q$. Take $Q=0$ when the successor is outside the block. If there is suppression the threshold $k+1$ is still strictly above half of $d-1$. Applying the lemma with the remaining singleton trials in each case gives a preliminary survival probability, including selection, of at least $L_d(Q)$.

Each decomposition gives $v$ marginal $b$, so conditioning on selection does not bias rotations. On an even cycle of length at least four, half of its positions have $Q=1$. On a digon both do. On a triangle $Q=1-(b-1/3)/b^2\ge 1/2$. On longer odd cycles, each pair contributes one to the sum of $Q$ and the triple contributes $3/4+3/4+0=3/2$. Thus the mean of $Q$ is at least $1/2$ for every cycle vertex. Since $L_d$ is affine and nondecreasing, $L_d(1/2)$ is a lower bound.

### Minimizing over degrees

For $m\ge1$, adjoining a trial and raising the cutoff by one gives $L_{2m}(q)\ge L_{2m-1}(q)$. Put $r=b(1-b)$. Separating the last trial gives

```math
L_{2j+1}(q)=b\Pr(\mathrm{Bin}(2j+1,b)\le j)
             +q b^2\binom{2j}{j}r^j.
```

When adjoining two trials to the binomial term, only counts $j$ and $j+1$ can change the outcome. Subtracting consecutive odd terms gives

```math
L_{2j+3}(q)-L_{2j+1}(q)
=\frac{b^2\binom{2j}{j}r^j}{j+1}
\left[(1-b)(1-2b)(2j+1)+q\bigl(2r(2j+1)-(j+1)\bigr)\right].
```

The bracket is affine in $j$. For $q=1/2$ it increases from a negative value at zero to a positive value at one. For $q=0$ it is positive throughout. Thus the preliminary lower bounds are

```math
c=L_3(1/2)=\frac{1244386}{4100625}\quad\text{on }C,
\qquad
a=L_3(0)=\frac{1066052}{4100625}\quad\text{on }R\text{ except at outdegree one}.
```

Here $L_2(0)=b(1-b^2)\gt a$ handles degree two. If $R$ is empty, the preliminary survivors already give a cover of cost $1/c$, proving the cycle-factor assertion.

## Using the acyclic remainder

Partition $R$ into $A$, the vertices with at most half their original out-neighbors in $R$, and $H=R\setminus A$. The set $A$ is majority-stable. Let $T$ consist of the outdegree-one vertices of $A$. Each points to a vertex of $C$.

We construct a random majority-stable subset of $X$. A reservation is a tentative inclusion. Only reservations in $T$ can be canceled. The order of exposure matters.

1. Expose $X$ on $C$. Process $R$ in reverse topological order, revealing each singleton only when reached. For $x\in R\setminus T$, propose $x$ if it is selected and at most half its out-neighbors are present, counting raw selections on $C$ and reservations already made on $R$. If its proposal has unconditional probability $p_x\gt0$, accept it with an independent coin of probability $\min(1,c/p_x)$. This makes the reservation probability $\min(c,p_x)$. If $p_x=0$ make no reservation.
2. At the turn of $x\in T$ with successor $y$, reserve $x$ if $x\in X$ and $y\notin X$. When both are in $X$, reserve $x$ with independent probability $\alpha=(c-r)/b^2=676/2025$. This gives reservation probability $r+\alpha b^2=c$.
3. Once all reservations have been made, keep preliminary survivors on $C$ using fixed independent thinning coins giving each marginal $c$. This test uses **all raw selections** in $X$ and ignores reservations. Cancel any reservation in $T$ whose successor was kept.

The coin probabilities in step 1 are constants defined inductively by averaging over all earlier randomness, including the cycle choices. They do not depend on the realized history. This is an existence proof, with no efficiency claim for computing those constants.

The result is majority-stable. A kept cycle vertex was safe in $X$. Every retained vertex outside $C\cup T$ saw a superset of its final selected out-neighbors when proposed. A retained vertex in $T$ has its successor absent.

On $A\setminus T$ the proposal probability is at least $a$, since every preliminary survivor is proposed. For $x\in T$, conditioning on $x\in X$ gives its successor $y$ probability at most $c$ of being kept. Indeed the raw singleton choice for $x$ is independent of the other raw choices and the thinning coin for $y$. Holding those fixed, selecting $x$ can only hurt the preliminary survival of $y$. As the reservation coin at $x$ is also independent of that test, its final marginal is at least

```math
r+\alpha b(b-c)\ge a.
```

### An extra chance on H

Let $x\in H$ have outdegree $2j+1$. At least $j+1$ out-neighbors are in $R$. List all out-neighbors in exposure order, with $C$ first. The middle vertex $y$ and the last $j$ vertices are in $R$. All are processed before $x$.

With probability at least $b-c$, vertex $y$ is selected but unreserved. This event and the number $k$ of raw selections among the first $j$ neighbors are determined at the turn of $y$. The final $j$ raw choices on this list are still independent Bernoulli trials of parameter $b$, as is the choice at $x$. The chance of exactly $j-k$ selections among those $j$ is at least $b^j$, since even a single pattern has probability at least $b^j$. On that event there are exactly $j+1$ raw selections on the list, including the unreserved $y$. Thus if selected, $x$ is proposed despite failing the raw test. The two disjoint ways to qualify give proposal probability at least

```math
L_{2j+1}(0)+b^{j+1}(b-c).
```

This includes $j=0$, when the unique successor is in $R$. For outdegree $2j+2$ discard any one neighbor from the analysis. At least $j+1$ of the remaining $2j+1$ are in $R$. Passing the stricter cutoff $j$ on this shorter list suffices for the original cutoff $j+1$. Apply both disjoint events above to this list, including the raw comparison on the shorter list.

For $j=0,1,2,3$ direct substitution shows that this expression is at least

```math
h=L_5(0)+b^3(b-c)=\frac{104865912431}{373669453125}.
```

For $j\ge4$, already $L_9(0)\ge h$ and the odd terms increase. We have $a\lt h\lt c$, so thinning preserves the lower bounds $a$ on $A$ and $h$ on $H$.

## Completing the cover

Two-color $R$ in reverse topological order, using the less frequent color among already colored out-neighbors, with ties arbitrary. Both classes are majority-stable even in the whole digraph, as their same-color count is at most half the outdegree within $R$. Add mass $c-h$ to each class and mass $h-a$ to $A$. Every vertex has now received mass at least $c$. Scaling by $1/c$ gives total cost

```math
\frac{1+2(c-h)+(h-a)}{c}
=\frac{1+2c-a-h}{c}
=\frac{15324957719}{4361333625}.
```

See [check_fractional.py](check_fractional.py) for the exact inequalities and finite tests, and the [research and review record](README.md#follow-up-on-issue-1762) for scope and credit.
