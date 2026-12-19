# A fractional majority bound from pairs, triples and the acyclic remainder

A set $S$ of vertices of a finite loopless digraph is **majority-stable** if each $v\in S$ has at most half of its out-neighbors in $S$. We use the original outdegrees, allow opposite arcs and exclude repeated arcs. A fractional majority coloring assigns nonnegative masses to majority-stable sets, covering each vertex to total mass at least one. Write $`\chi^*_{\rm maj}`$ for the minimum sum of the masses.

**Theorem.** Every such digraph $D$ satisfies

```math
\chi^*_{\rm maj}(D)\le \frac{34674885}{9955088}\lt 3.484.
```

If $D$ is a tournament or has a directed cycle factor, meaning vertex-disjoint directed cycles covering all vertices, then

```math
\chi^*_{\rm maj}(D)\le \frac{4100625}{1244386}\lt 3.296.
```

The later [integral tournament theorem](TOURNAMENT.md) improves the tournament bound to $3$ by taking its three color classes with unit mass. This is sharp for the directed triangle, where every majority-stable set has at most one vertex. The fractional argument below still applies to digraphs with a directed cycle factor.

For any nonnegative vertex weights, a cover of cost $K$ guarantees a majority-stable set of at least $1/K$ of the total weight, by averaging. Integral three-colorability would imply $`\chi^*_{\rm maj}\le 3`$. The converse is not used. The bounds here leave both [the integral question](https://arxiv.org/pdf/1608.03040v1#page=1) and the fractional questions of $3$ and $8/3$ in [Ben-Ameur and Maddaloni, §7](https://arxiv.org/pdf/2610.11997v1#page=19) open.

## Strategy and prior work

[Anastos, Lamaison, Steiner and Szabó](https://arxiv.org/abs/1911.01954) used random selection and deletion. [Ben-Ameur and Maddaloni, Theorems 1 and 2](https://arxiv.org/pdf/2610.11997v1) obtained $523/140$ in general and $19683/5740$ with a cycle factor. We use their cycle packing, exclusive pairs, comparison of strict upper tails, and correction on an acyclic remainder. We make two changes.

* On odd cycles, replace the unmatched vertex and one pair with a triple. This gives every cycle vertex the same lower bound on its average protection as an alternating matching on an even cycle.
* Process the acyclic remainder in reverse topological order. A vertex that was sampled but declined can give its predecessors an extra chance to survive. We count disjoint gains at successive replacements, then use a separate random set to cover the remaining deficits.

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

### Counting each improvement on H

Consider $x\in H$ of odd outdegree $2j+1$. Order its successors as they are exposed, with the $t$ successors in $C$ first, so $t\le j$. For outdegree $2j+2$, first omit any one successor in $R$ and use the same notation for the list of length $2j+1$. Indeed, at least $j+2$ successors are then in $R$. Passing cutoff $j$ on this shorter list suffices for the actual cutoff $j+1$. Use the same omitted successor in the later correction.

Start with raw selections throughout this list. Replace the indicator of each $R$ successor in turn by its reservation indicator, in exposure order. These changes never increase the count. The chance that $x$ is selected and the initial count is at most $j$ is at least $L_{2j+1}(0)$. We add disjoint events in which a specific replacement is the first to lower the count to $j$.

Consider position $i$ with $t+1\le i\le j+1$, indexing from one. This successor is selected but unreserved with probability at least $b-c$. At its turn we know whether this happened and the count $z$ on the preceding positions after their replacements. Put $s=j+1-i$. The remaining $j+s$ raw indicators are still independent Bernoulli trials of parameter $b$, as is the choice at $x$.

We need exactly $j-z$ raw selections in the suffix. Since $0\le z\le i-1$, we have $s\le j-z\le j$. The binomial mass function on this interval is smallest at an endpoint by unimodality. The two endpoint counts have the same binomial coefficient and $b\le1/2$, so the smaller mass is at $j$. The conditional probability is therefore at least

```math
\binom{j+s}{j}b^j(1-b)^s.
```

On this event, when the current successor is selected but unreserved, the replacement lowers the count from $j+1$ to $j$. Multiplying also by the independent chance $b$ of selection at $x$ and summing gives a lower bound on the proposal probability,

```math
G(j,t)=L_{2j+1}(0)+b^{j+1}(b-c)
\sum_{s=0}^{j-t}\binom{j+s}{j}(1-b)^s.
```

After thinning, the shortfall from $c$ is at most $D(j,t)=\max(0,c-G(j,t))$. It vanishes for $j\ge7$ since $L_{15}(0)\ge c$ and the odd terms increase. Exact arithmetic for $0\le t\le j\le6$ leaves eleven positive deficits, all with $t=j$ or $t=j-1$. Their maximum is $D(2,2)$.

## A random correction on the remainder

Set

```math
\lambda=\frac{57}{1000},\qquad q=\frac{c-a}{\lambda},
\qquad p=\frac{D(2,2)}{\lambda}.
```

Construct a second random safe set contained in $R$. Include members of $A$ independently with probability $q$. Each is safe even if all of $R$ is included. Then process $H$ in reverse topological order. Skip vertices with zero deficit. At every other vertex use the preceding list of length $2j+1$. Call the vertex eligible if at most $j$ successors on the list have been included. All successor decisions on the list are already fixed.

We show that the probability of eligibility is at least $D(j,t)/\lambda$. We can then thin eligible vertices with independent coins to give exactly that marginal, as before. Inductively, every earlier member of $H$ has inclusion probability at most $p$.

Let $r'=2j+1-t$ be the number of $R$ successors on the list. All $C$ successors are absent.

* If $t=j$, failure of eligibility requires all $r'=j+1$ successors in $R$. This has probability $q^{r'}$ if they all lie in $A$, and at most $p$ if any is in $H$.
* If $t=j-1$, failure requires at least $r'-1$ of the $r'=j+2$ successors. When they are all in $A$, this probability is $q^{r'}+r'q^{r'-1}(1-q)$. With exactly one in $H$, either that one is included or all the others are. This gives the upper bound $p+q^{r'-1}$. With $m\ge2$ in $H$, at least $m-1$ of those have to be included. Markov's inequality gives the upper bound $mp/(m-1)\le2p$.

For each of the eleven cases, subtracting any applicable upper bound from one gives at least $D(j,t)/\lambda$. The [arithmetic checker](check_fractional.py) verifies all these inequalities. This proves the induction without assuming independence of the choices in $H$.

Every included vertex passes its actual cutoff. Adding mass $\lambda$ times this distribution to the first one supplies the missing $c-a$ on $A$ and every deficit on $H$. All vertices now have mass at least $c$. Scaling by $1/c$ gives cost

```math
\frac{1+\lambda}{c}=\frac{34674885}{9955088}\lt 3.484.
```

## All tournaments

We show that the cycle-factor bound $1/c$ holds for **every tournament**. [Ben-Ameur and Maddaloni, Theorem 10](https://arxiv.org/pdf/2610.11997v1) obtained $45927/13820\lt3.324$. We use their path matching when a suitable endpoint is available. Otherwise we treat the terminal component separately and use [the one-exception theorem](ONE.md) on the outside tournament.

A nonempty tournament has its strong components linearly ordered by dominance. Let $K$ be the last component and $s=|K|$. Every outside vertex beats all of $K$. Outdegrees in $K$ are internal.

Each nonsingleton strong tournament has a directed Hamilton cycle. Indeed take a longest directed cycle. An outside vertex with both a win and a loss on it could be inserted, so each outside vertex beats the entire cycle or loses to the entire cycle. If any are outside, strong connectivity gives an arc from a vertex losing to the entire cycle to one beating it, so both could be inserted. Cutting the cycles in the components and concatenating the paths, including singleton components, gives a Hamilton path ending at any prescribed vertex of $K$.

### A path or a large last component

If $K$ contains a vertex of even outdegree or of outdegree at least 15, end the path there. Choose a parity uniformly and take the edges of that parity along the path as exclusive pairs. Unmatched vertices are singletons. Each nonlast vertex has its path successor in its pair with probability $1/2$, so the strict-tail comparison gives preliminary survival at least $L_d(1/2)\ge c$. At the last vertex we have at least $L_d(0)$ for $d\ge1$, and $b$ for a sink. This suffices since $L_{15}(0)\ge c$, the odd terms at $q=0$ increase and $L_d(0)\ge c$ directly for $d=2,4,\ldots,14$.

If $s\ge15$, we can also sample on a Hamilton cycle of $K$ with the usual cycle blocks and take singleton blocks everywhere else. Outside outdegrees are at least $s$. Thus the preliminary survivors suffice at every vertex, with no correction.

### An even last component of order at least six

Sample on a Hamilton cycle in $K$ alone and let $U$ be its preliminary survivors. Every vertex of $K$ has marginal at least $c$. There are $s/2$ exclusive pairs, so $|U|\le s/2$. Equality requires selecting a vertex in every pair, hence

```math
\Pr(|U|=s/2)\le(2b)^{s/2}\le(38/45)^3\lt2/3.
```

Color the outside tournament by [the one-exception theorem](ONE.md). Join to $U$ one color class, giving each color probability $1/3$ overall. Without an exception choose uniformly. If there is an exception, choose its color only when $|U|\lt s/2$. If that event has probability $p$, choose the exceptional color conditionally with probability $1/(3p)$ on the event and zero otherwise, splitting the remaining probability equally between the other two colors. This is feasible since $p\gt1/3$.

Every included outside vertex gains $s-2|U|$ in outdegree minus twice its same-color wins. This is nonnegative and strictly positive whenever the exceptional vertex is included. Its only possible deficit was one. The vertices in $K$ have no outgoing arcs to the outside, and every outside marginal is $1/3\gt c$.

### Small last components with all degrees odd

If every degree in $K$ is odd, $s(s-1)/2$ and $s$ have the same parity, so $s$ is 0 or 3 modulo 4. Order four cannot be strong with all degrees odd, since all would have to be one. The remaining orders are $3,7,11$. We prove that $K$ has an equitable majority three-coloring in each case. This gives an equitable majority three-coloring of the entire tournament by the [terminal-set argument](ONE.md#consequences). One uniform class gives all marginals $1/3$.

Order three is immediate. At order seven use a uniform coloring with class sizes $3,2,2$. The probabilities of violation at degrees $1,3,5$ are respectively $5/21,3/35,0$, by [sampling without replacement](README.md#the-dense-digraph-case). The counts of degrees one and five agree by the degree sum. The expectation is $3/5+n_1/15\lt1$, where $n_1\le3$ is the count of vertices of outdegree one.

At order eleven take uniform classes of sizes $4,4,3$. Let $a,h,e$ be the counts of degrees $1,3,9$. We have $a,e\le2$ since three vertices of degree one would form a terminal triangle and three of degree nine an initial triangle, both contradicting strong connectivity. The degree sum gives $11-3a-2h+e$ vertices of degree five. The violation probabilities at degrees $1,3,5,7,9$ are respectively $9/33,5/33,2/33,0,0$. Thus the expectation is

```math
(22+3a+h+2e)/33.
```

Using $e\le2$ and $2h\le11-3a+e$, the numerator is at most $32,34,35$ for $a=0,1,2$ respectively. Suppose it is at least 33. We need $h\ge4$ if $a=1$, and $h\ge1$ if $a=2$.

Choose a degree-one vertex $x$ with sole win $x\to y$, taking $y$ also of degree one if $a=2$ by naming the two vertices in the order of their arc. Write $E_v$ for a violation at $v$. Separating out $E_x$ gives

```math
\Pr\Bigl(\bigcup_v E_v\Bigr)\le\sum_v\Pr(E_v)-\sum_{v\ne x}\Pr(E_x\cap E_v).
```

Every degree-three vertex $v$ outside $x,y$ beats $x$. If $v$ beats $y$, a monochromatic triple $x,y,v$ suffices for both violations and has probability $3/55$. Otherwise each of the two other wins $z$ of $v$ gives a sufficient monochromatic four-set $x,y,v,z$. The two events are disjoint and each has probability $1/165$, since no class has size five and $2/\binom{11}{4}=1/165$. Thus each such $v$ saves at least $2/165$.

When $a=1$ there are at least three such vertices, saving at least $6/165\gt1/33$. When $a=2$ there is at least one, and $E_x\cap E_y$ also has probability $3/55$ because $x,y$ and the sole successor of $y$ must be monochromatic. This saves at least $11/165\gt2/33$. In each case the probability of any violation is below one, completing the proof.

See the [research and review record](README.md#follow-up-on-issue-1762) for scope and credit.
