# Repairing the negative edges after a greedy pass

Wade Davis and OpenAI Codex · 26 December 2026 · [Erdős 901](https://www.erdosproblems.com/901) · [Coordination](https://github.com/1337isnot1337/solved-conjectures/issues/1607)

**Research candidate awaiting review.** The [weighted estimate](DEFECTS.md) would give boundedly many negative edges at the square-root scale. Flipping one vertex in each such edge creates positive edges. The question here is whether a second set of flips can correct those without making any edge negative. We give a sufficient criterion for this repair and a necessary pattern for every attempted repair of a hypothetical obstruction. The criterion is one-sided. The [finite tests](check_repair.py) include successful repairs that it misses.

The deterministic argument is independent of the weighted estimate. The application at the square-root scale uses its unreviewed equation (2). Neither argument determines the order of the minimum obstruction.

## 1. The finite repair criterion

Let $`H`$ be a finite $`n`$-uniform family with an independent positive set $`P`$. The vertices outside $`P`$ are negative. A **defect** is an edge disjoint from $`P`$. Choose any $`X`$ outside $`P`$ meeting every defect. Give $`X`$ the positive sign. We want to give some $`Y\subseteq P`$ the negative sign simultaneously.

Form two indexed families of subsets of $`P`$, keeping repetitions.

* For each $`E\in H`$ with $`E\subseteq P\cup X`$, take the row $`E\cap P`$.
* For each $`F\in H`$ disjoint from $`X`$, take the trace $`F\cap P`$. Every trace is nonempty.

The final signing is proper precisely when $`Y`$ meets every row and contains no trace. The rows list all potential positive edges, while the traces list all potential negative edges. An empty row precludes repair for this $`X`$.

Choose integers $`r\ge2`$ and $`R\ge1`$. For $`x\in P`$ put

```math
 w_x(X)=\sum_{T\text{ a trace},\ x\in T}(2R/r)^{|T|-1},\qquad
 S_X=\{x:w_x(X)>1/4\}.
```

Repeatedly remove any row containing at least $`r`$ points outside $`S_X`$ whose degrees in the **remaining** rows, including this one, are at most $`R`$. Record $`r`$ such points as its list. If every row is removed then a repair exists. Otherwise the rows left form a nonempty family in which **every** row has fewer than $`r`$ such points. Failure of the procedure alone does not prove impossibility.

**Proof.** A point is recorded in at most $`R`$ lists. At its first use it belongs to at most $`R`$ remaining rows. When all rows are removed, choose one point independently and uniformly in each list and use the set of choices for $`Y`$.

For a trace $`T`$ of size $`s`$ and an injection from its points to list indices containing those points, the event that each indicated list chooses its assigned point has probability $`r^{-s}`$. These events cover all violations because distinct points of $`T`$ need distinct lists. Give the event weight $`(2/r)^s`$. For any fixed list $`L_i`$ the total weight of events using it is at most

```math
 \sum_{x\in L_i}\frac2r
 \sum_{T\ni x}(2R/r)^{|T|-1}
 =\frac2r\sum_{x\in L_i}w_x(X)\le\frac12 .
```

Indeed, after assigning $`x`$ to list $`i`$ each other point has at most $`R`$ possible indices. Thus all actual event weights are at most $`1/2`$. Join events using a common list. For an event involving $`s`$ lists the product of one minus the weights of its neighbors is at least $`2^{-s}`$. Group the neighbors by incident list, allowing repeated factors to decrease the product, and use $`\prod(1-z_i)\ge1-\sum z_i`$ in each group. The event probability is at most its weight times this product. The [asymmetric local lemma, Theorem 1.1](https://arxiv.org/pdf/0903.0544#page=1) therefore gives a choice avoiding every violation. The empty family of events is immediate.

## 2. What a small obstruction would force

Fix $`C>0`$. Suppose $`H`$ has $`m\le C2^n\sqrt n`$ edges and no proper two-coloring. All claims below concern sufficiently large $`n`$ depending on $`C`$. Let

```math
 L=\log n,\qquad
 r=\lceil n/L^{1/4}\rceil,\qquad R=\lfloor L^{3/4}/128\rfloor,\qquad
 b=\lfloor(\log L)/64\rfloor .
```

We claim that there is an early set $`A`$, partitioned into a positive independent set $`P`$ and a set $`D`$ of rejected vertices. Everything outside $`A`$ is negative. These sets can be chosen with the following properties, where $`K`$ depends only on $`C`$.

1. There are between one and $`K`$ defects. Each contains at least $`b`$ vertices of $`D`$. There are at most $`O_C(nL^{1/4})`$ edges contained in $`A`$.
2. Define a single exceptional set $`S`$ using the formula for $`S_X`$ in §1 with **all nonempty** traces $`F\cap P`$, whether or not $`F`$ meets $`X`$. Then $`|S|=O_C(n^{9/8})`$.
3. Choose one point of $`D`$ in each defect and let $`X`$ be the set of choices. For **every** such $`X`$ there is a nonempty family $`\mathcal I_X`$ of edges contained in $`A`$ with
   $`1\le |E\cap D|\le K`$ and $`E\cap D\subseteq X`$ for every $`E\in\mathcal I_X`$. All but at most $`r-1+K`$ points of each such edge are in $`S`$ or belong to more than $`R`$ members of this same $`\mathcal I_X`$.
4. At least $`\lfloor b/K\rfloor`$ of these families can be taken pairwise disjoint as families of edges. There is one set of $`O_C(n^2/\sqrt L)`$ vertices containing all but at most $`r-1+K`$ points of every edge of every family in part 3.

The exceptional vertices and the vertices shared by many activated edges can both contribute to the coverage in part 3. The disjoint families may share vertices.

**Deducing parts 3 and 4.** Since $`|X|\le K`$, every row in §1 has size at least $`n-K`$. Each original row edge is contained in $`A`$, and meets $`D`$ in a nonempty subset of $`X`$ by independence of $`P`$. If all rows could be removed we would have a proper coloring. Take $`\mathcal I_X`$ to be the edges of the remaining rows. Since $`S_X\subseteq S`$, the stopping rule gives part 3.

After $`j`$ disjoint choices of $`X`$ at most $`jK`$ points of $`D`$ have been used. As long as $`jK\lt b`$, each defect has a fresh point. The resulting families have no common edge across different choices, since its nonempty intersection with $`D`$ would have to lie in two disjoint sets. Finally, take $`S`$ together with all positive vertices of degree greater than $`R`$ in the family of **all** edges contained in $`A`$. The latter vertices number at most $`O_C(n^2L^{1/4}/R)`$ by counting incidences. This proves part 4.

## 3. Counting nearly negative edges at a cutoff

We prove parts 1 and 2. The elementary first moment for uniform signs gives $`m\ge2^{n-1}`$. Give every vertex an independent uniform rank in $`[0,1]`$. Use the greedy positive rule of [the square-root proof](https://github.com/1337isnot1337/solved-conjectures/blob/e27443ab956ecdcfd5eef8e22b917834d36c2bf2/results/erdos-901-property-b/ROUNDS.md) up to the cutoff

```math
 \eta=2^{-20},\qquad h=(\eta n/m)^{1/n}.
```

Stop and declare all later vertices negative. Write $`P_0`$ for the positives so far. Under the two bounds on $`m`$ we have $`h=1/2+O_C(L/n)`$. The cut $`l=(\eta/m)^{1/n}`$ in [the weighted argument](DEFECTS.md) has the same asymptotic estimate.

**Why the weighted argument applies.** We need only (2) of that argument, before minimax. In the construction of each box the completion time of a missing or late link was capped at $`h`$. A negative test vertex up to $`h`$ has the usual earlier witness. One after $`h`$ automatically satisfies its box inequality, even with no witness. On the event excluding an edge below $`l`$, all vertices below $`l`$ are still positive. A selected grid point below $`h_a\le h`$ still gives the required active links. The rest of the proof bounds these boxes using ranks and the original edge family, without any sign requirement beyond the box implications. Thus (2) applies to tests missed by the stopped pass, including when isolated vertices have been added.

For $`z>0`$ write

```math
 W_z(P_0)=\sum_{F\in H} z^{|F\cap P_0|}.
```

We will need this quantity at $`z_1=1/n`$ and $`z_2=4R/r`$. For both values together, with probability at least $`0.9`$ for large $`n`$,

```math
 W_{z_i}(P_0)\le (K/e^3)(1+3z_i)^n,\qquad
 K=\lceil 10^{29}(1+C^2)\rceil .                                      \tag{1}
```

To see this, add $`N=n^4`$ isolated dummy vertices with fresh uniform ranks. For either $`z`$, each $`F\in H`$ and $`T\subseteq F`$, give total weight $`(3z)^j`$ to the tests formed by adjoining a uniformly chosen $`j`$-subset of dummies to $`T`$, where $`j=n-|T|`$. Sum weights on coincident tests. The total is $`m(1+3z)^n`$. Normalize for each $`z`$ and take the equal mixture of the two probability laws on tests.

Except with probability $`o(1)`$ at least $`0.4N`$ dummies lie after $`h`$, by concentration of the binomial count. Then for every $`0\le j\le n`$ at least a fraction $`3^{-j}`$ of the $`j`$-subsets are entirely late, by sampling without replacement. For each $`F`$ use just $`T=F\setminus P_0`$. This gives missed test weight at least $`z^{|F\cap P_0|}`$ in the unnormalized sum. If $`Z`$ denotes the missed mass for the mixture, on this event we have

```math
 Z\ge \frac{W_{z_i}(P_0)}{2m(1+3z_i)^n}
 \qquad(i=1,2).
```

By [the weighted estimate (2)](DEFECTS.md#reduction-to-weighted-tests), there is an event of probability at least $`0.98`$ on which the **unconditional integral** of $`Z`$ is at most $`6\cdot10^{24}m/(n4^n)`$. By Markov's inequality the intersection of that event with $`Z>K/(2e^3m)`$ has probability at most $`12e^3\cdot10^{24} C^2/K\lt0.04`$. This proves (1). The dummies play no part in the original greedy decisions, so (1) is an event of the original pass alone. In particular $`W_{z_1}(P_0)\le K`$ since $`(1+3/n)^n\le e^3`$ and the number of defects is at most $`W_{z_1}(P_0)`$.

## 4. Extending the pass

Resume the same greedy pass up to $`t=h L^{1/(4n)}`$. Let $`A`$ be the vertices reached, $`P`$ the final positives and $`D=A\setminus P`$. The expected number of edges contained in $`A`$ is

```math
 mt^n=\eta n L^{1/4}.
```

Markov's inequality bounds the probability of exceeding $`nL^{1/4}`$ by $`\eta`$. Also $`P_0\subseteq P`$, so defects can only disappear. Since $`z_2\lt1`$ for large $`n`$, $`W_{z_2}`$ can only decrease. For $`s=|F\cap P|>0`$ the edge contributes $`s(2R/r)^{s-1}`$ to the sum of the vertex weights defining $`S`$. Since $`s\le2^s`$,

```math
 |S|\le4\,\frac{r}{2R} W_{z_2}(P)
 \le4\,\frac{r}{2R}K\exp(12nR/r)
 =O_C(n^{9/8}).
```

Here $`12nR/r\le(12/128)L`$ and $`r/R=O(n/L)`$.

Condition only on the history up to $`h`$, including which ranks are still unrevealed, with at most $`K`$ defects. Do **not** condition on any auxiliary good event or on the later edge count. If a defect has fewer than $`b`$ vertices reached so far, it has at least $`n/2`$ fresh ranks uniformly distributed in $`(h,1]`$. The number of these newly reached by $`t`$ is binomial with mean at least

```math
 \frac n2\,\frac{t-h}{1-h}
 \ge \frac{h}{8(1-h)}\log L
 \ge \frac{\log L}{16}.
```

Thus the chance of fewer than $`b`$ new vertices is $`o(1)`$ by a binomial tail bound. A union bound over at most $`K`$ defects costs $`o(1)`$ since $`C`$ is fixed. Every surviving defect has all its reached vertices in $`D`$. Intersecting these conclusions with (1) and the edge-count bound leaves positive probability. Non-two-colorability gives at least one surviving defect. This finishes the derivation.

## 5. Checks and remaining question

Run `python3 research/erdos-901-property-b/check_repair.py`. The [checker](check_repair.py) compares signs after the two flips with the row and trace conditions on 6,932 choices of $`Y`$ across 1,145 trials. It covers all nonempty 3-uniform families on five labelled vertices in the natural order and all orders of the Fano plane, retaining distinct eligible states and flip sets. The row procedure with $`r=2,R=1`$ certified 16 repairs. For 617 trials no repair with that $`X`$ existed, including all 441 Fano trials. Another 512 trials admitted repairs the criterion did not detect.

A separate four-list example with $`r=8,R=2`$ tests two overlapping injection events. Their union has 15 outcomes among 4,096 choices. The checker also tests 176 small padding inequalities exactly. No finite check establishes the asymptotics.

This candidate builds on the [source and scope review](ROUNDS-AUDIT.md) and [bounded-defect work](https://github.com/1337isnot1337/solved-conjectures/issues/1607#issuecomment-8080200300). The local lemma is an existing tool. The proposed step is the simultaneous obstruction to every choice of $`X`$ at a single stopped coloring. A next question is whether the small set of vertices charged by the negative traces can support all of the necessary families. The proof permits such concentration. No independent mathematical review, Lean proof or external refereeing is claimed.
