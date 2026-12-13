# A transition near the best orders in high rank

We sharpen the [second term](HIGH.md) for every $`r\ge4`$. Two phenomena matter near powers of $`r-1`$. A near equality case has **exactly** disjoint cliques for the leading choices in every active part. When those choices run out, a vertex can use a pivot belonging to another part. This costs more, but the extra cost depends on whether that vertex can also use a pivot of its own.

Continue to write

```math
 \begin{gathered}
 d=r-1,\quad L=\log_d n,\quad 0<\alpha=c\log_2 d\le1,\quad k=\lceil r\alpha\rceil,
 \\ C=kd/r-\alpha+\alpha\log_d(\alpha/k),\qquad
 J_n=L(\alpha-S/n),\quad S=n-T_r(n,c).
 \end{gathered}
```

Thus the allowed deficit is $`\alpha nL`$, and $`C>0`$ is the exact lower limit of $`J_n`$. For an integer $`m`$ set

```math
 A=L(\alpha-kd^m/n),\qquad
 b=\log_d(d-1),\qquad
 \lambda=\begin{cases}1/b&k=1,\\2-b&k\ge2.\end{cases}
```

**Theorem.** Fix $`r,\alpha`$. There exists $`\eta>0`$ such that for $`-1\le A\le C+\eta`$,

```math
     J_n=C+(1-1/\lambda)\max(0,A-C)
                          +O_{r,\alpha}((\log L)/L).                  \tag{1}
```

The lower endpoint $`-1`$ can be replaced by any fixed negative constant, with the error constant allowed to depend on it. In particular, if

```math
                 n=(k/\alpha)d^m(1+x/m+o(1/m)),
```

then $`A\to\alpha x`$, so the first change occurs at $`x=C/\alpha`$. The rising segment has different slopes for one active part and for several active parts. The theorem does not prescribe the shape all the way to the next power.

A separate [integer formula](CYCLE.md) uses the rigidity below for one active part.

## 1. Rigidity of the main choices

Here is a uniform consequence of the proof in [HIGH.md](HIGH.md).

**Lemma.** There exists $`\delta>0`$ depending only on $`r,\alpha`$ with the following property. Take a maximizing graph for sufficiently large $`n`$ with

```math
            J_n\le C+\delta,\qquad |\log_d(\alpha n/k)-m|\le\delta .
```

Use a complete core $`U_1,\ldots,U_r`$ and outside set $`Z`$ as in [the core estimates](CORE.md). There are $`k`$ active parts and $`k`$ distinct vertices $`z_i\in Z`$, one for each active part. Put $`F=\{z_i\}`$, $`Y=Z\setminus F`$. The following hold.

* Every vertex in $`Y`$ has a label, the unique core part in which it has no neighbor. Adjacent vertices of $`Y`$ have different labels.
* In each active part $`i`$, take the class of single vertices in $`U_i`$ seeing exactly $`z_i`$ among $`F`$. Call these the ordinary singles. Among vertices of $`Y`$ with labels other than $`i`$, the inclusion-minimal cliques not seen in this class are precisely $`m`$ pairwise disjoint cliques of size $`d`$. Each has all labels other than $`i`$ and all its vertices are adjacent to $`z_i`$.
* The ordinary singles in part $`i`$ omit exactly one member of each of these $`m`$ cliques and see every other vertex of $`Y`$ except those labeled $`i`$. Their number is at most $`d^m`$.

A class sees a set if a vertex in the class sees all its members. Disjointness of the cliques in the lemma is within one part. Cliques belonging to different parts may overlap.

**Proof.** Otherwise take counterexamples with $`\delta\to0`$ and $`n\to\infty`$. By the lower limit theorem $`J_n\to C`$. Apply the equality analysis in [Section 4 of HIGH.md](HIGH.md), passing to a subsequence. It gives the indicated $`k`$ pivots and a tuple of classes containing the ordinary singles class in every active part and one class of positive limiting mass in each remaining part. The number of ordinary singles in each active part is $`(\alpha/k+o(1))n`$. The tuple has $`B=p_*=0`$ in the notation of that proof. Thus each vertex of $`Y`$ is available in exactly $`r-1`$ classes of the tuple. It cannot have a neighbor anywhere in the remaining core part since the core is complete between parts. This gives the labels, and the absence of forbidden pairs gives the adjacency assertion as in that proof.

Each hypergraph of minimal unseen cliques for this tuple has rank at most $`d`$. Its sum of weights $`d^{-|C'|}`$ over minimal covers $`C'`$ tends to one, since each sum is at most one and the total entropy slack tends to zero. A hyperedge of size at most $`d-1`$ would give a sum at most $`(d-1)/d`$ by branching. Two different intersecting edges of size $`d`$ give a sum at most $`1-d^{-2}`$. Indeed test a common vertex. Taking it costs at most $`1/d`$. Omitting it leaves two distinct edges of size $`d-1`$. Branch on one, using that at least one choice misses the other, so that branch has a further factor at most $`(d-1)/d`$. These are the [minimal-cover branching rules](https://github.com/1337isnot1337/solved-conjectures/blob/f88295be75745c75d8817dff9e40e5f7991a7632/research/tyomkyn-uzzell-twins/COVERS.md).

Thus eventually every such hypergraph consists of disjoint $`d`$-edges. Each ordinary single omits a minimal cover, hence exactly one element per edge. The number of edges in its part equals the mean number omitted, which by the same equality analysis is $`\log_d((\alpha/k+o(1))n)+o(1)=m+o(1)`$. It is therefore $`m`$.

For the adjacency to $`z_i`$ we give the witness argument explicitly. For any $`v\in U_i`$ missing $`y\in Y`$ of another label, take a common $`d`$-clique of $`v,y`$. Let $`Q`$ be $`y`$ and all members of the witness in $`Y`$. The witness must include a pivot. Otherwise, if $`|Q|=a`$, it would need $`d-a+1`$ core vertices while only $`d-a`$ parts avoid both $`i`$ and the labels of $`Q`$. Thus $`|Q|\le d`$. It is unseen by the class with the same pivot neighborhood as $`v`$ in this part, by exactly the [conditional cover argument](CORE.md). For an ordinary single, $`Q`$ therefore contains one of its class's $`d`$-edges, so equals that edge. The remaining witness vertex is $`z_i`$. Applying this to the omitted member of each edge proves the adjacency assertion, completing the contradiction.

## 2. Cost of using another part's pivot

In the situation of the lemma, call a single vertex in the core **secondary** if it sees some $`z_i`$ and belongs to $`U_j`$ with $`j\ne i`$. This includes vertices seeing more than one pivot. Let $`M`$ be their total number. In each part a vertex seeing no pivot has no misses among the available labels, by the witness argument above. Hence at most one such vertex in each part is single. It follows that

```math
                         S\le kd^m+M+r+|Z|.                      \tag{2}
```

For one class of $`s`$ secondary singles in part $`j`$ with a fixed neighborhood in $`F`$, consider the family of inclusion-minimal cliques unseen by this class on **all** of $`Y`$ with labels different from $`j`$. This includes singletons if necessary. Its rank is at most $`d`$ and the missed sets are minimal covers. The same witness argument certifies each miss by an unseen clique meeting the missed set only there.

Take $`i\ne j`$ with $`z_i`$ seen. From each of the $`m`$ cliques of part $`i`$ drop the member labeled $`j`$. The resulting $`d-1`$ vertices are seen by some ordinary single in part $`i`$ by minimality. The secondary class cannot see them too. Otherwise the two core vertices, $`z_i`$ and those $`d-1`$ vertices form a forbidden clique. Thus the family of this class has $`m`$ disjoint edges of size at most $`d-1`$, one inside each of these reduced cliques. Branch on those edges first at weight $`1/d`$, then on all others. The sum of weights is at most $`((d-1)/d)^m`$. The [entropy inequality](CORE.md) gives mean misses at least

```math
                   \log_d s+(1-b)m.                             \tag{3}
```

If $`k=1`$ we can use rank $`d-1`$ throughout. Indeed if the certifying witness gives a set $`Q`$ of size $`d`$, its one further vertex must be the only pivot $`z_i`$. Drop the member of $`Q`$ labeled $`i`$. The remaining clique is seen in the ordinary class in part $`i`$, so the secondary class cannot see it by the same forbidden-clique argument. It therefore still contains the certified miss and certifies it with at most $`d-1`$ vertices. Restricting to unseen cliques of size at most $`d-1`$ still gives minimal covers. The mean is at least $`\log_{d-1}s`$.

In either case the bound is $`\lambda L-O(1+\log(n/s))`$ since $`m=L+O(1)`$. There are boundedly many classes. A vertex with twins seeing a pivot has at least $`m`$ misses too. If it sees its own pivot use the $`m`$ full cliques there, and if it sees another pivot use the reduced cliques. Thus its misses more than pay for its pivot adjacencies.

In (1) of [the core estimates](CORE.md), each vertex in $`Y`$ contributes exactly the sum of its miss probabilities outside its label. The $`k`$ pivots give $`kd`$ minus the sum of their adjacency probabilities. Counting ordinary singles at cost $`m-1`$ and charging the secondary ones as above gives

```math
 \frac Dn \ge \frac{kd}r + (m-1)\frac Sn
            +(\lambda-1)\frac{ML}n
            -O\left(\frac Mn(1+\log(n/M))+\frac1{L^2}\right).       \tag{4}
```

At $`M=0`$ the term involving its logarithm is zero. The sum of the class errors uses concavity of $`s\log(n/s)`$. The core estimates here and later can absorb fixed powers of $`L`$ into their polynomial saving in $`n`$. Indeed $`|Z|=O_r(n^{1-1/r}\log n)`$, the deviations of part sizes from $`n/r`$ are $`O_r(\sqrt{n|Z|+nL}+|Z|)`$, and the [threshold proof](https://github.com/1337isnot1337/solved-conjectures/blob/f88295be75745c75d8817dff9e40e5f7991a7632/research/tyomkyn-uzzell-twins/PROOF.md) bounds the error from edges inside $`Z`$ after the part-size terms by $`O_r(|Z|\log n+1)`$. Thus changing the denominators to $`n/r`$ and discarding the $`|Z|+r`$ possible uncounted singles cost less than the stated last error.

Suppose $`A`$ stays bounded and the lemma applies. Then $`m=L+\log_d(\alpha/k)+O(1/L)`$. As $`J_n`$ is bounded and $`D/n\le\alpha L`$, (4) first gives $`M=O(n/L)`$ and then

```math
 J_n\ge C+(\lambda-1)ML/n-O((\log L)/L),\qquad
 ML/n\ge A-J_n-O(1/L^2)
```

by (2). These are the required lower bounds in (1).

## 3. Sharing the choices

Here are matching constructions. We specify the outside graph before giving the exact numbers of users. Take one pivot and $`m`$ cliques of labels for each of the $`k`$ active parts as in the [optional construction](EXAMPLES.md). The labels in a clique are the $`d`$ other parts. The pivot is joined to all its cliques. All pivots are independent. Use two different parts $`P,Q`$, taking $`P`$ active and $`Q`$ active if $`k\ge2`$.

* **One active part.** In addition to the $`m`$ cliques for $`P`$, use $`\lceil\log_{d-1} n\rceil-m`$ disjoint cliques of size $`d-1`$, with labels other than $`P,Q`$, joined to the pivot of $`P`$.
* **At least two active parts.** Pair up $`l=\lfloor bm\rfloor`$ of the cliques in $`P`$ with as many in $`Q`$. For each such pair identify vertices with the same label. This shares $`d-1`$ vertices in each pair. In particular, each vertex keeps its label. The two unshared vertices of the pair are nonadjacent. There are unpaired cliques in both parts for large $`n`$.

Use no other edges outside. Take a balanced complete $`r`$-partite core on the remaining vertices. Start every core vertex with adjacency to all labels except its own and to no pivot.

* Ordinary users in each active part take its pivot and omit one label from each of its $`m`$ cliques.
* A separate group of secondary users, all in $`Q`$, take the pivot of $`P`$. In every clique of $`P`$ they omit one label among the $`d-1`$ other than $`P,Q`$. Do the same on the extra smaller cliques when $`k=1`$.
* When $`k\ge2`$ these secondary users also take the pivot of $`Q`$. On the paired cliques the omission already made is used for both cliques. On each unpaired clique of $`Q`$ omit one of its $`d`$ labels.

Thus an ordinary user has $`d^m`$ choices and $`m`$ omissions besides its own label. Secondary users have respectively

```math
 \begin{array}{c|c|c}
       &\text{choices}&\text{omissions}\\\hline
 k=1 &(d-1)^{\lceil\log_{d-1} n\rceil}&\lceil\log_{d-1} n\rceil
 \\ k\ge2 &(d-1)^m d^{m-l}& 2m-l
 \end{array}
```

choices and omissions. The choices number at least $`d^m`$ if $`k\ge2`$, or at least $`n`$ if $`k=1`$. The omissions equal $`\lambda L+O(1)`$. Give all users in each group different words. For ordinary users include a base word and all its one-coordinate changes.

**Clique and saturation checks.** Without pivots the graph is $`r`$-partite by the labels. A forbidden clique could use only one pivot, and then at most two core vertices. With one core vertex it would require a whole clique of $`d`$ labels joined to that pivot, impossible by the omissions or the core vertex's own label. With two it would need an ordinary user in $`P`$, a secondary user in $`Q`$ and a clique of $`d-1`$ common labels adjacent to the pivot of $`P`$. The secondary user always misses one of these. With no core vertex the labels adjacent to a pivot have clique number at most $`d`$.

A label missed by an ordinary user is blocked by the pivot and the remaining clique. This also works for secondary users' choices in the cliques of $`Q`$ when $`Q`$ is active. For a secondary omission in a clique of $`P`$ or in a smaller clique, use the pivot of $`P`$, the other $`d-2`$ labels different from $`P,Q`$ and an ordinary user in $`P`$ seeing the entire reduced clique. For a missed label equal to the core vertex's own part, choose a neighbor of the label in each other core part. These exist by the prescribed ordinary words and the unmodified adjacencies in other parts.

A missing pivot in its own part is blocked by a full clique of labels. In another part use an unpaired full clique of that pivot, dropping the core vertex's label, and an ordinary user at the pivot omitting precisely that label in this clique. The core vertex sees the remaining labels since the clique is unpaired and it is not using this pivot. Pairs within a core part are blocked by the remaining parts.

Each user is distinguished from the other core vertices by the part, pivot choices and word. The ordinary choices show that every label in an ordinary clique has partial adjacency on some core part, while core vertices are full or empty on each. Pivots meet at most two core parts. In the case $`k=1`$ any smaller-clique label is outside $`P,Q`$ by its name, so sees some vertices in both user parts, unlike a user. Consequently all users are single, and greedy saturation outside the core preserves these properties.

## 4. Meeting the budget

Put $`\epsilon=(\log L)/L`$ and $`B=\max(0,A-C)/\lambda`$. Use

```math
 \left\lfloor\frac nk\left(\alpha-\frac{\max(C,A)+\epsilon}{L}\right)\right\rfloor
 \quad\text{ordinary users in each active part, and}\quad
 \lfloor Bn/L\rfloor\quad\text{secondary users}.
```

The ordinary count fits $`d^m`$ by definition of $`A`$. All core part sizes are $`n/r+O(L)`$. Even if $`\alpha=k/r`$ the ordinary users leave at least $`Cn/(kL)-O(L)`$ spaces per part, so the secondary count fits when $`\eta`$ is small. The choice capacities above suffice. Write $`N`$ for the total ordinary count and $`M`$ for the secondary count.

By the [edge accounting in the constructions](EXAMPLES.md), the normalized deficit is bounded by

```math
 \begin{aligned}
 D/n &\le kd/r+(m-1)N/n+(\lambda L+O(1))M/n+O(L^2/n)
 \\ &=\alpha L+C-\max(C,A)-\epsilon+\lambda B+O(1/L)
 \\ &\le\alpha L.
 \end{aligned}
```

Indeed each label misses exactly one whole part before charging the user omissions, and the number of outside vertices is $`O(L)`$. This proves the upper estimate on $`J_n`$ in (1). Take $`\eta`$ small enough that the upper bound is below $`C+\delta`$ for large $`n`$. Since $`|\log_d(\alpha n/k)-m|=O(1/L)`$, the rigidity lemma now applies to the maximizing graph and Section 2 proves the matching lower estimate.
