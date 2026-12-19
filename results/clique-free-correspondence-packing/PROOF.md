# Full correspondence packings with a forbidden clique

**Theorem.** For each fixed $r\ge4$ there is a constant $C_r$ with the following property. For every sufficiently large $d$ let $k=\lceil C_r d/\log d\rceil$. If a finite graph $H$ of maximum degree at most $d$ contains no $K_r$, has a partition into parts of size $k$, and has a matching between each pair of parts, then $H$ has a partition into $k$ independent transversals. Each transversal contains one vertex from each part.

In a correspondence cover the parts are the local color sets and the edges between parts are the forbidden pairs. We may discard edges inside parts. The theorem concerns the degree and clique number of the cover. There is no additional hypothesis on the base graph, even on its degree. Taking $r=4$ also covers triangle-free graphs. This proves [Cambie, Cames van Batenburg, Davies and Kang, Conjecture 15](https://arxiv.org/pdf/2110.05230v2#page=8), with integer rounding as usual.

## 1. Strategy and inputs

Put a square board of order $k$ at each part. Its rows index the transversals and its columns are the colors in that part. For each edge of $H$ join the two endpoint columns in equal rows by a conflict, once for each row. A family of perfect matchings of these boards with no conflict gives the required partition.

The conflict graph on cells is a disjoint union of copies of $H$ after discarding internal edges. In particular it is $K_r$-free, has maximum degree at most $d$, and has a matching of cells between each two boards. The graph on boards indicating the presence of any conflict has maximum degree at most $kd\le d^3$. All these properties persist when cells are deleted.

We combine two inputs.

* [OpenAI's local weight adjustment](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Correspondence-Coloring-Graphs-with-a-Forbidden-Clique-October-5-2026/correspondence-coloring-forbidden-clique.pdf), Lemma 2.1, offsets the positive covariance along an edge when both endpoints have common neighbors. We use the [additional support bound and flag realization](adjustment.md). The support bound permits concentration even when one board can have as many as $kd$ neighboring boards.
* We use the board model, the [deterministic flow estimate](https://github.com/1337isnot1337/solved-conjectures/blob/5ef80b8b8d7b16e105a5fbf7598276febd3aa8e4/research/triangle-free-correspondence-packing/flow.md) and the [simultaneous completion lemma](https://github.com/1337isnot1337/solved-conjectures/blob/5ef80b8b8d7b16e105a5fbf7598276febd3aa8e4/research/triangle-free-correspondence-packing/completion.md) from the earlier triangle-free packing argument. Neither of those two lemmas needs triangle-freeness. We prove the new probabilistic estimates below.

For packing, selecting a cell removes two resources, a row and a column. We compensate their losses by a common survival factor. Part of the adjustment budget pays for pruning large entries. The multiplier on the error in a row or column is allowed to exceed one by an amount proportional to the fraction of the board still present times the step size. That fraction decays geometrically, so even a large fixed constant in the rate is affordable.

## 2. State

Use natural logarithms. Let $B$ be the constant in (2) of the [adjustment lemma](adjustment.md). Set
```math
 a=2(B+1),\quad C_r=1000 e^a,\quad
 \Lambda=\log d,\quad \mu=d^{-3/4},\quad \theta=d^{-1/40},\quad E=\theta^{3/2},\quad
 p_t=(1-\theta)^t.
```
Stop at the first $T$ with $p_T\le\Lambda^{-4}$. Then $p_T\ge\Lambda^{-4}/2$, $T\theta=O(\log\Lambda)$ and $TE=o(p_T)$. All estimates are uniform in the number of boards.

A resource is a row or a column. We work on the square boards remaining after deleting matched resources. At step $t$ put $p=p_t$ and use raw weights $w_i$ and normalized weights $x_i=w_i/p^2$. Initially $w_i=1/k$. Zero weights remain zero. In a sum over cells or conflict neighbors we may omit them. Write
```math
 S_i=\sum_{j\sim i}x_j,\qquad
 g(x)=
 \begin{cases}
 0 & 0\le x\le1/k,
 \\ x\log(kx)-x+1/k & x>1/k .
 \end{cases}
```
For each resource $s$ put
```math
 W_s=p\sum_{i\in s}x_i,\quad
 Y_s=p\sum_{i\in s} x_i S_i,\quad
 F_s=p\sum_{i\in s}\big(g(x_i)+x_i S_i\big).
```
The mass $W_s$ measures how well that resource is supplied. The second term of $F_s$ measures exposure to conflicts. Its first term charges high weights.

The step hypotheses on the positive support are
```math
 x_i\le\mu,\quad S_i\le\Lambda,\qquad
 W_s\le2,\qquad D_i\le 2w_i/p
\tag{1}
```
for some doubly stochastic matrix $D$ on each remaining board. Its row and column sums are one, its entries are nonnegative, and it vanishes outside the positive support. Initially use uniform matrices. In particular $W_s=1$ and $F_s=Y_s\le d/k\le\Lambda/C_r$.

## 3. The step

Apply [the adjustment](adjustment.md) to the current positive conflict graph, partitioned by boards and weighted by $x_i$. Let $M_i$ be the random multipliers from its Section 2, with $\tau=2\theta p$. Independently of all the adjustment flags, propose each cell independently with probability $q_i=\theta D_i$. Thus $\sum_{i\in s}q_i=\theta$ and $q_i\le\tau x_i$.

Accept a proposal if no other proposal shares a resource with it or conflicts with it. Delete the two resources of every accepted cell. On remaining cells put
```math
 P_i=\prod_{j\sim i}(1-q_j),\qquad
 C_i=\frac{\mathbf1_{\{\text{no proposal at any } j\sim i\}}}{P_i},
 \qquad w_i^*=w_i M_i C_i,\qquad x_i^*=\frac{w_i^*}{p_{t+1}^2}.
```
Set the new weight to zero if $`x_i^*>\mu`$ or if $`\sum_{j\sim i}x_j^*>\Lambda`$. Use the state before either deletion for both tests. Else keep the new weight. Denote final quantities by superscript $+$.

All proposals use old positive cells, so an accepted cell is compatible with all earlier choices. Every conflicting cell is killed for later steps by its conflict test, even if the adjustment also erased the proposed cell. All choices in one step are compatible. The two deleted resources at each choice keep every board square.

**Step lemma.** Put $b=\Lambda/8$. There is an outcome with the following estimates for every surviving resource.
```math
 W_s^+\le W_s+E,\qquad
 F_s^++b(W_s-W_s^+)
 \le F_s+a\theta p\,Y_s+2\theta W_s+E.
\tag{2}
```
For every board of current order $m$ and new order $m^+$,
```math
 \left|\frac{m^+}{kp_{t+1}}-\frac m{kp}\right|\le E.
\tag{3}
```
For every rectangle $X$ in the remaining board, with $h$ its longer side,
```math
 w^+(X)\le w(X)+Eh.
\tag{4}
```
Here $w(X)$ sums the raw entries in $X$. The [drift calculation](drift.md) proves the estimates in mean using provisional resource tests. The [concentration argument](concentration.md) passes to simultaneous estimates, restores the resources of rejected proposals and accounts for the pruning. Together they prove this lemma.

## 4. Iteration

Consider any successful prefix of steps and any resource still present. It has been present since the start. By (2), $W_s\le1+tE$. Use the nonnegative quantity
```math
 L_s=F_s+b(1+tE-W_s).
```
Since $Y_s\le F_s\le L_s$ and $(1+b)E=o(\theta)$, (2) gives
```math
 L_s^+\le (1+a\theta p)L_s+5\theta.
```
Now $\sum_{t\lt T}\theta p_t\le1$. Iteration from the initial state therefore gives
```math
 L_s\le e^a(\Lambda/C_r+5T\theta)
 =\Lambda/1000+o(\Lambda).
```
Consequently $9/10\le W_s\le1+TE$ throughout for all sufficiently large $d$. This bounds cumulative lost mass without needing a pointwise lower bound on each positive entry.

By (3), $m/(kp)=1+O(TE)$ at the end of the prefix, now with $p$ denoting the new survival factor. For a rectangle of dimensions $h_1,h_2$, (4) along exactly these sets of surviving resources implies
```math
 w(X)\le h_1h_2/k+TE\max(h_1,h_2).
```
Scale a board by $\widehat w=(k/m)w$. Its row and column sums are at least $9/10-o(1)$ since $w(s)=p W_s$. Its error coefficient in the rectangle estimate is $TEk/m=o(1)$. By the [sharp flow estimate](https://github.com/1337isnot1337/solved-conjectures/blob/5ef80b8b8d7b16e105a5fbf7598276febd3aa8e4/research/triangle-free-correspondence-packing/flow.md), this matrix dominates $2/3$ times a doubly stochastic matrix, and
```math
 \widehat w(X)\ge \tfrac14\min(h_1,h_2)\qquad(h_1+h_2>m).
\tag{5}
```
Indeed, for $x\le m-y$ selected rows versus $m-y$ selected columns with $x>y$, subtract the $x$ by $y$ complement from the row totals. The resulting bound $x(1-y/m-1/8)$ is at least $(3/4)(x-y)$ and at least $x/4$ because $y\le m/2$. Transpose if needed. These are the flow cut and rectangle inequalities. This proves the last hypothesis of (1) at the new time because $(3/2)k/m\le2/p$. The pruning gives the cell bounds in (1), so the steps continue to $T$.

## 5. Completion

At time $T$, each board uses its own scaling as above, with $\widehat w_i=(1+o(1))p_T x_i$. In these weights every cell is at most $d^{-1/2}$, every resource sum is at most two, and every positive cell has neighbor sum at most $(1+o(1))p_T\Lambda$. In particular
```math
 \sum_{i\in s}\widehat w_i\sum_{j\sim i}\widehat w_j
 =O(\Lambda^{-3})=o(1/\log d).
```
These estimates and (5) give the hypotheses of the [simultaneous completion lemma](https://github.com/1337isnot1337/solved-conjectures/blob/5ef80b8b8d7b16e105a5fbf7598276febd3aa8e4/research/triangle-free-correspondence-packing/completion.md) with $A=3$, $c=1/4$ and $\varepsilon=1/2$. It yields perfect matchings in all the remaining boards using only positive cells and avoiding all mutual conflicts. Adjoining the accepted cells gives full matchings and hence the claimed partition.
