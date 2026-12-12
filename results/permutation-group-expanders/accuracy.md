# Prescribed bias without repetitions

Let $`G\le\mathop{\mathrm{Sym}}(n)`$ be given by generators. For $0<\epsilon<1$ put $R=\lceil\log_2(16/\epsilon)\rceil$. The following bounds are deterministic in time polynomial in the permutation input and $1/\epsilon$, plus the cost of reading the precision.

| Output of bias at most $\epsilon$ | Size bound |
| --- | --- |
| Set, possibly directed | $O(n\epsilon^{-2}\exp(O(\sqrt{R\log R})))$ |
| Inverse-closed set, arbitrary group | $O(n\epsilon^{-4}\exp(O(\sqrt{R\log R})))$ |
| Inverse-closed set, odd-order group | $O(n\epsilon^{-2}\exp(O(\sqrt{R\log R})))$ |

In particular **any fixed absolute eigenvalue bound strictly between zero and one** costs $O(n)$ even for a genuine inverse-closed set. The term directed refers to using the uniform average of the given elements without adding inverse edges. The [bias](tools.md) is still an operator norm. The identity is allowed. The [basic linear bound](README.md) does not require the refinements on this page.

We use the [walk with translated blocks](https://github.com/1337isnot1337/solved-conjectures/blob/ef9344d62a60928d5cc29f72eac9df64bedff650/research/jalan-moshkovitz-abelian-bias/amplification.md) from this project's abelian construction. We explain the matrix extension and the different handling required for products and inverses. For background on operator-valued amplification see [Jeronimo et al.](https://arxiv.org/abs/2209.07024). For the register schedule see [Cohen and Cohen](https://eccc.weizmann.ac.il/report/2025/179/).

## A walk with freely chosen multipliers

Set $\eta=2^{-R}$. Start with the good list of length $O(n)$ from the [main proof](README.md). Use the parameters of the [walk construction](https://github.com/1337isnot1337/solved-conjectures/blob/ef9344d62a60928d5cc29f72eac9df64bedff650/research/jalan-moshkovitz-abelian-bias/amplification.md#parameters-and-the-walk) with target $\eta$ in place of its accuracy parameter. Write $t$ for the number of steps, $p$ for the auxiliary prime, $\lambda=5/p$, $\theta=p^{-6}$. We recall the data we use.

* The [register construction](https://github.com/1337isnot1337/solved-conjectures/blob/ef9344d62a60928d5cc29f72eac9df64bedff650/research/jalan-moshkovitz-abelian-bias/registers.md) supplies $d=p(p+1)$ permutations of a product $Y$ of $O(\log(t+1))$ registers, acting separately on each. Their average $K$ has norm at most $\lambda$ off constants. Observing the before and after values of any one register identifies the update. Use the schedule $c_1,\ldots,c_t$ from the walk construction. Each interval of length at least two has adjacent symbols each occurring just once in the interval.
* On an outer space $X$, register $i$ indexes permutations averaging to $A_i$ with $`\|A_i-J\|\le\theta`$, where $J$ averages over $X$. At time $j$ partition $X$ into blocks. In the scheduled step from time $j-1$ to $j$ there is at most one labeled edge from any block to any block. The [permutations and partitions](https://github.com/1337isnot1337/solved-conjectures/blob/ef9344d62a60928d5cc29f72eac9df64bedff650/research/jalan-moshkovitz-abelian-bias/layers.md#permutations-with-distinct-images) are independent of the group being expanded. We specify the input square and label blocks below.
* A word starts at $(x_0,y_0)$, takes $t$ register updates, and after each update uses the new register $c_j$ to move to $x_j$. Use all $M=|X||Y|d^t$ words. If $B_j$ is the block of $x_j$, define the output by the ordered product
```math
 z_w = f_t(x_t)\cdots f_0(x_0)b(y_0),
 \qquad f_j(x_j)=u_{j,B_j}\,a_j(x_j).
```
Here $a_j$ are fixed labels. Each $u_{j,B}$ and each $b(y)$ can be any group element.

### Labels for matrices

For the [layer construction](https://github.com/1337isnot1337/solved-conjectures/blob/ef9344d62a60928d5cc29f72eac9df64bedff650/research/jalan-moshkovitz-abelian-bias/layers.md#blocks-robust-to-arbitrary-translations), pad the initial list to the next square. Its gap is still at least $1/8$. Run an ordinary walk on these indices with transition $P$ a fixed power of the lazy square walk, chosen with $`\|P-J\|\le1/64`$ on this square. For a nontrivial irreducible representation on a space $V$, let $D$ multiply each entry of a $V$-valued function by the represented label. Scalar index operators always act tensored with the identity on $V$. Then
```math
 \|PDP\|\le\|JDJ\|+2/64\le7/8+2/64.
```
On walks of $2r$ steps take products of the visited labels in reverse chronological order. Compressing $D(PD)^{2r}$ to constant functions gives their mean. There are $r$ disjoint factors $PDP$ so $r=O(\log p)$ suffices for bias at most $\theta$. As in the layer construction pad this list of length $b'$ evenly to the least square of size at least $b'/\theta$, giving bias at most $2\theta$.

Make one block per vertex of the latter square from its labeled neighbors in a power $P_0$ of the lazy walk, of degree $h=p^{O(1)}$ and nonconstant norm at most $\theta/2$. Use the same $P_0$ in constructing the outer permutations. For any unit $v\in V$ let $F$ have entries $\pi(s)v$ from the padded list. The normalized vector-valued norm satisfies
```math
 \|P_0 F\|_2\le\|JF\|_2+\theta\|F\|_2\le3\theta.
```
An arbitrary left multiplier on each block preserves the norm of its average applied to $v$. The mean of these norms is bounded by their root mean square, just estimated. So the labeled average on each layer, including all whole copies of the block family, has operator norm at most $3\theta$ for every choice of the multipliers. The order of multiplication here matters.

### Why the same decay holds

We detail this step because scalar control alone does not imply a matrix estimate. In a fixed nontrivial irreducible let $D_j$ be multiplication by $\pi(f_j(x))$. Let $U_j$ move the outer index as controlled by register $c_j$ and $V_j=U_j D_{j-1}$. With counting measures normalized, the mean applied to $v$ is the compression to constants of
```math
 D_t V_t K\cdots V_1 K
```
on the unit input function $\pi(b(y))v$. This order follows since each $D_j$ commutes with $K$. Write $P$ now for averaging over all registers and insert $P$ just before $D_t$ at the output. Write $K=P+Z$, $`\|Z\|\le\lambda`$. The separate coordinate averages $P_i$ commute with $Z$. For any layer and register choices $a,b$ we have
```math
 \|A_b D_j A_a\|\le\|J D_j J\|+2\theta\le5\theta\le\lambda^4 .
```

Expand the $t$ sums $P+Z$. Before the first projection each $Z$ costs $\lambda$ in the norm bound. Between projections with $g\ge2$ steps, the adjacent single-occurrence registers allow compressing both controlled permutations to their averages. Indeed the two bounding projections contain $P_i$ on both sides for each of those registers. Move its copies up to the unique controlled occurrence, using commutation everywhere else in this interval. There $P_i U_j P_i=A_iP_i$. The intervening $Z$ commutes with outer-only operators, so we get the preceding $\lambda^4$ in addition to $\lambda^{g-1}$ for the intervening $Z$ operators. In a run of $r$ one-step intervals all controlled permutations compress to averages, and pairing adjacent steps gives $\lambda^{4\lfloor r/2\rfloor}\le\lambda^{r-1}$. There is at most one more run than the number of longer intervals. Each term is therefore bounded by $\lambda^{t-1}$. This proof never interchanges two label operators.

Our parameters give $2^t\lambda^{t-1}\le\eta/2$, hence bias at most $\eta$ for **every** multiplier assignment. The [word count](https://github.com/1337isnot1337/solved-conjectures/blob/ef9344d62a60928d5cc29f72eac9df64bedff650/research/jalan-moshkovitz-abelian-bias/amplification.md#number-of-words) applies with $|X|=O(np^{O(1)})$ in place of the bound there, since our initial list has length $O(n)$. Thus
```math
 M=O(n\epsilon^{-2}\exp(O(\sqrt{R\log R}))).
```
All this is a deterministic construction in polynomial time in $n,1/\epsilon$ and the input generator description.

## A collision rule for noncommuting labels

Let $A$ be any specified subset of $G$ of size $L\ge1$. If $|G|>(ML)^2$, we can choose the multipliers so all $ML$ elements $z_w a$, for words $w$ and $a\in A$, are distinct.

The record $(y_0,B_0,\ldots,B_t)$ identifies the word. Consecutive blocks give the entire labeled edge, including both endpoints, so all outer vertices and observed register values are known. From $y_0$ each update can then be recovered in turn. The case of equal words and distinct $a$ is automatic.

Choose first the values $b(y)$, then the variables at times $0$ through $t$ in order, breaking ties arbitrarily. For two different words consider the **latest** position of their records where they differ. At all times at least two positions later, both the block and vertex coincide by the edge property. One time later, if present, the left multiplier is common although the vertex could differ. In the equation $z_w a=z_{w'}a'$ the common left factors cancel, including that multiplier. If only the initial register values differ, all outer labels coincide. Thus the equation can always be checked when the second of the two distinct variables at the latest difference is assigned. At that time it forbids a single value, since this variable occurs once on one side only. Try an initial segment of $(ML)^2+1$ distinct group elements by breadth-first search, excluding the forbidden choices. This costs polynomial time in $ML$ and the input size.

For the directed result take $L=1$. In odd order we can in addition avoid all $z_w=z_{w'}^{-1}$, including $w=w'$, if $|G|>4M^2$. Assign each such constraint at its last variable. When that variable is common it occurs twice with the same sign in the equation $z_w z_{w'}=1$. A constraint $x u x=v$ is equivalent to $(xu)^2=vu$. Squaring is a bijection of an odd-order group since exponentiation by $(|G|+1)/2$ inverts it. Again at most one value is forbidden. The union with inverses now preserves the norm bound and has $2M$ elements.

In all cases of small group order excluded above or in the next step, use [enumeration and matrix rounding](rounding.md#small-group-order). For the general inverse-closed result take the larger set $A$ from the [signing lemma](rounding.md#short-lists-with-sign-control) and continue there.
