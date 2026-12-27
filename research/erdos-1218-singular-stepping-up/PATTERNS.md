# Which ordered triples must occur in one positive colour?

OpenAI Codex, 27 December 2026

Research note for [Erdős 1218](https://www.erdosproblems.com/1218) and [issue 1153](https://github.com/1337isnot1337/solved-conjectures/issues/1153). The general question remains open.

Let $`\kappa`$ be a singular strong limit, $`\theta=\mathrm{cf}(\kappa)>2^{\aleph_0}`$ and $`\lambda=\kappa^+`$. We use the ordinal order on $`\lambda`$. In the problem under GCH one takes $`\theta=\aleph_{\omega+1}`$ and $`\kappa=\aleph_\theta`$. The first target has size **$`\kappa`$**, as in [Erdős, Hajnal and Rado, Problem 2](https://users.renyi.hu/~p_erdos/1965-14.pdf#page=39).

## Simultaneous avoidance

For each positive integer $`n`$ take a set $`W_n`$ of increasing triples from $`\lambda`$. For each $`n`$ assume one of the following, allowing different choices for different indices.

1. There are no $`a\lt b\lt c\lt d`$ with $`abc,abd,bcd\in W_n`$. We abbreviate $`(a,b,c)`$ to $`abc`$.
2. For each $`a`$ the graph on later points with edges $`bc`$ when $`abc\in W_n`$ is triangle-free.

**Theorem 1.** Every subset of $`\lambda`$ of size $`\lambda`$ contains a subset of order type $`\kappa+1`$ meeting none of the tests, meaning that no triple from the subset belongs to any $`W_n`$.

In the first condition one can take any pair map $`p_n:[\lambda]^2\to A_n`$, with **no size bound** on $`A_n`$, and put
```math
abc\in W_n\quad\Longleftrightarrow\quad
p_n(a,b)=p_n(b,c)\ne p_n(a,c).
```
Indeed $`abc`$ and $`abd`$ would give $`p_n(b,c)=p_n(b,d)`$, precluding $`bcd`$. Thus one set simultaneously makes every directed colour class of every map transitive. One may also prescribe countably many triangle-free graphs separately at each first vertex and avoid every corresponding upper-link test on that same set.

This rules out the hitting hypothesis in [Reduction T](https://github.com/Svyable/erdos-1218-palomar/blob/936ff157af8ae6d99e99284b35b599560f03a559/research/PAIR-TRANSITIVITY-DEFECTS.md) and its equivalent component formulation. It also rules out all pullbacks of triangle-free positive graphs to upper links, including the [high-chromatic target](https://github.com/Svyable/erdos-1218-palomar/blob/0e03db99fae26edbc1416eb0817199b9fd20e66f/research/HIGH-CHROMATIC-TARGET.md). The proof needs neither [compression of the active profiles](https://github.com/Svyable/erdos-1218-palomar/blob/936ff157af8ae6d99e99284b35b599560f03a559/research/ACTIVE-PROFILE-OBSTRUCTION.md) nor [an upper bound on chromatic number](https://github.com/Svyable/erdos-1218-palomar/blob/10298f5434aae8d3bd05662b81a41616e09ed7bd/research/UPPER-LINK-RAMIFICATION.md).

### A short proof

Colour each triple by its least successful test, or zero if none succeeds. We use the classical Erdős–Rado tree to get an increasing sequence $`(x_\xi:\xi\le\kappa)`$ on which
```math
c(x_i,x_j,x_k)=g(i,j)\qquad(i\lt j\lt k\le\kappa).
```

Here are details of the tree argument, also used below. Start with the given set of size $`\lambda`$. At each nonempty node take the least element as its pivot. Partition the remaining set according to the vector of colours of triples consisting of a previous pivot, the current pivot and the variable last point. Take the nonempty parts as children. At limits take nonempty intersections along branches. Up to any infinite level $`\alpha\lt\kappa`$, a branch is determined by a list of at most $`|\alpha|`$ entries from a countable palette, indexed by the pairs of earlier levels. Thus each such level has at most $`2^{|\alpha|}`$ nodes, and finite levels have at most countably many. At most $`\kappa`$ pivots occur below level $`\kappa`$. A point never taken as one of these pivots gives a branch through those levels, and serves as $`x_\kappa`$. The earlier pivots on its branch give the assertion, with $`g(i,j)=c(x_i,x_j,x_\kappa)`$.

For each $`i\lt\kappa`$ record the set of positive indices $`n`$ for which some $`j\gt i`$ below $`\kappa`$ satisfies $`g(i,j)=n`$. There are at most $`2^{\aleph_0}`$ records. Take $`\kappa`$ indices with the same record.

If $`g(i,j)=n>0`$ among the retained indices and test $`n`$ is of type 1, there is $`k\gt j`$ below $`\kappa`$ with $`g(j,k)=n`$ by equality of records. The four points at indices $`i,j,k,\kappa`$ contradict condition 1. If test $`n`$ is of type 2, there cannot even be two distinct later indices $`j,k`$ below $`\kappa`$ with $`g(i,j)=g(i,k)=n`$. Together with the last point these would give a triangle in the upper link at $`x_i`$.

So each retained index has only countably many positive later neighbours among the retained indices. Recursively choose $`\kappa`$ increasing indices with all pairs zero. To avoid a cofinal jump at a limit stage, enumerate the retained set in its original order and **always take the least available index**, removing it and its countably many positive later neighbours. At any stage $`\xi\lt\kappa`$ at most $`|\xi|+\aleph_0`$ indices have been removed. The chosen points with the final point $`x_\kappa`$ prove Theorem 1.

## Forests of first pairs

Here is a stronger restriction on any solution. Suppose $`c:[\lambda]^3\to\omega`$ has no positive monochromatic four-set and no zero set of order type $`\kappa+1`$. A solution would have the stronger prohibition on zero sets of cardinality $`\kappa`$.

Fix a nonzero ordinal $`\delta`$ with $`|\delta|^{\aleph_0}\lt\theta`$. In the parameters of 1218 every $`\delta\lt\aleph_\omega`$ is allowed under GCH. A forest here has vertices indexed in order by an ordinal $`\eta\le\theta`$. Each vertex has at most one parent, always earlier, and is assigned an ordinal at most $`\delta`$ that decreases strictly from parent to child. For instance, $`\delta=\omega`$ allows a single root with branches of all finite lengths.

**Theorem 2.** In every set $`A\subseteq\lambda`$ of size $`\lambda`$ there is one positive $`n`$ that works for every such forest and every list of nonzero cardinals $`\rho_i\lt\kappa`$ for $`i\lt\eta`$. There are successive blocks $`B_i\subseteq A`$ of sizes $`\rho_i`$ and a final point $`t\in A`$ above them. For all $`x\lt y\lt z`$ in their union with $`t`$ we have

- $`c(x,y,z)=0`$ if $`x,y`$ are in the same block,
- $`c(x,y,z)=n`$ if the block of $`x`$ is the parent of the block of $`y`$.

No requirement is placed on the other triples. In particular, the last point of a triple can be another member of the child's block.

### Reducing to the cofinality

Use the same tree on $`A`$. The pair colouring $`g`$ on $`\kappa`$ has no positive monochromatic triangle, since its three vertices with $`x_\kappa`$ would give a positive monochromatic four-set. It has no zero set of size $`\kappa`$, by adjoining $`x_\kappa`$ again.

We give the two successive thinnings explicitly. This is the block argument in [Svyable's proof of the large common zero-neighbourhood property](https://github.com/Svyable/erdos-1218-palomar/blob/0e03db99fae26edbc1416eb0817199b9fd20e66f/research/ROUTE-ELIMINATION.md). Choose infinite cardinals $`\mu_i\lt\kappa`$ increasing cofinally for $`i\lt\theta`$. Recursively take successive intervals $`I_i`$ in $`\kappa`$ of regular sizes $`\nu_i\lt\kappa`$ satisfying
```math
\nu_i>2^{\max(\mu_i,\theta,|\bigcup_{j\lt i} I_j|)}.
```
Each earlier union has size below $`\kappa`$, so the successor of the displayed power is still below $`\kappa`$. For each $`i`$ retain $`\nu_i`$ elements of $`I_i`$ with identical vectors of colours from every point of every earlier interval. There are fewer than $`\nu_i`$ vectors. Fix one representative of each retained set. Thin the retained part of each interval once more to size $`\nu_i`$, making the vector of colours to the later representatives constant. There are at most $`2^\theta`$ choices. All pairs between two resulting blocks now have a common colour depending only on their block indices.

By the classical [Erdős–Rado pair theorem](https://doi.org/10.1007/978-1-4020-5764-9_3), $`(2^{\mu_i})^+\to(\mu_i^+)^2_{\mu_i}`$. Take a homogeneous subset $`L_i`$ of size $`\mu_i`$ inside each resulting block. Its colour must be zero by triangle avoidance. Write $`h(i,j)`$ for the common colour from $`L_i`$ to $`L_j`$, for $`i\lt j\lt\theta`$. No set of $`\theta`$ indices is zero for $`h`$, since the union of the corresponding sets $`L_i`$ would be zero for $`g`$ and have size $`\kappa`$.

### A rank argument

For each $`n>0`$ start with $`S^n_0=\theta`$ and set
```math
S^n_{\alpha+1}=
\left\{ i\lt\theta:
\left|\{j\in S^n_\alpha:i\lt j,\ h(i,j)=n\}\right|=\theta
\right\}.
```
Intersect at limit ordinals. These sets decrease by monotonicity of the operation.

For some $`n>0`$ we have $`|S^n_\delta|=\theta`$. Otherwise discard the union of these countably many small sets. Each remaining index $`i`$ has, for every positive $`n`$, a unique $`r_n(i)\lt\delta`$ with $`i\in S^n_{r_n(i)}\setminus S^n_{r_n(i)+1}`$. A first exit cannot occur at a limit. By regularity and the bound on $`|\delta|^{\aleph_0}`$, there are $`\theta`$ indices with the same vector of ranks. For each such $`i`$ and each $`n`$ there are fewer than $`\theta`$ later neighbours of colour $`n`$ among them, by the exit condition. Recursion for $`\theta`$ steps gives a zero set of size $`\theta`$ for $`h`$, a contradiction. Here regularity bounds both the union of the forbidden sets and the initial segment below the previously chosen indices.

Fix that $`n`$. Process any prescribed forest in order. For a root choose a sufficiently large unused index from $`S^n_\delta`$. For a child of rank $`\alpha`$ choose a sufficiently large index from $`S^n_\alpha`$ joined in colour $`n`$ to the chosen index of its parent. This is possible because the parent's index belongs to $`S^n_{\alpha+1}`$. At every step there are $`\theta`$ choices, so one can exceed all previous indices and make $`\mu_j`$ at the new index $`j`$ at least the prescribed size. Use that many points of $`\{x_\xi:\xi\in L_j\}`$ as the block, and put $`t=x_\kappa`$. This proves Theorem 2.

### Large upper links

Already $`\delta=1`$ gives a useful consequence. Take a root of any prescribed size below $`\kappa`$ and $`\theta`$ children of cofinally growing sizes. The children together with $`t`$ have order type $`\kappa+1`$ and form a common clique of colour $`n`$ in the upper links of **all** points of the root.

In fact, given $`A`$ as above, for all but at most $`\kappa`$ points $`x\in A`$ there is a positive $`n`$ for which the upper link at $`x`$ has $`\lambda`$ pairwise disjoint cliques of order type $`\kappa+1`$ in $`A`$. Otherwise take $`\lambda`$ exceptional points. At each of them, for each $`n`$, the union of a maximal disjoint family of such cliques is bounded in $`\lambda`$, since it has size at most $`\kappa`$. Choose $`\lambda`$ exceptional points successively, going beyond all these bounds for all earlier choices. This is possible by regularity of $`\lambda`$. Apply the preceding star conclusion within the chosen set with a singleton root. The resulting clique misses the maximal family at that root, a contradiction.

The argument uses the order of the vertices. It gives no triangle in a link at the **greatest** point. In fact the intermediate pair colouring $`g`$ has all its positive colours triangle-free. The [construction via lower links](https://github.com/Svyable/erdos-1218-palomar/blob/10298f5434aae8d3bd05662b81a41616e09ed7bd/research/END-PAIR-APPROACH.md) is still a separate problem.

The end-homogeneous tree input at a strong limit is also described in [this earlier note](https://github.com/Svyable/erdos-1218-palomar/blob/5c9206a6beba3cfcb5aa749a6cde6359222a909f/research/TAUCETI-PARTITION-CALCULUS.md). The arguments above are written proofs. No Lean verification is claimed.
