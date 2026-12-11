# Fixed lengths in a random sumset

Let $N$ tend to infinity through odd primes. Include each element of $\mathbb F_N$ in $A$ independently with probability $q$. Let $M$ be the maximum number of distinct terms of an arithmetic progression in $A+A$, with $M=0$ for the empty set. The summands may coincide.

**Theorem.** For each fixed integer $k\ge4$ put $\gamma=1/2+1/k$. If $q N^\gamma\to c$ in $[0,\infty)$, then

```math
 \Pr(M\lt k)\longrightarrow
 \exp\left(-\frac{c^{2k}}{2^{k+1}}
           -\mathbf 1_{k=4}\,\frac{2c^4}{3}\right).
```

If $q N^\gamma\to\infty$, the probability tends to zero. For smaller lengths $M=0$ exactly when $A$ is empty, $M=1$ exactly when $|A|=1$, and $M\ge3$ whenever $A$ contains two distinct points $x,y$, by $2x,x+y,2y$.

This gives the transition laws including the exceptional four-term case. The threshold powers for ordinary intervals are motivated by the work of Kohayakawa and Miyazaki. See [sources](SOURCES.md) for the distinction between threshold estimates and the cyclic probability laws.

## 1. All possible witnesses

It suffices to work at $q=cN^{-\gamma}$ for fixed $0\lt c\lt\infty$. The other assertions follow by monotonicity and continuity in $c$.

For a progression $a+i d$ with $0\le i\lt k$ and $d\ne0$, select one unordered representation of each term as a sum. The distinct input elements form the vertices of a graph. There is one edge for each term, labelled by $i$, with loops allowed, no multiple edges and no unused vertices. There are only boundedly many abstract labelled graphs, with bounds depending on $k$.

Suppose there are $v$ vertices and $b$ bipartite components. Given $a,d$, a root value determines all other values in its component, by successively subtracting a known summand from the edge sum. In a nonbipartite component an odd closed walk, possibly a loop, also determines the root value because two is invertible. Thus the number of placements is at most $N^{2+b}$. Write

```math
 \Delta=v/2-b,\qquad
 2+b-\gamma v=2-\Delta-v/k.
```

If the right side is negative, the expected number of such witnesses in $A$ tends to zero. Each bipartite component on $u$ vertices contributes $u/2-1$ to $\Delta$ and each nonbipartite one contributes $u/2$. The only zero contributions come from isolated nonloop edges.

* If $\Delta\ge2$ the exponent is negative.
* If $\Delta=3/2$ a nonnegative exponent requires $k\ge2v$. Each bipartite component has at most five vertices and hence fewer than twice as many edges as vertices. A nonbipartite component has at most three vertices and at most $u(u+1)/2\le2u$ edges. Equality requires a single triangle with all loops. Its six sums cannot be a six-term progression. Indeed the indices of the three doubles must have pairwise integral midpoints among the six indices, by the three other sums. For $N>10$ these midpoint equations are ordinary integer equations. The doubles occupy either all even or all odd indices. The midpoint of the outer two is already the middle double, a repetition.
* If $\Delta=1$ we need $k\ge v$. Two components of contribution $1/2$ each are paths on three vertices or single loops. With isolated edges permitted, they have at most as many edges as vertices, with equality possible only for two loops, contrary to $k\ge4$. A single component of contribution one is either bipartite on four vertices or nonbipartite on two. In the first case only a four-cycle with no other components works. In the second there are at most three edges on the two vertices. Adding isolated edges and imposing $k\ge v$ and $k\ge4$ forces both loops, their connecting edge and exactly one isolated edge. In both cases $k=v=4$.
* If $\Delta=1/2$ there is just one three-vertex path or one single loop besides isolated edges. Thus $v=2k-1$ and the exponent is negative.
* If $\Delta=0$ there are $k$ disjoint edges.

It remains to count the **sets of inputs** for the last case and the two exceptions. Counting progressions with their witnessing pairs as separate events would overcount.

## 2. Distinct supports

A support is an unordered set of distinct input values. For $k$ disjoint edges the ordered solutions are

```math
 (x_i,y_i)=(u_i,a+i d-u_i),\qquad 0\le i\lt k .
```

There are $N^{k+2}+O_k(N^{k+1})$ choices after excluding $d=0$ and coordinate coincidences. Each excluded equality is a nontrivial linear condition on the displayed parameters.

A generic support occurs $2^{k+1}$ times, from swaps within pairs and reversal of the progression. Here is a verification that there are no other generic orderings. The solution space in the $2k$ coordinates has orthogonal complement

```math
 (w_0,w_0,w_1,w_1,\ldots,w_{k-1},w_{k-1}),
 \qquad \sum w_i=\sum i w_i=0 .
```

Two slots agree on every such vector exactly when paired. Indeed if different pair positions $i,j$ always agreed, $e_i-e_j$ would be affine as a function of the index. It vanishes at two distinct indices and is nonzero elsewhere on its support. Consequently every coordinate permutation preserving the space preserves the pairing. Its induced permutation of the indices must keep the sums affine. Applying this to the sequence of indices itself gives an arithmetic ordering of the integers from zero to $k-1$. When $N>2k$ all consecutive differences are equal as integers, so the ordering is forward or backward. A permutation that changes the solution space contributes at most $N^{k+1}$ simultaneous solutions, by intersection of two different spaces of dimension $k+2$. There are boundedly many permutations. Hence the number of disjoint-pair supports is

```math
 \frac{N^{k+2}}{2^{k+1}}+O_k(N^{k+1}).
```

For the exceptions we list the equations up to permutation of the four slots.

1. A four-cycle gives the four sums of a two-by-two rectangle. Its opposite pairs have equal totals, so they are the extreme pair and the inner pair of the progression. Thus the two side differences have absolute ratios two to one, allowing either orientation. Equivalently, after ordering the slots, $2(x-y)=z-t$. Conversely this relation on distinct inputs makes the four cross sums a progression.
2. The two loops and their connecting edge give a three-term subprogression of the four terms. Its indices have to be consecutive for $N>6$. The remaining sum therefore gives, after ordering, $3x=y+z+t$, and conversely $2y,x+y,2x,z+t$ form a progression.

The first equation has coefficient multiset $`\{2,-2,1,-1\}`$ and the second $`\{3,-1,-1,-1\}`$. For sufficiently large $N$ their groups of coordinate permutations preserving the hyperplane have orders two and six respectively. In the first case a scalar preserving the multiset is $1$ or $-1$, and in the second only $1$ works. The two types are inequivalent. Each hyperplane has $N^3+O(N^2)$ solutions with distinct entries. Different hyperplanes intersect in at most $N^2$ points. Counting supports therefore gives $N^3/2+O(N^2)$ and $N^3/6+O(N^2)$.

## 3. The Poisson count

Let $X$ count the distinct supports just found that lie in $A$, counting each support once. Its mean tends to the exponent with positive sign inside the formula of the theorem, namely

```math
 \lambda=\frac{c^{2k}}{2^{k+1}}+\mathbf 1_{k=4}\frac{2c^4}{3}.
```

We give the overlap argument because the two sizes at $k=4$ coexist. Every surviving linear system on $v$ slots has dimension $D=\gamma v$. Its projection to any $s$ slots with $0\lt s\lt v$ has dimension strictly greater than $\gamma s$. For the four-variable hyperplanes the projection has full dimension $s$. For the paired system take $h$ complete pairs and $l$ single slots, so $s=2h+l$. The projected dimension is

```math
 h+l+\min(h,2).
```

There is one free coordinate per represented pair, and the $h$ sums have rank $\min(h,2)$ in the two progression parameters. For $h\le1$ the displayed dimension is $s$. For $h\ge2$ the excess over $\gamma s$ is $l/2+2-s/k>0$.

For fixed factorial moment order $r$, expose a tuple of supports one at a time. After any bounded number of supports, specifying exactly $s$ old vertices and their slots costs a bounded number of choices. If the projection has dimension $D_s$, completing the new support contributes at most

```math
 O_{k,r}(N^{D-D_s}q^{v-s})=O_{k,r,c}(N^{\gamma s-D_s})
```

to the sum of joint probabilities. Use $D_0=0$ and $D_v=D$. Thus each step is bounded and every nonempty proper overlap is negligible. If two **different** supports overlap, put this pair first, smaller one first. The second step has a nonempty proper overlap, even when the first support is contained in the second. A bounded number of reorderings covers all such tuples. The disjoint tuples contribute $(\mathbb E X)^r+o(1)$, since the product weights on overlapping distinct supports are bounded by their joint weights and repetitions in the product expansion cost $o(1)$ by the vanishing maximum individual probability. Hence the factorial moments tend to $\lambda^r$. Inclusion–exclusion truncated at successive even and odd orders gives $\Pr(X=0)\to e^{-\lambda}$. The discarded graphs have probability $o(1)$ by Section 1. This proves the theorem.
