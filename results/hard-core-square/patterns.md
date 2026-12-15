# Restriction to components with many cycles and prescribed local frequencies

This strengthens the [integral criterion](README.md). It leaves the signed sum on a smaller class of components. In particular a return to uniqueness cannot be explained by large tree components, or even by components with a sublinear number of independent cycles.

The method uses the pattern insertion and comparison ideas of [van der Hofstad and Kager](https://arxiv.org/abs/0705.4534). Their fixed-pattern result for random fields with finite energy motivates this argument. We work directly with two constrained independent sets and need estimates uniform in the exterior, for growing windows and a vanishing field. The probability bounds below concern a joint event including the component size. We do not divide by the probability of that size.

## A test on just the shape

Use the notation of the main note. A window of side $d$ is a translate of the integer square from 0 through $d-1$ in each coordinate. Its frame is its perimeter. Classify windows by the parity $j$ of their lower left corner. For a component $C$ of size $k$, let $F_{d,j}$ count the windows of this parity whose frame lies in $C$. For any connected subset $P$ of the window containing the frame, let $F_{d,j}(P)$ count those for which the intersection with $C$, moved back to the reference square, is exactly $P$.

Define $\pi_{s,d}(P)$ by the following finite experiment at **zero field**. Pin the frame in opposite checkerboards in the two samples and draw the two interiors independently at common activity $e^s$. Take the part of the symmetric difference connected to the frame. The probability that this part is $P$ is $\pi_{s,d}(P)$. Exchanging samples leaves the experiment unchanged. In particular this law needs no choice of parity or preferred phase. For example, for $d=3$ the center belongs to this part with probability $e^s/(1+e^s)$.

**Theorem.** There are constants $D>0$, $c>0$ and $k_0$ depending only on $[a,b]$ such that one may further restrict the signed sum in $J_n$ to the following components, changing only the constant in the integral bound. Retain all $k\lt k_0$. For $k\ge k_0$, require simultaneously for both parities, every integer $3\le d\le c\sqrt{\log k}$ and every such $P$ that

```math
 F_{d,j}\ge k e^{-D d^2},
 \qquad
 \left|\frac{F_{d,j}(P)}{F_{d,j}\pi_{s,d}(P)}-1\right|
 \le k^{-\alpha},\qquad
 \alpha=\tfrac18 e^{-(b-a)} .
```

The unsigned field term of $J_n$ is unchanged. In particular, for each fixed side and pattern both parities have linearly many occurrences on all sufficiently large retained components. With $d=3$ a greedy selection of disjoint frames loses at most a factor of 25, so the cycle space of each retained component has dimension at least a fixed positive multiple of its size. This says nothing about the total sign of that class.

## Uniform conditional estimate

Fix a root $x$ and an integer $k\le n^2$. Condition on any feasible exteriors of the graph ball $U$ of radius $2k+10$ at $x$. Allow any field $t$ with $|t|\le h_n(s)$. We will bound the conditional probability that the root component has size $k$ and fails a test by $\exp(-k^{1/5})$ for large $k$. On the event of size $k$ the component lies within radius $k-1$. All windows used around its sites and the collars below are in $U$. By increasing $k_0$, all sides with their collars are much smaller than $n$ since $n\ge\sqrt{k}$.

### Inserting solid windows

Fix a side and corner parity. We first bound the probability of size $k$ with fewer than $k e^{-D d^2}$ qualifying frames. Write $q=(d+2)^2$. Each site of $C$ can serve as the lower left corner of a window or as the next site to its right, whichever gives the requested parity. This gives at least $k/2$ distinct windows meeting $C$. Enlarge each by a one-site collar. Discard the at most $q$ enlarged windows containing $x$. Greedily select disjoint enlarged windows, removing fewer than $4q$ candidates per selection. With fixed tie breaking we have at least $k/(16q)$ selected windows for large $k$.

Choose any $l=\lceil k e^{-D d^2}\rceil$ of the selected windows. In each window fill all sites as disagreements in the same checkerboard orientation as the original root component. In the collar retain the original sites of $C$ and clear everything else in both samples. This respects independence. The only occupied collar sites belong to the old component and keep their former orientation. No vertex outside the enlarged windows is modified.

All old component sites survive, and the new sites connect to $C$ since every window met it. No other old disagreement outside the enlarged windows joins the component, since every contact across a collar would already have touched $C$. The new root component is exactly the union of $C$ with the filled windows. Thus a frame newly counted must intersect a changed window. The image has at most $l+4ql$ qualifying frames and includes all $l$ marked ones.

For any fixed image there are at most

```math
 \binom{(1+4q)l}{l}4^{ql}
```

possible preimages with their markings. Choose the marked frames and restore the two old bits per site in their enlarged windows. The old weight divided by the new weight is at most $\exp(2Mql)$, for $M=1+\max(|a|,|b|)$. Conversely each bad input has at least $(k/(16ql))^l$ marked choices by the elementary binomial lower bound. Comparing total conditional weights, the probability is bounded by

```math
 \left[16e q(1+4q)\,4^q e^{2Mq}\frac{l}{k}\right]^l .
```

Choose $D$ large enough that replacing $l/k$ by $2e^{-D d^2}$ makes the bracket at most $1/2$ for every $d\ge3$, and ensures $l\le k/(16q)$ whenever $k e^{-D d^2}\ge1$. Choose $c$ small enough that $Dc^2\le 1/16$. Then $l\ge k^{15/16}$ and the bounds apply. This proves the first estimate, even with the exterior fixed.

### Resampling framed interiors

Fix $d,j,P$. Partition windows of this parity lying in $U$ and avoiding $x$ into at most $4d^2$ classes of disjoint windows, by greedy coloring of their intersection graph. At most $d^2$ windows through $x$ are left out of the count for the root component.

Within a class, mark the windows whose frames are in the root component. Reveal everything except the interiors of the marked windows. The set of marks remains unchanged under any legal resampling of these interiors. In fact any portion of a disagreement path that enters and leaves such an interior can be replaced by a path along its frame. This works for all marked windows simultaneously and preserves connectivity outside the interiors. Conversely a new path through a marked interior gives no new exterior connection. In particular conditioning on the marks imposes no further constraint on the interiors. For this step we do **not** condition on size $k$.

The interiors are now conditionally independent with the pinned boundary laws at field $t$. Within each marked window, membership in the root component means connection to the frame inside that window. Its pattern probability is between

```math
 e^{-4|t|d^2}\pi_{s,d}(P)
 \quad\text{and}\quad
 e^{4|t|d^2}\pi_{s,d}(P),
```

by comparing both the weight and its normalizer. This is uniform in the orientation on the frame. Each $P$ can be realized by continuing the frame checkerboards on $P$ and leaving all other interior sites empty in both samples. Thus $\pi_{s,d}(P)\ge e^{-D_1d^2}$ for $D_1=4M+\log 4$. Shrink $c$ if necessary so that $D_1 c^2\le1/16$.

For each class with at most $k$ marks, the conditional probability that the pattern count deviates from its conditional mean by more than $k^{5/8}$ is at most $2\exp(-2k^{1/4})$ by Hoeffding's inequality. Classes with more marks cannot occur on the event of size $k$, since the distinct lower left corners are all in the component. The estimate after averaging the revelations therefore bounds the probability of a deviation together with size $k$.

On the complementary event sum these errors over classes and add the omitted windows through $x$. Whenever the frame bound holds we obtain

```math
 \left|\frac{F_{d,j}(P)}{F_{d,j}\pi_{s,d}(P)}-1\right|
 \le e^{4h_n(s)d^2}-1+
 \frac{4d^2 k^{5/8}+d^2}{k^{15/16}k^{-1/16}}.
```

Here $h_n(s)\le k^{-2\alpha}$ by $k\le n^2$. Both terms on the right are $o(k^{-\alpha})$. Summing the exceptional probabilities over sides, classes, parities and at most $2^{d^2}$ patterns per side costs just a polynomial in $k$, giving the claimed uniform bound.

## Returning to the integral

For a fixed root and size, take $F_x$ to be the component imbalance if the component has that size, fails a test, is not thin and satisfies $k|\delta|>L$. Take it zero otherwise. Freeze the tests and the threshold at the parameters of evaluation. They use both parities and the same zero-field probabilities, so translating the configuration by an odd step exchanges the two parity tests and negates the imbalance. The observable is supported in $U$, bounded by $k$, and nonzero with conditional probability at most $p_k=\exp(-k^{1/5})$ for large $k$ throughout the field interpolation.

The [conditional comparison in the main proof](README.md#removing-thin-components-of-arbitrary-size) gives the bound $8(h|U|+m|\partial U|)kp_k$ for the change in its expectation. Summability and odd translation bound the signed sum removed by $O(Vm)$. Dividing by $2VmL$ and integrating proves the theorem. In particular the test controls a possible loss of order even as the denominator $m$ vanishes.
