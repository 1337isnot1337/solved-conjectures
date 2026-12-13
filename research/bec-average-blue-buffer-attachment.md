# Average attachment is enough for a thin blue buffer

**Status:** Structural partial for ordinary Bollobás–Eldridge–Catlin graph packing. Direct written audit only. No independent review, formal verification, priority claim, or unrestricted resolution.

Use the size, red degree, smooth blue core and reservoir-width hypotheses of the [uniform red reserve theorem](https://github.com/1337isnot1337/solved-conjectures/blob/718fd0fada0f42aeee43e19b6404a37a74e71c23/research/bec-uniform-red-buffer-reserve.md). In particular $s+2\le L\le4s$, $R$ has maximum degree at most $s$, the blue core has $L$ clusters of size $w=s-h$, and the buffer $W$ has $N=Lh$ vertices. That theorem gives a red reserve $Z$ such that every red vertex has at most $T\le\lceil h+10\sqrt{h\log s}\rceil$ neighbors in $Z$.

Define $A(x)=|N_B(x)\cap W|$ for a blue core slot $x$. Write $a=\max_x A(x)$ and let $\bar a$ be the **maximum of the cluster means** of $A$. Write $b$ for the maximum blue degree from $W$ to the core and $D=\Delta(B[W])$. The pair packs if
```math
2s\bar a+6a\log s+T(b+2D)\lt N .
```
Thus, for example, $\bar a\le h/16$, $a\le s$ and $b+2D\le3s/4$ are sufficient for large $s$ in the same range. Individual core vertices can now have attachment degree linear in $s$ even when $h$ is of order $\sqrt{s}\log s$. The mean condition is per cluster, not a global mean condition.

## A moment bound after imposing the core packing

Use the red reserve, independent color classes, and one successful layout of those classes onto blue clusters from the uniform-reserve proof. Above that layout, let $f$ initially be formed by independent uniform bijections inside the clusters. The family of canonical core collision events $E$ has endpoint probability sums at most $1/96$. Using $x_E=2\Pr(E)$ in the lopsided local lemma gives a positive-probability event $\mathcal G$ that all core collisions are avoided. At every source endpoint and every target endpoint the sum of the $x_E$ is at most $1/48$. All $x_E\le1/2$ for large $s$.

For any consistent canonical event $J$ fixing $r$ assignments, let its neighbors be those collision events sharing at least one of its source or target endpoints. We claim
```math
\Pr(J\mid \mathcal G)\le \Pr(J)\exp(r/12).
```
Indeed, conditioning on avoidance of the collision events not neighboring $J$ does not increase the probability of $J$. This is the usual canonical injection property, as in [Lu–Székely](https://doi.org/10.37236/981), and can be checked by releasing the pins of $J$ from a uniform draw conditioned on them. To release a pair, take a uniform swap partner in its cluster among the sources not still pinned, including the source being released; the result is uniform given only the still-pinned pairs, by inverting the swap from the new location of the released image. Each new assignment touches a source or an image of $J$. No nonneighbor event can become true during the releases. Therefore avoidance of nonneighbors has at least as high a probability under the unrestricted draw as under the draw conditioned on $J$, which gives the required conditional bound by Bayes. The standard local-lemma induction bounds the conditional probability of avoiding the neighbors, given avoidance of the nonneighbors, below by the product of $1-x_E$ over the neighbors. Taking the reciprocal costs at most $\exp(r/12)$, since the neighbors' total $x_E$ is at most $2r/48$ and $-\log(1-x_E)\le2x_E$. Inconsistent canonical assignments have probability zero.

For a fixed $z$ in $Z$, let $S_z$ be its set of red core neighbors. If $a=0$ they impose no buffer attachment cost, so suppose $a>0$. Write $g(x)=e^{A(x)/a}-1$, which is nonnegative. Expand the product
```math
\exp\left(\sum_{v\in S_z}A(f(v))/a\right)
=\prod_{v\in S_z}(1+g(f(v))).
```
For any subset of $r$ factors in this expansion, condition on the injective assignments of those $r$ vertices. The canonical bound above shows its conditional contribution under $\mathcal G$ is at most $e^{r/12}$ times its unconditioned contribution. In the unconditioned contribution, each cluster samples without replacement. The expected product of its sampled nonnegative weights is at most the corresponding power of the cluster mean, by the symmetric-mean inequality used in the [core sampling argument](https://github.com/1337isnot1337/solved-conjectures/blob/1a768d00054bc3cf251bc7225f0c8ce83147790d/research/bec-mesoscopic-red-colors-smooth-blue-interfaces.md#a-weighted-sampling-bound). The cluster mean of $g$ is at most $(e-1)\bar a/a$ by convexity. Multiplying over the at most $s$ red neighbors, and using $e^{1/12}(e-1)<2$, gives
```math
\mathbb E\left[\exp\left(\sum_{v\in S_z}A(f(v))/a\right)\mid\mathcal G\right]
\le \exp(2s\bar a/a).
```
Thus the probability that the sum exceeds $2s\bar a+6a\log s$ is at most $s^{-6}$, even after conditioning on successful packing. A union bound over red reserve vertices permits one core packing in which all these inequalities hold. In particular this argument does not assume the successfully packed bijections remain uniform or independent.

## Glue the buffer

Freeze the selected core packing. In the [deterministic gluing argument](https://github.com/1337isnot1337/solved-conjectures/blob/548193b47fb05669cfb1eb2fce8cbdc0261ccc0d/research/bec-frugal-attached-blue-buffer.md#glue-by-the-deterministic-switch-rather-than-a-second-local-lemma), the first pivot walk count at a red reserve vertex is now bounded by $2s\bar a+6a\log s+TD$. The first two terms are the actual fixed load of its red core neighbors, and the last controls its red reserve neighbors under any current assignment. The second walk count at a blue buffer cell is at most $T(b+D)$, using the red reserve degree bound even at the preimages of core neighbors. Their sum is strictly below $N$, so each swap removes a collision incident with the buffer and creates none. This packs the remaining vertices while the core stays fixed.

The smooth core and per-cluster mean conditions remain structural assumptions. The published fixed-degree and fixed-slack comparisons and the unverified Kun announcement qualification remain as in the uniform-reserve proof.
