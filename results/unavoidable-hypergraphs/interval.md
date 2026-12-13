# The entire interval immediately below the dense range

Here is a further result on [Chung and Erdős's question](https://people.math.ethz.ch/~sudakovb/unavoidable-hypergraphs.pdf#page=28). Take $`r=q+1`$ fixed and $`n^{r-2}\le e\le n^{r-1}`$. The quantity $`\mathrm{un}_r(n,e)`$ is the largest number of edges in a single simple r-graph H appearing in **every** r-graph on n vertices with e edges. Put
```math
 \lambda=\log_n(n^r/e),\qquad d=2-\lambda,\qquad
 t_j=\frac{\lambda}{r-j},\qquad
 K_j=n^{1-t_j}=(e/n^j)^{1/(r-j)} .
```
For $`q\ge7`$ we prove
```math
 \boxed{\ \mathrm{un}_r(n,e)\asymp_r
 \min\{K_1,\ \max\{K_2,\ n^{d/2}K_3\}\}\ } .
 \tag{1}
```
Constants are uniform over the interval. As e increases the order first follows $`K_2`$, then $`(e/n^{r-2})^{1/2}K_3`$, then $`K_1`$. The transitions are at $`d/2=t_3-t_2`$ and $`d/2=t_3-t_1`$. This covers a full density interval for all sufficiently large fixed uniformities. The unrestricted Question 6.1 includes other densities and smaller uniformities.

* The [upper bound](interval-upper.md) holds for $`r\ge7`$. A sparse random graph forces an ordering in which a vertex has boundedly many earlier neighbours. Polynomial evaluation blocks then give sharp bounds on edges through prescribed positions. Three different restrictions on pairs distinguish the regimes.
* For $`q\ge15`$ the [lower bound](interval-order.md) uses a common branching tree. Its first levels have two possible forms, chosen only from n, e and r. The proof orders the positions of a conditional weight profile. It uses a [closure argument](interval-ends.md) and [selection from five positions](interval-select.md) to control the two ends of the tree.

The [intermediate construction](middle.md) and its [terminal selection lemma](middle-tail.md) cover $`10\le q\le14`$. The [shorter block](seven.md) completes the case $`q=9`$ and gives a further estimate for $`q=8`$. The [six-position continuation](six-after.md) completes $`q=8`$. For $`q=7`$ it proves the order $`K_2`$ through the first transition, where $`d/2\le t_3-t_2`$. The [eight-uniform argument](eight-finish.md) completes this case. See the [additional exact checks](middle_check.py) and [direct tests](branch_check.py).

The [earlier one-centre result](sparse.md) gives a simpler construction over a shorter interval and applies already for $`r\ge7`$. For separate estimates in small uniformities see [five](five.md), [six](six.md) and [seven](uniform-seven.md). In particular, in uniformity six the $`K_2`$ term drops out.
