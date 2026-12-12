# Charging successive losses by reciprocal density

**Proposed strengthening of the four-clique bound, 12 December 2026.** For some fixed $c>0$ and all sufficiently large $t$,

```math
 r(4,t)\ \ge
 \ c\,\frac{t^3}
 {(\log t)^2(\log\log t)^3(\log\log\log t)^3}.
 \tag{1}
```

The [earlier exponent](scale-budget.md) $9/2$ on the double logarithm can thus be reduced to three with a factor involving the triple logarithm. The [constant-factor question](https://github.com/1337isnot1337/solved-conjectures/issues/1531) remains open. We give the changes to the argument, including the costs for the new schedule. The underlying construction, marking and geometric inputs have the same [source and dependency boundary](sources.md).

## 1. Parameters and the role of the partition

Use the notation of [the four-clique proof](scale-budget.md) and [its tree estimate](pivot-tree.md). The new parameters are

```math
 \sigma=\log q,\quad Y=\log\sigma,\quad Z=\log Y,\quad
 \lambda\to\infty,\quad \lambda\le Z,\quad
 \kappa=YZ\lambda^{12},\quad k=\lfloor q\sigma\kappa\rfloor .
```

As previously use $K=DY$, $P=\lambda K$, $m=\lceil q K\lambda^4\rceil$, $T=\lceil qK\lambda^2\rceil$ and the same schedule $`D'=C_*+D/\lambda`$, starting at $1+3\sigma/\kappa$ and stopping at $`D\le2C_*`$. The new upper endpoint for $K$ is $C\sigma/(Z\lambda^{12})$. In particular $\lambda^2K=o(\sigma)$.

The former tree argument marks intervals where the number of donors is small, and bounds the number of marked intervals at each remaining point. Here we weight a whole tree of intervals by reciprocal density. For any one interval, the sum charged to it by deletions at different steps is bounded by a harmonic sum. To make this precise the **same boundaries** must work as the labels move. We choose the boundaries once as sufficiently fine scales become available, with small margins empty of surviving targets. A second tree, the tree of actual tests, is rebuilt at each step.

## 2. Stable cells

Use the block labels $b_i$ on the open classes, with integer and special states treated as boundary states, as in Section 5 of the four-clique proof. At any step $s$ the remaining possible movement, up to any future prospective label along a surviving slot, is at most

```math
 B_s=C_1\lambda^2 K_s
```

for a fixed large $C_1$. The subscript denotes the step. This is a deterministic bound on the path length in the space obtained by identifying the three integer multiples of $\sigma$. A prospective label need only be considered at slots passing the block and retained-probability conditions there.

Keep separate rooted partitions of $[\sigma,2\sigma]$ and $[2\sigma,3\sigma]$. A cell $I$ is an interval of length $l_I$. Use a fixed convention for points on boundaries. At step $s$, split every current leaf of length at least $100Y^2 B_s$ and repeat on its children until every leaf is shorter. Split inside the middle third. Each new cut is kept in all later steps. Children have lengths between one third and two thirds of the parent length. The whole resulting forest has depth $O(Y)$ and the sum of lengths over all its cells, internal ones included, is $O(\sigma Y)$.

At creation of a cut in $I$ choose its location so the number of current usable blocks with labels within $2B_s$ of it is at most $12 B_s/l_I$ times the number in $I$. Indeed the expected count for a uniform cut in the middle third satisfies this bound, and the margin lies in $I$. Drop targets at every block in that margin. This costs $O(k/Y^2)$ per step. To see this, sum using the entire usable list before the cuts. Along the chain through any one block label the sum of $B_s/l_I$ for new cuts is at most a constant times its last term by geometric decrease of lengths. That term is at most $1/(100Y^2)$. The same bound applies when there are no new cuts.

Once created, a cut cannot be crossed by any surviving label within that open class by moving across the cut directly. A surviving prospective label at its creation either was safely outside the margin or was in a different class. In the latter case the cut is at distance at least $l_I/3>B_s$ from the boundary state. Although it is possible to move via the identified endpoints, this cannot bring a slot from outside into an interior cell of length much greater than the remaining movement and with large enough endpoint margins.

More explicitly, call a cell eligible at step $s$ if it exists, $l_I\ge 10 B_s$ and its distance to either endpoint of its root interval is at least $l_I$. A slot surviving step $s$ that is subsequently counted in $I$ must already have had its step-$`s`$ prospective label in $I$. Otherwise the path from that label to the later one, of length at most $B_s$, cannot have visited the identified endpoints and must cross a boundary of $I$. At the creation step of that boundary, the slot could not have been within the deleted margin. Its entire movement from creation was too small to reach the cut from outside the margin. Formally, concatenate shortest paths between successive labels. A path reaching a cut after its creation would give distance at most the movement budget at creation to that cut. The cut is farther than this from the endpoints, so the label at creation would have been in the deleted margin of the same root. This proves the claim. It applies to the regular open blocks used as targets. A block used only as a donor need not survive.

## 3. A bound at every live label

For each currently eligible cell $I$, count **all** usable blocks with labels there before any partition deletions. Call this count $M_I$ and for positive count put

```math
 r_I=\frac{k l_I}{\sigma m M_I}.
 \tag{2}
```

Empty cells are ignored. Costs refer to the current step and counts are allowed to change. At a label take the sum, including ancestors, only over eligible cells containing that label. A block loses its targets under either of the following conditions.

* Some such $r_I>Y\lambda$.
* The sum of the $r_I$ in $[1,Y\lambda]$ exceeds $Y Z\lambda$.

At all other live labels the sum of the $r_I$, including those smaller than one, is $O(YZ\lambda)$ by the depth bound.

The total loss from these two rules over **all steps** is $O(k/\lambda)$. First fix a cell $I$. If the first rule ever applies there, at its first application there are at most $k l_I/(\sigma Y\lambda)$ current slots in those blocks. By Section 2 all later slots deleted there are drawn from this same collection. Summing over the forest gives $O(k/\lambda)$ for the first rule.

For the second rule charge a deleted slot the current $r_I$ for every contributing cell. Break $[1,Y\lambda]$ into dyadic ranges $[a,2a)$, truncating at the upper endpoint. In the first step for which $I$ contributes in such a range, the number of slots there is at most $k l_I/(\sigma a)$. Again all later deletions charged to this cell in that range come from these slots. Thus the charge summed over the range is at most $2k l_I/\sigma$. There are $O(\log(Y\lambda))=O(Z)$ ranges. Summing over cells bounds the total charge by $O(kYZ)$, while each deletion costs at least $YZ\lambda$. This proves the loss bound, even when the counts or their ratios fluctuate. As in the earlier proof we count only genuinely deleted slots, and no deletion is counted twice within a single cell and range.
## 4. Using the cells to choose representatives

Run Sections 2, 3 and 5 of the [tree construction](pivot-tree.md) with the new live blocks, leaving all usable representatives available as donors. The standard cost for a node of interval length $G$ is $O(qP(G+K))$. Pay it at terminal and gap nodes, at every node within $C_2 G$ of one of the five thresholds $\sigma,3\sigma/2,2\sigma,5\sigma/2,3\sigma$, and at nodes with

```math
 G\le C_3 Y^2 B_s .
```

Here $C_2$ is sufficiently large for the [variance estimate](local-pairs.md) and $C_3$ a sufficiently large fixed constant. As before the sum of $G+K$ over terminal, gap and near-threshold nodes is $O(\sigma)$. The small lengths now have $O(1+\log(Y^2\lambda^2))=O(Z)$ comparable scales down to $100K$. Thus these standard cases together cost $O(qP\sigma Z)$, whether or not the upper cutoff for the small lengths exceeds the root length.

Every remaining node lies in a single open band and has a label carrying targets in its central fifth. Along the chain through that label in the stable partition take the first cell $I$ with $l_I\le G/32$. There is such a cell since all current leaves have length less than $100Y^2 B_s$. The root has length $\sigma$, and $G\le2\sigma$, so the selected cell satisfies

```math
 G/96\le l_I\le G/32 .
 \tag{3}
```

It lies strictly in the middle half of the node, is eligible, and contains a live label. Its full set of $M_I$ representatives is available by the time and label order invariant in Section 3 of the tree construction. By (2), the first deletion rule and the parameters,

```math
 M_I\ge\frac{k G}{96\sigma mY\lambda}
 \ge c\,\frac{G Z\lambda^7}{D Y}.
 \tag{4}
```

This tends to infinity uniformly in the cases needing it, since $G\ge C_3 Y^2B_s$. For these representatives let $\bar z_I$ be the average of $z_i$ in (8) of the four-clique argument. Choose the two closest values of $u_i$ among those with $z_i\le2\bar z_I$, placing the pair in chronological order. Their $u_i$ lie in an interval of length $O(G)$ by $|u_i-b_i|\le CK$. Thus

```math
 h_{ij}=1+z_i+z_j+|u_i-u_j|
 \le C(\bar z_I+G/M_I)=O(K).
 \tag{5}
```

The last bound follows from (4) and $z_i\le K/C_1'$ with a fixed constant $C_1'$ from usability. The variance estimate therefore applies exactly as in the many-representative case of [the tree argument](pivot-tree.md). The pair costs at most

```math
 C q\lambda G(\bar z_I+G/M_I).
 \tag{6}
```

This construction uses an actual live point to select a cell, but averages the deficits over **all** representatives in it. The distinction matters in summing (6).

## 5. Two sums for the cost

Call each cell used for (6) a charged cell. In this step a cell is charged only $O(1)$ times. The charging nodes strictly contain it, are nested, have lengths comparable to it by (3), and contract by at least a fixed factor. For any coordinate $x$ in the root interval,

```math
 \sum_{\substack{I\ {\rm charged}\\ x\in I}} r_I\le C YZ\lambda .
 \tag{7}
```

Indeed the cells in the sum are nested. Take a live label in the smallest of them. That label belongs to every cell of the sum. The two deletion rules give the asserted bound there. This proves (7) even if $x$ itself is a deleted block label or has no representative at all.

Sum the part involving $\bar z_I$ in (6), leaving out $C q\lambda$ temporarily. By (2), (3) and (7),

```math
 \begin{aligned}
 \sum_{\rm nodes}G\bar z_I
 &\le C\frac{\sigma m}{k}\sum_i z_i
                  \sum_{\substack{I\ {\rm charged}\\ b_i\in I}} r_I
 \\ &\le C\frac{\sigma m}{k} YZ\lambda\sum_i z_i.
 \end{aligned}
```

By the information estimate for representatives its expectation is $O(\sigma DYZ\lambda)$. For the other part integrate (7) over the axis to get

```math
 \sum_{\rm nodes}\frac{G^2}{M_I}
 \le C\frac{\sigma m}{k}\sum_{I\ {\rm charged}} l_I r_I
 \le C\frac{\sigma m}{k}\sigma YZ\lambda
 \le C\sigma DYZ\lambda.
```

Here $\sigma m/k=O(D/(Z\lambda^8))$. The two sums together cost $O(q\sigma DYZ\lambda^2)$ in expectation. Including the standard cases, this is $O(kD/\lambda^3)$ with room to spare. The stable partition only guides the encoder. The decoder is given the actual tests and the same type of masks and pivot indices as before, so continuous boundaries do not have to be transmitted.

## 6. Rechecking the iteration

The other parts of the [four-clique proof](scale-budget.md) continue to apply. Here are the changes to the largest terms.

* The full sparse-pair estimate uses $P=\lambda K=o(\sigma)$ and $Y=o(P)$. The moment order is at least $cZ\lambda^{11}$, so the [fixed-batch checks](sparse-pairs.md) apply, including the bound $O(p\log\sigma)=o(pP)$ on the logarithm of the certificate count. The interior argument uses the same local estimate as before.
* The number of blocks is at most $\sigma^2$, the exposure fraction is $O(\lambda^{-2})$, and $q\lambda^2 D/T\le1/Y$. The endpoint and bin losses divided by $k$ are $O(m\sigma/(Kk))=O(1/(YZ\lambda^8))$.
* For the band at $2\sigma$ the old guard width $w_0=\lceil q\sigma\lambda^4/m\rceil$ is now at least $c Z\lambda^{12}$. The block count is at most $C\kappa w_0$. The union bound $C\kappa w_0 e^{-cw_0}=o(1/Y)$ holds since $\log \kappa=O(Z)$ and $w_0/Z\to\infty$. The loss $O(m w_0/k)$ is $O(1/(YZ\lambda^8))$.
* The new domains have $\Delta'\le C P$ and $\Delta'/\kappa=O(D/(Z\lambda^{11}))$. The expected cost of a step is $O(k)+O(kD/\lambda^3)$ as before. Hence the same deterministic schedule works. Its $o(Y)$ steps lose $O(k/Y)$ in expectation per step from the earlier estimates, $O(k/Y^2)$ per step from cut margins, and $O(k/\lambda)$ **in total** from the two rules of Section 3.

Thus the expected final length is at least $k/2$, with bounded $D$, contradicting the same entropy inequalities (2) and (5) in the four-clique proof. Apply its diagonal removal of $\lambda$ to the ratio of minimum independence number to $q\sigma Y Z$. A prime of order $`t/(\log t\,(\log\log t)(\log\log\log t))`$ with sufficiently small leading constant now gives (1).

This is a written candidate proof. In particular the nested-cell accounting relies on the label stability of the preceding argument and the two sums rely on pointwise control at the **same** live label in the smallest charged cell. The [finite tests](check_scales.py) exercise the bookkeeping only. The logarithmic losses still leave the constant-factor target open.

## Self-review and checks

I checked the two accounting arguments in different orders. For the deletion bound fix a cell and the first step when the relevant ratio range occurs, charging only deleted slots that were present then. For the cost bound fix one step and a point, then bound the ratios in the chain of charged cells containing that point using the live witness of its smallest member. This second witness need not be the point under consideration. The use of all available representatives, including donors that do not carry targets, is permissible only because of this last comparison.

Running `python3 check_scales.py` with assertions enabled checks 147,182 pairs of a count sequence and an occupied dyadic range. Eighty seeded examples with seven nested stages gave 13,593 cell visits, 2,499 deletions under the first rule and 17,950 under the second. Coordinates may change within active leaves, and extra unused donors may change the denominator. The script checks the weighted count and chain inequalities on these finite examples. It does not establish the geometric or probabilistic estimates. The [earlier review](scale-review.md) still applies to the unchanged steps. There has been no independent review or Lean verification of (1).
