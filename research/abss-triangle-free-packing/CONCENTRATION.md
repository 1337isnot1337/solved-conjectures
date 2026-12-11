# Simultaneous estimates in one round

This proves the concentration assertion used in [Section 5 of the proof](PROOF.md). Fix the current state and the fractional matchings. The only random variables are the independent proposals, one per remaining row. We use the notation of the proof, in particular $B=d^3$.

We will use two descriptions of the residual sets. A row is *provisionally retained* if it makes no proposal and a label is provisionally retained if no row proposes it. These sets are contained in the actual remaining sets. Their sizes need not agree. For every primed statistic $Z^{\prime}$ of Section 5, let $\widehat Z$ use provisional retention for its summation indices. In both cases use the very same updated weights on the old domain. Fixed query indices are unrestricted, as in the proof.

## 1. Concentration with provisional retention

Changing a single proposal at $z$ changes the provisional retention of at most one row and two labels. It can change weights only in rows neighboring $z$, and in any one of those rows on at most $4qB$ labels. Indeed, the nonzero value of a cell and the decision whether to cut it off are specified before the proposals. Changes require a label forbidden by the old or new proposal. The weights and potentials are bounded by $K$.

For a provisional statistic take a vector of bounded differences, one coordinate per independent proposal. We show its Euclidean norm is $O(d^{-0.45})$. We may separate changes of different factors in a product, using the triangle inequality for these norms. For instance, we can first vary the retention indicators with weights fixed, then vary the weights with the new indicators fixed. The bounds are uniform over the factors held fixed.

**Group counts and column statistics.** For $\widehat s_A,\widehat f_{iA}$ only the at most $2B$ proposals within $A$ matter and the effect of one is $O(1/(qB))$. For $\widehat c_i,\widehat C_{ik}$ at most $2B(d+1)$ coordinates matter. Each affects at most one row of weights in $A$, because a vertex has at most one neighbor there. Its effect is $O(K^2/B)$. The respective norm bounds are

```math
O\left(\frac{1}{q\sqrt B}\right),\qquad
O\left(K^2\sqrt{\frac dB}\right).
```

**Row potentials and the edge statistic.** For $\widehat r_x$ or $\widehat D_{xy}$, changes to label retention in a queried group affect at most two labels per proposal. Each contributes at most $O(K^2/B)$ after normalization, since for the edge statistic a label has at most $2qB$ forbidden partners in the opposite group. Only $4B$ coordinates need consideration for these indicators. Weight changes involve at most $2d$ coordinates and affect at most $4qB$ entries per queried row. For the edge statistic, each such entry is paired with at most $2qB$ entries on the opposite side before division by $q B^2$. The resulting norm bound is

```math
O\left(\frac{K^2}{\sqrt B}+\sqrt d\,qK^2\right).
```

**The statistic $\widehat J_{Ai}$.** First vary the provisional retention indicators of the summed labels $j$. For each fixed oriented edge $xy$ with $x\in X_A$ the contribution before including the factor $1/(dB)$ has the form of a sum over one group with coefficients bounded by $K^2/(qB)$. Thus each such contribution has norm bound $O(K^2/(q\sqrt B))$ before that factor. There are at most $2Bd$ oriented edges. The triangle inequality gives at most twice this bound for the combined term, regardless of overlap.

For changes of weights and row indicators, only $O(Bd^2)$ coordinates matter. These are the two endpoints of each oriented edge and their neighbors. One coordinate affects weights or provisional row indicators at at most one row in $A$ and at most $d+1$ rows outside $A$. A row in $A$ starts at most $d$ oriented edges. Each outside row ends at most **one** of them, by the distance condition in $A$. Thus only $O(d)$ edge contributions are affected. Each is bounded by $2qB K^2$ before division by $dqB^2$. The total norm bound for this statistic is therefore

```math
O\left(\frac{K^2}{q\sqrt B}+\sqrt{Bd^2}\frac{K^2}{B}\right).
```

Finally $\widehat k_x$ involves at most $d$ indicators of range $1/d$. All the norm bounds above are $O(d^{-0.45})$. McDiarmid's bounded differences inequality bounds the chance of deviation from the mean by more than $\nu=d^{-0.27}$ by $2\exp(-\Omega(d^{0.36}))$ for each statistic.

## 2. Rejections within a group

Write $\gamma=d^{-0.21}$. For a fixed group $A$ consider a test set $U$ of labels, either all of $I_A$ or the forbidden partners there of any original label in a neighboring group. Put $b_U=B$ or $qB$, respectively, so $|U|\le 2b_U$. Count rejected proposals from $X_A$ to $U$ with multiplicity. Their expected number is at most

```math
|U|\theta^2(1+L)=o(\gamma b_U)
```

by the conditional rejection estimate and the column sums in Section 3.

To concentrate this count, group together for each row in $X_A$ its own proposal and the proposals of all its neighbors. These tuples are independent, since distinct rows of $A$ have distance at least three. The count is a function of the tuples. They specify each row's proposed label and whether it has a conflicting neighbor. Collisions are then determined by the proposed labels within the group. Changing a tuple can affect the count by at most three. Besides the row itself, only a unique other proposer at the old label or a unique other proposer at the new label can change collision status. By bounded differences the probability of exceeding $\gamma b_U$ is at most

```math
\exp(-\Omega(\gamma^2 b_U^2/B))\le\exp(-\Omega(d^{0.5})).
```

In particular we can control differences between provisional and actual label retention even on each of the smaller forbidden sets.

## 3. Proposals and rejections around one row

For a fixed row $x$, write $U=N_R(x)$. With failure probability at most $\exp(-\Omega(d^{0.3}))$, the following two facts hold.

1. The number of proposals in $U$ is at least $\theta|U|-d\nu$.
2. There are at most $4d^{0.79}$ rejected proposals in $U$.

The first follows from Hoeffding's inequality for at most $d$ independent indicators. To prove the second, first count proposals involved in a collision. The vertices of $U$ lie in distinct groups, hence collision events for these rows depend on disjoint sets of proposals. Each has probability at most $\theta^2$. By the Chernoff bound the count exceeds $d^{0.79}$ with probability $\exp(-\Omega(d^{0.79}))$, since $d\theta^2=d^{0.75}$.

For the other type of rejection, first expose all proposals outside $U$. As $H$ is triangle-free, all neighbors of every $y\in U$ are outside $U$. The number of incidences from $U$ to rows that have proposed is at most $2\theta d^2$ except with probability $\exp(-\Omega(\theta d))$. Indeed, the count divided by $d$ is a sum of independent proposal indicators with coefficients in $[0,1]$ and expectation at most $\theta d$. Apply the exponential moment bound for a sum of independent variables in $[0,1]$.

Conditional on any such good exposure, the events that $y\in U$ proposes a label conflicting with an exposed neighbor are independent across $y$. Each exposed incidence contributes at most $\theta L/d$ to the conditional probability by the bound for $a_{yi}$ in Section 3 of the proof, with the roles reversed. Their total conditional expectation is at most $2\theta^2 d L=2d^{0.77}$. Another Chernoff bound gives the second fact by a union bound with the collision estimate.

## 4. Comparing the two descriptions

For any given row the probability of being provisionally omitted but retained is at most $\theta^2(1+L)$. The same is true for a label by summing over possible rejected proposals to it. Thus for every statistic

```math
|\mathbb E Z'-\mathbb E\widehat Z|=O(\theta^2 L K^2)=o(\eta).
```

Indeed each summand uses at most three retention indicators, and the product of weight or potential factors is bounded by $K^2$. The number of possible summands is at most four times the normalization denominator, counting only pairs where $F_{ij}=1$ when that indicator occurs.

When all the rejection estimates above hold, we also have

```math
|Z'-\widehat Z|=O(\gamma K^2)=o(\eta).
```

Here are the charges for this deterministic comparison.

- At most $\gamma B$ rows and $\gamma B$ labels are restored per group. For the forbidden count $f_{iA}$ at most $\gamma qB$ labels are restored. This gives the claimed bound for the linear, potential and column-product statistics. In $D_{xy}$ a restored label has at most $2qB$ opposite partners.
- For $k_x$, at most $4\gamma d$ proposals are restored by Section 3.
- For $J_{Ai}$, at most $\gamma B$ restored $x$ start at most $\gamma Bd$ oriented edges. For each of the at most $2B$ starting rows at most $4\gamma d$ neighbors $y$ are restored. Each such edge carries at most $2qB K^2$ before division by $dqB^2$. For a fixed oriented edge at most $\gamma qB$ forbidden labels $j$ are restored by Section 2, each with weight product at most $K^2$.

In particular the provisional concentration estimates suffice with total error $o(\eta)$. For $k_x$ we may use $\mathbb E\widehat k_x=(1-\theta)k_x$ directly.

## 5. Simultaneous choice

Root each requirement at the group of its fixed row, label or edge endpoint, choosing $A$ for group statistics. Include the group and neighborhood requirements of Sections 2 and 3. The proposals needed by each condition are confined to groups within distance at most three of its root in the auxiliary graph. For the neighborhood rejection estimate, even the possible collision partners of a neighbor lie in that neighbor's group. There are at most a polynomial in $d$ conditions at any group, since group sizes are at most $2B$ and the auxiliary degree is at most $2Bd$.

Combine all failures with one root into a single bad event. A dependency graph joins roots at distance at most six, of degree at most a polynomial in $d$. The individual probabilities are bounded by a polynomial times $\exp(-\Omega(d^{0.3}))$. The symmetric Lovász local lemma gives a choice with no failures. This argument is conditional on any fixed admissible state at the start of one round. It requires no independence between successive rounds.
