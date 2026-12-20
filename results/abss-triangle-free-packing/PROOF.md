# A logarithmic packing gain for triangle-free guests

**Written proof, 11 December 2026.** This addresses the last question in [Allen, Böttcher, Skokan and Sudakov, Section 7, arXiv:2607.17808v2](https://arxiv.org/pdf/2607.17808v2#page=16). See the [self-audit](AUDIT.md) and [source record](SOURCES.md). A [Lean proof](AUDIT.md#lean-proof) establishes this theorem and the all-orders extension by a common argument.

**Theorem.** For every sufficiently large integer $d$ and every integer $n\ge 2d^5$, let $H$ and $F$ be simple graphs of order $n$. If $H$ is triangle-free, $\Delta(H)\le d$, and

```math
\Delta(F)\le 10^{-13}n\log(d)/d ,
```

then there is a bijection from the vertices of $H$ to the vertices of $F$ taking no edge to an edge. Logarithms are natural.

Taking $F$ to be the complement of the host gives the minimum-degree assertion with the same constant. This answers the triangle-free question across the source theorem's degree range for all sufficiently large $d$. The order of the gain is sharp by the bipartite example in Theorem 2 of the source. This does not give a constant missing fraction for hypercubes.

## 1. Idea and parameters

Rows are vertices of $H$ and labels are vertices of $F$. We group rows and labels and insist on a bijection within each group. In each round only a small fraction of the rows propose labels. We commit to the conflict-free proposals. To update the other rows' options, we rule out conflicts with **all** proposals, including rejected ones. This allows a product calculation. For adjacent rows, the proposal sets that determine the two updates are disjoint by triangle-freeness.

Two difficulties are keeping a supply of choices on both sides of the bijection and avoiding concentration of that supply in individual entries. We use weights corrected for survival probability, drop entries that grow too large and pay for that loss with a logarithmic potential. An estimate on pairs of columns allows us to choose the proposals with uniform marginal rates throughout. The [completion lemma](COMPLETION.md) takes over once the remaining guest degree is small enough.

Throughout, put

```math
\begin{aligned}
B&=d^3, & K&=d^{1/10000}, & q&=10^{-12}\log(d)/d,
\\ \rho&=d^{-0.01}, & \theta&=d^{-1/8}, & L&=d^{0.02},
\\ \eta&=d^{-0.19}, & \nu&=d^{-0.27}.
\end{aligned}
```

Write $p_t=(1-\theta)^t$ and stop at the first $T$ with $p_T\le\rho$. We have $T\le d^{0.13}$ for sufficiently large $d$, $p_T>(1-\theta)\rho$ and $T\eta\le d^{-0.06}=o(\rho^3)$. All estimates are uniform in $n$.

## 2. Initial partition

Equitably color the square of $H$ with $\lfloor n/B\rfloor$ colors by the Hajnal–Szemerédi theorem. This is possible since the maximum degree of the square is at most $d^2$ and the number of colors is at least $2d^2$. Use the color classes as groups. Each group $A$ has size $B_A$ between $B$ and $2B$. Distinct rows in a group have distance at least three in $H$. Thus there are no edges inside groups, and the edges between any two groups form a matching. Join two groups in an auxiliary graph if an edge of $H$ runs between them. Its maximum degree is at most $2Bd$.

Assign labels bijectively to slots in these groups, with $B_A$ slots in group $A$. We can arrange that each label has at most $q B_A$ forbidden partners in every group $A$ neighboring its own. Here and below, a pair of labels is forbidden when it is an edge of $F$, with indicator $F_{ij}$.

Here are details to allow $n$ arbitrarily large. Take a uniform permutation. A test specifies one slot in some group and the full set of slots of a neighboring group $A$ and fails if the stated count exceeds $q B_A$. Even conditional on fixing the label of any one of the tested slots, a test fails with probability at most $\exp(-\Omega(qB))$. Indeed, expose the single slot first if necessary. At most one neighboring slot has been fixed and the other draws are without replacement from a population of forbidden proportion at most $q/5$ for large $d$. The hypergeometric Chernoff bound applies.

Split a test failure into canonical events specifying the complete injection on its tested slots. Join events sharing a slot or a label. This is a negative dependency graph by the Lu–Székely permutation lemma, since it includes all conflicting pairs. At most $O(B^2d)$ tests involve any given slot. For a fixed label, a test has total probability at most $(2B+1)\exp(-\Omega(qB))/n$ in atoms containing that label, by the conditional estimate. There are at most $2nBd$ tests. Hence the sum of neighbor probabilities at every atom is at most a polynomial in $d$ times $\exp(-\Omega(qB))$. The lopsided local lemma with parameters twice the atomic probabilities gives the partition. Fix it henceforth.

## 3. A round

Let $X_A,I_A$ be the remaining rows and labels in group $A$, with equal size $m_A$. Write $R$ for the set of remaining rows and $N_R(x)$ for neighbors in $H$ belonging to $R$. Subscripts $A(x)$ denote the group of $x$. We sometimes write $I(x)=I_{A(x)}$. Each group has a nonnegative matrix $(w_{xi})$ on $X_A\times I_A$, initially all ones. All positive entries are at most $K$ and compatible with all assignments made so far.

For the moment assume $m_A\ge \rho B/2$ and that the matrices satisfy the fractional matching criterion in [Section 1 of the matching argument](COMPLETION.md). Fix a doubly stochastic matrix $M$ in each group with $M_{xi}\le16w_{xi}/m_A$. All probabilities in a round refer to this fixed state.

Every remaining row $x$ independently proposes no label with probability $1-\theta$ and proposes $i$ with probability $\theta M_{xi}$. Accept a proposal exactly when no other row proposes the same label and no neighbor proposes a forbidden partner. Remove accepted rows and their labels. This extends the partial embedding.

For a cell $xi$, let $S_{xi}$ be the event that none of the proposals from $N_R(x)$ conflicts with $i$. Define

```math
a_{yi}=\sum_{j\in I(y)}M_{yj}F_{ij},\qquad
h_{xi}=\sum_{y\in N_R(x)}a_{yi},\qquad
P_{xi}=\Pr(S_{xi})=\prod_{y\in N_R(x)}(1-\theta a_{yi}).
```

For $y\in N_R(x)$ we have $a_{yi}\le 64Kq/\rho\le L/d$ by the initial partition. Consequently $h_{xi}\le L$, $P_{xi}\ge1-\theta L$ and $-\log P_{xi}\le 2\theta h_{xi}$. Conditional on a given proposal, the chance of a collision is at most $\theta$ by the column sum of $M$. The chance of a forbidden neighbor proposal is at most $\theta L$. Thus **each row and each label** is removed with probability between $\theta(1-\theta(1+L))$ and $\theta$. For a label this follows by summing the disjoint acceptance events at the label.

Define the new weights on the old domain before restricting to the remaining rows and labels. They are

```math
w^{\prime}_{xi}=\frac{w_{xi}}{P_{xi}}\,
\mathbf 1_{S_{xi}}\,\mathbf 1_{w_{xi}/P_{xi}\le K}.
```

Every surviving positive cell is compatible with the newly accepted assignments. The cutoff indicator is deterministic within this round. In particular, changing a proposal only changes an updated row on labels forbidden by the old or new proposal.

Use the potential

```math
g(0)=0,\qquad g(w)=w(1-\log(w)/\log K)\quad(w>0).
```

A nonzero retained weight is at least one, so $0\le g(w)\le w$ on the retained values. Dropping a weight over $K$ can only increase its potential relative to the formula for $g$. Therefore

```math
\mathbb E g(w^{\prime}_{xi})\ge g(w_{xi})-\frac{2\theta}{\log K} w_{xi}h_{xi}.
```

On survival, the potential after scaling by $1/P_{xi}$ is at most $g(w_{xi})/P_{xi}$ because $g(w)/w$ decreases for positive $w$. If the cutoff applies, the new potential is zero and the bound still holds. Thus if the cell is also required to retain its row **or** its label, the expected potential, counted as zero on that removal, is at least

```math
(1-\theta)g(w_{xi})-\frac{2\theta}{\log K} w_{xi}h_{xi}
-O(\theta^2 L K).
```

This last bound only uses the upper bound $\theta$ on the removal probability.

## 4. Two product estimates

For an edge $xy$ of the remaining guest, take $i\in I(x)$ and $j\in I(y)$. In a sum of products of these two updated weights we will require that either

- the labels $i,j$ both remain, or
- the rows $x,y$ and the label $j$ all remain.

Denote the chosen requirement by $D$ and its number of objects by $s$, respectively 2 or 3. Then

```math
\mathbb E[\mathbf 1_D w^{\prime}_{xi}w^{\prime}_{yj}]
\le w_{xi}w_{yj}\big(1-s\theta+O(\theta^2L)\big).
```

To see this, omit the two deterministic cutoffs for an upper bound. The survival events $S_{xi},S_{yj}$ are independent, because **the open neighborhoods of the endpoints of a guest edge are disjoint**. In particular the product before imposing $D$ has mean $w_{xi}w_{yj}$. We give the details on interactions with removal, as removal is not independent of the weights.

For each of the $s$ objects, the probability that it is removed but one of the two cells fails survival is $O(\theta^2L)$. Indeed, sum over possible proposals witnessing the removal. Failure caused by any different proposer costs at most $2\theta L$ conditional on a particular proposal, and the sum of proposal probabilities for an object is $\theta$. For failure caused by the witness itself, a specified row has probability at most $\theta L/d$ of proposing a forbidden partner of the other cell. For a specified label, the only possible offending proposer is the unique neighbor of the opposite row in that label's group, since the groups have matching cross edges. The cost is at most $32\theta K/(\rho B)$. These bounds are $O(\theta^2L)$.

The probability of simultaneously removing two of the objects is at most $\theta^2+32\theta K/(\rho B)$ by separating distinct proposers from a single proposal witnessing both a row and a label removal. By the first two terms of inclusion-exclusion, on the joint survival event we lose probability at least $s\theta-O(\theta^2 L)$ to removals. Dividing by $P_{xi}P_{yj}\le 1$ proves the estimate.

The other product has a common row $x$ and two columns $i,k$ in its group, which may coincide. Put

```math
u_{xik}=\sum_{y\in N_R(x)}\sum_{j\in I(y)} M_{yj} F_{ij}F_{kj}.
```

Then

```math
\mathbb E[\mathbf 1_{\{x\text{ remains}\}}w^{\prime}_{xi}w^{\prime}_{xk}]
\le w_{xi}w_{xk}\big(1-\theta+2\theta u_{xik}+O(\theta^2L)\big).
```

Again omit the cutoffs. For each neighbor $y$, let $v_y$ be its inner sum in $u_{xik}$. The ratio of joint to separate survival probabilities contributed by this neighbor is

```math
\frac{1-\theta(a_{yi}+a_{yk}-v_y)}
{(1-\theta a_{yi})(1-\theta a_{yk})}
\le 1+\frac{\theta v_y}{(1-\theta)^2}.
```

As $u_{xik}\le L$ and $\theta L=o(1)$, multiplying gives at most $1+2\theta u_{xik}$. The proposal of $x$ is independent of both survival events. If $x$ proposes, rejection costs at most $\theta^2(1+L)$ in unconditional probability. Explicitly, the normalized contribution from no proposal is at most $(1-\theta)(1+2\theta u_{xik})$ and the normalized contribution from rejection is $O(\theta^2L)$, since $P_{xi}P_{xk}\ge (1-\theta L)^2$.

## 5. Statistics and their recurrences

All denominators in this section use original sizes. Define

```math
\begin{aligned}
s_A&=m_A/B_A,&
f_{iA}&=\frac{\sum_{j\in I_A}F_{ij}}{q B_A},&
k_x&=|N_R(x)|/d,
\\ r_x&=\frac{1}{B_{A(x)}}\sum_{i\in I(x)}g(w_{xi}),&
c_i&=\frac{1}{B_A}\sum_{x\in X_A}g(w_{xi}),&
C_{ik}&=\frac{1}{B_A}\sum_{x\in X_A}w_{xi}w_{xk}.
\end{aligned}
```

In $f_{iA}$, take all original labels $i$ in groups neighboring $A$. In $c_i,C_{ik}$, take remaining labels in group $A$. For a remaining edge $xy$, and for any group $A$ and $i\in I_A$, respectively, define

```math
\begin{aligned}
D_{xy}
&=\frac{1}{q B^2}
\sum_{i\in I(x),\,j\in I(y)} w_{xi}w_{yj}F_{ij},
\\ J_{Ai}
&=\frac{1}{d q B^2}
\sum_{x\in X_A} \sum_{y\in N_R(x)}
\sum_{j\in I(y)}w_{xi}w_{yj}F_{ij}.
\end{aligned}
```

Initially $s_A,r_x,c_i,C_{ik}$ are one, $f_{iA},k_x$ are at most one and $D_{xy},J_{Ai}$ are at most four. In $J_{Ai}$ the fixed column $i$ is tested against the neighborhoods of the different rows of $A$.

Primes indicate values after a round. For probability estimates evaluate each queried statistic even when its fixed indices disappear, using the weights on the old domain. Only summation indices are restricted to remaining objects. Thus, for example, $`D^{\prime}_{xy}`$ restricts the two labels, and $`J^{\prime}_{Ai}`$ restricts the two rows and the summed label. Only the estimates for surviving fixed indices are needed.

There is a choice in every round satisfying **all** the following bounds, as long as the hypotheses at the start of Section 3 hold.

```math
\begin{aligned}
|s^{\prime}_A-(1-\theta)s_A|&\le\eta,&
f^{\prime}_{iA}&\le(1-\theta) f_{iA}+\eta,&
k^{\prime}_x&\le (1-\theta)k_x+\eta,
\\ D^{\prime}_{xy}&\le (1-2\theta)D_{xy}+\eta,&
J^{\prime}_{Ai}&\le (1-3\theta)J_{Ai}+\eta,
\\ C^{\prime}_{ik}&\le(1-\theta)C_{ik}+\eta+G_{ik},&
G_{ik}&=\frac{2\theta K^2}{B_A}\sum_{x\in X_A}u_{xik},
\\ r^{\prime}_x&\ge(1-\theta)r_x-\eta-
\frac{2\theta}{B_{A(x)}\log K}\sum_{i\in I(x)}w_{xi}h_{xi},
\\ c^{\prime}_i&\ge(1-\theta)c_i-\eta-
\frac{2\theta}{B_A\log K}\sum_{x\in X_A}w_{xi}h_{xi}.
\end{aligned}
```

Indeed, except for $`k^{\prime}_x`$, take expectations using Section 3 for the linear and potential estimates and Section 4 for products. The supports in $D$ and $J$ have at most $4qB^2$ and $4dqB^2$ summands with $F_{ij}=1$, respectively. Hence the normalized error terms are $O(\theta^2 L K^2)=o(\eta)$. The [one-round concentration proof](CONCENTRATION.md) gives simultaneous errors $o(\eta)$ relative to the expectations and a direct bound for $`k^{\prime}_x`$.

For each fixed $i$, the extra term in the product estimate is small on average over $k$. Indeed,

```math
\begin{aligned}
\frac1{B_A}\sum_{k\in I_A}G_{ik}
&\le 2\theta K^2 d\cdot \frac{32K}{\rho B}\cdot
\frac{(2qB)^2}{B_A}
\\ &=O(\theta K^3 d q^2/\rho)=o(\eta).
\end{aligned}
```

Here $i$ has at most $2qB$ forbidden partners $j$ in a neighbor group, and each such $j$ has at most $2qB$ forbidden partners $k$ back in $A$.

## 6. Closing the induction

At time $t\le T$ put $p=p_t$. Whenever the recurrences held up to this time, iteration gives

```math
\begin{aligned}
|s_A-p|&\le t\eta,& f_{iA},k_x&\le p+t\eta,
\\ D_{xy}&\le 4p^2+t\eta\le5p^2,&
J_{Ai}&\le 4p^3+t\eta\le5p^3 .
\end{aligned}
```

We used $1-s\theta\le(1-\theta)^s$ for $s=2,3$ and $T\eta=o(\rho^3)$. Consequently $m_A\ge p B/2$ and $m_A\ge\rho B/2$ for sufficiently large $d$.

Using $M_{yj}\le 32 w_{yj}/(pB)$, the two loss sums for the potential are now bounded as follows.

```math
\begin{aligned}
\frac{1}{B_{A(x)}}\sum_{i\in I(x)}w_{xi}h_{xi}
&\le \frac{32}{p B^2}\sum_{y\in N_R(x)} q B^2 D_{xy}
\le 320 p^2 d q ,
\\ \frac{1}{B_A}\sum_{x\in X_A}w_{xi}h_{xi}
&\le\frac{32}{p B^2} d q B^2 J_{Ai}
\le 160 p^2 d q .
\end{aligned}
```

The first estimate uses $|N_R(x)|\le 2pd$. Dividing the potential recurrences by $p_{t+1}$ and summing, each of $r_x/p,c_i/p$ is at least

```math
1-\frac{T\eta}{p_T}
-\frac{640dq}{(1-\theta)\log K}\sum_{\ell=0}^{T-1}\theta p_\ell
\ge 0.995
```

for sufficiently large $d$, since the sum is at most one and $dq/\log K=10^{-8}$. As $g(w)\le w$ and $s_A/p=1+o(1)$, every remaining row and column of weights has mean at least $0.98$.

For the column products, summing positive parts and using the bound on $G$ gives

```math
\frac1{B_A}\sum_{k\in I_A} (C_{ik}-p)_+\le 2t\eta.
```

Indeed the left side starts at zero, dropping indices only decreases the sum, and each round adds at most $2\eta$. Normalizing the products and the average by the current size, as in the matching criterion, gives

```math
\frac1{m_A}\sum_{k\in I_A}
\left(\frac{C_{ik}}{s_A}-1\right)_+
\le \frac{3t\eta}{s_A^2}
\le 0.001
```

for sufficiently large $d$. This proves the fractional matching criterion again. It also holds initially, so induction supplies every round.

At time $T$, the remaining maximum degree is at most $2d^{0.99}$. The forbidden fraction from a label $i$ into a neighboring remaining group is $q f_{iA}/s_A\le 4q$. All the other hypotheses of the [completion lemma](COMPLETION.md) have just been proved. Its bijections use only positive entries, so are compatible with the accepted assignments in every earlier round. They avoid every remaining conflict and complete the proof.
