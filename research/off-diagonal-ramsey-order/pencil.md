# A fixed moment estimate for masked pencils

This calculation supports the [iteration](pilot.md) under the [parameter assumptions](masked-rows.md#2-reduction-of-parameters-and-validation). We first prepare the sets and isolate directions that would otherwise cause large correlations. At a fixed center most terms can be summed by a moment argument. For the others we use concentration after conditioning on just one line at a time.

## 1. Geometry

Use the near-balanced case of [Section 3](masked-rows.md#3-reduction-to-near-balance). In dimension three neither hidden set has a plane containing $.02$ of it. Write $A$ for either hidden set. Apply the following preparation to both sets independently, writing $A_0$ for the retained set with $n=|A_0|\ge |A|/2$. Throughout both preparations, for large $q$,

```math
 q^{(j+1)/2-3\epsilon}\le n\le q^{(j+1)/2+3\epsilon},\quad
 B=q^j/n,\quad D=q^{j-1},\qquad \epsilon=10^{-7}.
```

In dimension two keep the whole set. In dimension three greedily take the plane richest in the remaining points while it has at least $q^{1.6}$ points. Stop upon capturing at least half the set or running out of planes of this size. In the first case keep the captured prefix partitioned into cells by first membership in these planes. In the second keep the residual with no cells. As in [OAI Proposition 3.5](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Sharp-Logarithmic-Exponents-for-Fixed-Off-Diagonal-Ramsey-Numbers-September-24-2026/build/sections/02-geometry.tex#L322-L437), there are at most $q^{.41}$ cells, each of size at most $.04n$, with nonincreasing sizes. The ordered planes, their cell sizes and $n$ take $O(q)$ bits.

At a point $z$, let $O_z$ be the cell of the first listed plane containing $z$, empty if none. Write $f_z=|O_z|/n$ and $`X_z=A_0\setminus(O_z\cup\{z\})`$. Thus in the cell case $z\in A_0$ implies $z\in O_z$. For any hyperplane $H$ put $\lambda_H=q|H\cap A_0|/n$. The exceptional family $\mathcal E$ consists of those with $|\lambda_H-1|>.1$ or with $`\bigl|q\,|H\cap C|/n-|C|/n\bigr|>.02`$ for some cell $C$. Write

```math
 v_H=q|H\cap X_z|/n,\qquad
 \delta_H=v_H-(1-f_z)
```

for hyperplanes through $z$, called its pencil. On typical hyperplanes (outside $\mathcal E$) we have $.75\le v_H<2$ and $|\delta_H|\le.18$.

Fix even integers $p=10^6,R=10^{12}$, set $\xi=P/(100R)$. We call centers regular when

```math
 |\{H\in\mathcal E:z\in H\}|+
 \sum_{H\ni z,\ H\notin\mathcal E}\delta_H^2
 \le C B e^\xi
 \tag{1}
```

and in dimension three they have at most $q^{.04}$ rich directions as defined below. All but $o(n)$ ambient points are regular.

For (1), [incidence variance](masked-rows.md#2-reduction-of-parameters-and-validation) gives $\sum_H(\lambda_H-1)^2\le CqB$ and the same estimate times $|C|/n$ for the normalized count of each cell centered at $|C|/n$. Thus

```math
 |\mathcal E|+\sum_{H\in\mathcal E}\lambda_H\le CqB .
 \tag{2}
```

For (1) form a weight on $H$ by adding the exceptional indicator and the squares for the full set and **all** cells, clipping the sum at one. It has mass $O(qB)$. On typical hyperplanes, $\delta_H^2$ is at most a constant times this weight plus $O((q/n)^2)$ for removing the center. The sum of these last terms in a pencil is $O(D(q/n)^2)=O(B)$. Variance for the clipped weight now leaves $O(n e^{-2\xi})$ exceptions to (1). Also, since each typical hyperplane meets $A_0$ in $O(n/q)$ points,

```math
 \sum_{z\in A_0}\sum_{H\ni z,\ H\notin\mathcal E}\delta_H^2\le CnB .
 \tag{3}
```

These arguments also give (1)–(3) in dimension two with $n>100qP$ outside the near-balanced case.

### Rich directions in dimension three

A line $l$ through $z$ has strength $a_l=q|l\cap X_z|/n$. Call it rich if $a_l\ge q^{-.01}$. We use

```math
 \#\{(z,l):a_l\ge a\}\le C q^2/a^2
 \quad(q^{-.01}\le a\le1),\qquad
 \sum_{z,l\ {\rm rich}}\min(1,a_l)^4\le C q^2 .
 \tag{4}
```

The second follows from the first by dyadic summation, including the tail at one. Taking $a=q^{-.01}$ proves the remaining regularity claim since $q^{2.02-.04}=o(n)$.

Here is the check of [OAI Lemmas 3.6–3.7](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Sharp-Logarithmic-Exponents-for-Fixed-Off-Diagonal-Ramsey-Numbers-September-24-2026/build/sections/02-geometry.tex#L439-L730) in this range, including the larger side. In the residual case set $M=na/q$. If $n\le q^2$ use Lemma 3.6 directly with plane bound $q^{1.6}$. If $n>q^2$, thin the points independently with probability $q^2/(2n)$. Some outcome has at most $q^2$ points and retains at least $qa/4$ on every line originally meeting at least $M$ points. This follows from the binomial tails and a union bound over $O(q^4)$ lines. In either case with the relevant size bound $`n_*`$ and richness $`M_*`$ we have

```math
 M_*^3/n_*\to\infty,\qquad M_*^2/q^{1.6}\to\infty,\qquad
 q\le n_*/M_*\le4q^{1.01}.
```

So at most $Cq/a$ such lines exist, with $q+1$ centers each.

For listed planes put $J$ equal to the list length. Then $J=o(M)$. A line counted must lie in a listed plane, and if the first such plane is number $i$ its cell contributes at least $M-J$ points. The center has to belong to an earlier plane, since otherwise that cell would be removed. Thus at most $i$ centers are possible. Write $f_i$ for the $`i`$th cell fraction. For $a>C_0 f_i$, planar variance bounds the number of qualifying lines in this plane by $C q |C_i|/M^2$. Multiplying by $i$ and summing gives at most $C q^3 J/(na^2)\le Cq^2/a^2$. Otherwise $i\le C_0/a$ by the order of the fractions. At most $C_0/a$ planes then contribute $O(q^2)$ lines with $O(1/a)$ centers each. This proves (4).

## 2. Scores

Take $R$ independent batches of $\mathrm{Poisson}(q\rho)$ independent uniform samples in $A_0$. At each step an arbitrary mask of hyperplanes has already been fixed before these fresh batches. Admit sampled points automatically. For one $z$ condition only on its being unsampled. All other point counts remain independent Poisson variables of mean $q\rho/n$ in each batch. Write $N_r$ for counts in batch $r$ and define

```math
 b_z=e^{-\rho(1-f_z)},\qquad
 X_{H,r}=\frac{\mathbf1_{\{N_r(H\cap X_z)=0\}}-b_z}{1-b_z},
 \qquad
 Y_H=\prod_{r=1}^R A_{H,r} X_{H,r}.
 \tag{5}
```

The score sums $Y_H$ over the pencil in the mask. There are two uses.

* In intermediate rows $\rho=(i+1)^{-2}$ for $0\le i=O(\log\sigma)$, and $A_{H,r}=1$.
* In the final row $\rho=P/R$ and $A_{H,r}$ indicates no sample on $H\cap O_z$ in batch $r$. Condition further on all own-cell counts, so these multipliers are fixed. This conditioning leaves the outside counts unchanged.

The score is decodable. Each sampled point's first plane is known. For all large $q$ the bounds $|Y_H|\le M_i=(C(i+1)^2)^R$ and $|X_{H,r}|\le M_i^{1/R}$ hold in the intermediate case. In the final case take $M_i=1$. In both cases $M_i=q^{o(1)}$, uniformly, and

```math
 \mathbb E X_{H,r}=\frac{e^{-\rho v_H}-b_z}{1-b_z}.
 \tag{6}
```

The directions of a pencil are the lines through its center. Outside the center these lines are disjoint. The independent variables available in the pencil can thus be taken as the count vectors on directions in $X_z$. Different hyperplanes in dimension three share exactly one direction. In dimension two they share none, so references to rich or shared directions below are omitted.

## 3. The terms with small deviations and weak overlaps

At a regular center let $\mathcal B$ consist of the typical members of the masked pencil satisfying $|\delta_H|\le q^{-u}$, $u=.0001$, and containing no rich direction. For every positive $\theta$,

```math
 \Pr\left(\left|\sum_{\mathcal B}Y_H\right|>\theta\right)
 \le \theta^{-p}\left(C_p M_i^p|\mathcal B|^{p/2}+q^{-10p}\right).
 \tag{7}
```

Indeed expand the even $`p`$th moment. Tuples without a singleton name have at most $p/2$ distinct names and give the first term. If $H$ occurs exactly once, in one batch replace the counts on directions it shares with other tuple members, **in that factor alone**, by independent copies. With probability at least $1-2p\rho q^{-.01}$ no original or copied shared count is nonzero. The copied factor is independent of all others. Its mean is $O((1+\rho)q^{-u})$ by (6) and $\rho/(1-b_z)=O(1+\rho)$. Bounding the remaining factors and the cost of the coupling by the displayed suprema, the absolute expectation of the one-batch product is at most $q^{-u+o(1)}$. By independence over batches the tuple costs at most $q^{-uR+o(1)}$. Since there are at most $(2q^2)^p$ tuples and $uR>13p$, the second term suffices. Fixed own-cell multipliers preserve the bounds.

## 4. The other terms

We give a concentration estimate for **any** chosen subfamily of the remaining terms fixed before the fresh batches. It will be used for all remaining terms in intermediate ambient estimates, and just for typical terms in other estimates.

First assign each member containing any rich direction to one such direction. This gives at most $q^{.04}$ groups in dimension three. The remaining family has size at most

```math
 m_0=C B e^\xi(1+q^{2u})
 \tag{8}
```

by (1). In dimension three greedily remove a group of all remaining members containing any one direction shared by at least $k_0=q^{1-.001}$ members, until no such group remains. There are at most $m_0/k_0\le q^{.002}$ such weak groups. In dimension two take no groups and set $k_0=1$.

In each group condition just on the common direction counts, in addition to the conditioning of Section 2. Its other direction sets are disjoint, so its members are then independent. By Hoeffding, as each group has size at most $q+1$, the group sum differs from the sum of these conditional means by at most $q^{.7}$ with failure probability at most $2\exp(-q^{.3})$. Integrate over the direction counts and take a union bound over groups. We never need simultaneous independence across groups.

For the leftover family each direction affects at most $k=\lceil k_0\rceil$ variables. For nonnegative functions $g_i$ of independent inputs, each input occurring in at most $k$ functions,

```math
 \mathbb E\prod g_i\le\prod(\mathbb E g_i^k)^{1/k}.
```

Integrate over one input at a time by Hölder with dummy factors one. Apply this to exponentials of centered variables bounded before centering by $M_i$. The scalar Hoeffding bound gives a moment generating function at parameter $t$ bounded by $\exp(k m_0 M_i^2t^2/2)$. Thus the leftover sum differs from the sum of its ordinary means by at most $Bq^{-.0001}$ with probability at least $1-2\exp(-q^{.0002})$. Indeed $B^2q^{-.0002}/(k m_0 M_i^2)\ge q^{.0004}$ for large $q$. Adding the group errors, the entire subfamily sum differs by at most $2Bq^{-.0001}$ from the sum of the means just specified, with failure probability at most $q^{-20}$.

For later use, on a group with common direction of strength $a$ the conditional one-batch mean of the outside factor is exactly

```math
 \frac{\mathbf1_{\{\text{direction unhit}\}}e^{-\rho(v_H-a)}-b_z}{1-b_z}.
 \tag{9}
```

Multiply over the independent batches, including the fixed cell multipliers when used. This finishes the estimates needed for [the iteration](pilot.md).
