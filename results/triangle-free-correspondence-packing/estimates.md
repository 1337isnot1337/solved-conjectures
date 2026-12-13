# One-round calculations

We prove the expectation bounds for the [round lemma](PROOF.md). All data at the start of the round, including the doubly stochastic matrices and groups, are fixed. We use the notation of the [main proof](PROOF.md) and the [group estimates](groups.md). All bounds are uniform in the starting state under (1)–(2) of the main proof.

## 1. Provisional tests

Call a resource provisionally retained if it sees no proposal. Actual retention means that it sees no accepted proposal. We work first with provisional retention. For a proposal flag $X_i$ and resource $s$, put
```math
 C_i=\frac{\mathbf1_{\{X_j=0\ \forall j\in N(i)\}}}{P_i},
 \qquad
 T_s=\frac{\mathbf1_{\{X_j=0\ \forall j\in s\}}}{1-q_s}.
```
For the two resources $s,t$ of $i$ write
```math
 F_i=C_i T_s T_t,\qquad F_{i,s}=C_i T_t.
```
In a statistic at $s$ we **ignore retention of $s$ itself**. If it survives, the factor $1-q_s$ cancels with the corresponding factor in $\pi_s^+$. Write
```math
 y_i=x_i M_i,\qquad
 a_{si}=u_{si}M_i F_{i,s},\qquad H_i^\circ=\sum_{j\in N(i)}y_jF_j.
```

The five provisional statistics at $s$ are the following sums over $i\in s$.
```math
\begin{array}{ll}
 W_s^\circ=\sum a_{si},&
 Y_s^\circ=\sum a_{si}H_i^\circ,
 \\ J_s^\circ=\sum a_{si}(n_i+b_i),&
 B_s^\circ=\sum a_{si}\sum_{j\in N(i)}y_jF_j(K+1-n_j-b_j),
 \\ Q_s^\circ=\sum a_{si}\Phi(H_i^\circ),&
 \Phi(h)=(h-R_0)_+^2 .
\end{array}
```
Here $b_i$ marks a group update, even if the multiplier turns out to be zero. The row statistic at a board is $\sum_s T_s/(k\pi_s)$ over its old rows. The [concentration proof](concentration.md) passes from these tests to actual retention, still ignoring the tested resource.

For large $d$ we have $q_i\le 5\theta x_i$ by (1)–(2) of the main proof, $q_s\le\theta$, and $\sum_{j\in N(i)}q_j\le5\theta R$. Thus all the $F$ factors are at most two. The single-resource no-proposal probability is $1-q_s+O(\theta^2)$ by the first two inclusion-exclusion bounds. As a result
```math
 \mathbb E T_s=1+O(\theta^2),\qquad
 \mathbb E F_{i,s}=1+O(\theta^2),\qquad
 \mathbb E F_i=1+O(\theta^2).
\tag{1}
```
The conflict flags are outside the board. In the last formula the two resources overlap in just the one cell with probability $q_i\le5\theta\mu=o(\theta^2)$.

For adjacent $i,j$ the conflict flag sets are disjoint by triangle-freeness. The only flag of the board of $i$ tested by $C_j$ is $X_i$, and the analogous fact holds at $j$. Thus
```math
 \mathbb E[F_{i,s}F_j]=1+O(\theta^2).
\tag{2}
```
Indeed, after requiring the two conflict tests to pass, the remaining proposal probabilities on the three tested resources sum to $q_t-q_i+q_{s(j)}+q_{t(j)}-2q_j$, where $s(j),t(j)$ denote the two resources at $j$. Dividing the resulting probability of no proposal by the three normalization factors gives (2).

## 2. Mass, pressure and counters

The multipliers are independent of the proposal flags. Multiply (1)–(2) by the expectations in (7)–(8) of the [group estimates](groups.md). Using $\sum_{i\in s}u_{si}\le2$, $H_i\le R$ and $K=O(r)$ gives
```math
\begin{aligned}
 \mathbb E W_s^\circ&\le W_s+o(E),
 \\ \mathbb E W_s^\circ&\ge W_s-\alpha D_s'/R-o(E),
 \\ \mathbb E Y_s^\circ&\le Y_s-\tfrac12(D_s'+\beta r^{1/4}A_s)+o(E),
 \\ \mathbb E J_s^\circ&\le J_s+\beta A_s+o(E),
 \\ \mathbb E B_s^\circ&\le B_s-\beta I_s+o(E).
\end{aligned}
\tag{3}
```
The errors here are $O(\theta^2 r^2+\beta\epsilon_0)$, with $\epsilon_0\le r^{-100}$. For the last line use $m=K+1-n_j\ge1$ in (8) of the group estimates. The row statistic has mean equal to its old value up to $O(\theta^2/p)=o(E)$ by (1).

## 3. Load fluctuations from ordinary proposals

First condition on all group multipliers. Write $H=\sum_{j\in N(i)} y_j\le UR$ and let $\mathbb E_X$ denote expectation in the proposal flags. We have
```math
 \mathbb E_X[F_{i,s}(H_i^\circ-H)]=O(\theta^2 H)
```
by (1)–(2). Since $\Phi$ has $2$-Lipschitz derivative and $F_{i,s}\le2$,
```math
 \mathbb E_X[F_{i,s}\Phi(H_i^\circ)]\le
 \Phi(H)+2\mathbb E_X[(H_i^\circ-H)^2]+O(\theta^2 U^2 R^2).
\tag{4}
```
The conditional mean of $H_i^\circ$ differs from $H$ by $O(\theta^2 H)$.

To bound the conditional variance, flip one flag $X_z$. Its effect through the conflict indicators is at most $2\sum_{j\in N(i)\cap N(z)}y_j$. Its effect through resource retention is at most $2y_j$ if it lies on a resource of some $j\in N(i)$, and zero otherwise. There is at most one such $j$, since the board of $z$ contains at most one neighbor of $i$. For independent Bernoulli flags the variance is at most the sum of the squared oscillations multiplied by $q_z$. This follows by exposing the flags successively and summing the conditional variances of the martingale differences. Thus for a numerical constant $c_1$,
```math
 \mathop{\mathrm{Var}}_X(H_i^\circ)\le
 c_1\theta\left(
 \sum_{z\notin G} x_z\left(\sum_{j\in N(i)\cap N(z)}y_j\right)^2
 +\sum_{j\in N(i)}y_j^2\right).
\tag{5}
```
Here we used $q_z=0$ on $G$ and the sum of proposal probabilities on two resources is at most $2\theta$. The last sum of squares is at most $U^2\mu R$. Multiply (5) by $M_i$ and average over the groups. By (8) and (2) of the group estimates,
```math
 \mathbb E[M_i\mathop{\mathrm{Var}}_X(H_i^\circ)]\le
 c_2\theta\big(r^{7/4}+R^2 h_i(G)+U^2\mu R\big)
```
for another numerical constant $c_2$. In particular no independence between the multipliers of two neighbors of $i$ is being used.

Finally multiply (4) by $u_{si}M_i$ and sum. Apply (9) of the group estimates to its first term and the preceding variance bound to the second. With a fixed $c$,
```math
 \mathbb E Q_s^\circ\le Q_s+10\alpha R D_s'
   +c\theta(r^{7/4}+R^2 I_s)+o(E).
\tag{6}
```
Indeed the remaining terms are $O(\beta\epsilon_0 R^2+\theta U^2\mu R+\theta^2 U^2 R^2)=o(E)$. This proves the required expectation bounds.
