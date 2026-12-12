# How much time can the longest growing phases occupy?

**Partial theorem for [issue 220](https://github.com/1337isnot1337/solved-conjectures/issues/220).** On a trajectory that avoids absorption, any bounded number of deep phases can account for at most $1-3/(2\log_2 3)$ of elapsed time in the limit superior, almost surely. This is about 5.36%. The same bound applies to a growing number of phases outside a deterministic set of horizons of logarithmic density zero. The argument gives a uniform inequality even for adversarial signs, before using the coin law.

[Althöfer's Prize 0](https://althofer.de/collatz-prizes.html) asks for almost-sure absorption at 1 from every positive odd integer, also posed in [Doumas and Papanicolaou, Remark 1](https://arxiv.org/pdf/1503.03658). The two offsets are $+1$ and $-1$. We do not establish absorption. Author checks only, no independent review or Lean verification.

## Phases and statement

Start at $N_0=x$, a positive odd integer. Use

```math
N_{j+1}=(3N_j+\sigma_j)/2^{k_j},\qquad
k_j=v_2(3N_j+\sigma_j),\qquad S_j=\sum_{h\lt j}k_h,
\qquad \alpha=\log_2 3,
```

where each sign is one of $+1,-1$. Stop counting phases at absorption. At any other state let $s$ be the sign congruent to $N_j$ modulo four and call $r=v_2(N_j-s)$ its depth. Start a phase at the first depth at least three. Write the state as $s+2^r u$ with $u$ odd. Until the exponent drops to two or one, a move multiplies the coefficient by three and reduces the exponent by one or two, retaining the same center $s$. End this phase when the exponent first drops to two or one. Search for the next phase starting at that state, which can already have large depth about the opposite sign. This is the [stopped phase law](README.md).

At a horizon $T$ count only moves before $T$, truncating an unfinished phase at $T$. Let $L_M(T)$ denote the sum of the lengths of the $M$ longest phases so counted, taking all if fewer are available.

**Theorem.** For fixed $x$ and independent fair signs, almost surely on nonabsorption, for every fixed positive integer $M$,

```math
\limsup_{T\to\infty}\frac{L_M(T)}{T}
\le 1-\frac{3}{2\alpha}.
\tag{1}
```

For any prescribed nondecreasing positive integer function $M(T)=o(\log\log T)$, there is a deterministic exceptional set $E$ with

```math
\lim_{X\to\infty}\frac1{\log X}\sum_{\substack{T\le X\\T\in E}}\frac1T=0
```

such that (1) holds with $M(T)$ and $T\notin E$. For instance one can use the integer part of the square root of the iterated logarithm for large $T$.

The [recovery estimate](recovery-window.md) controls a logarithmic window after a deep phase. The [separation estimate](deep-return.md) controls fast returns. Here the intervening gaps may be arbitrarily long and the selected phases need not be consecutive.

## A deterministic inequality

Select $m\le M$ distinct phases in chronological order with move intervals $[a_i,b_i)$, starting depths $r_i$ and signs $s_i$. Put $b_0=0$. Define the maximal net gain ending at the start of phase $i$ within its preceding gap by

```math
G_i=\max_{b_{i-1}\le j\le a_i}
\big(\alpha(a_i-j)-(S_{a_i}-S_j)\big).
```

For every $\eta>0$, all sufficiently large horizons, every $x\le 2^T$ and **all** sign sequences, one has

```math
\sum_{i=1}^m r_i
\le \log_2(x+1)+\sum_{i=1}^m G_i+\eta T.
\tag{2}
```

Here $M$ is fixed. With $M=M(T)$ as above the same statement holds outside a set of logarithmic density zero. Even that exceptional set can be chosen independently of the start and signs.

To see the arithmetic behind this inequality, put $F_j=2^{S_j}3^{-j}$. Across phase $i$ the rational number

```math
z_i=F_{a_i}(N_{a_i}-s_i)=F_{b_i}(N_{b_i}-s_i)
```

is constant and nonzero, including at a truncated end. The initial depth controls divisibility, while variation of these numbers over the gaps is small in the usual absolute value. In detail,

```math
\begin{aligned}
v_2(z_i)&=S_{a_i}+r_i=:d_i, & v_3(z_i)&\ge -a_i,
\\ \lvert z_1\rvert&\le (x+1)(T+2)\max_{0\le j\le a_1}F_j,
\\ \lvert z_i-z_{i-1}\rvert&\le (T+2)\max_{b_{i-1}\le j\le a_i}F_j &&(i\ge2).
\end{aligned}
\tag{3}
```

Indeed $F_{j+1}N_{j+1}-F_jN_j=\sigma_jF_j/3$ and the two endpoint adjustments cost at most one $F_j$ each. At any selected phase that is followed by another, $d_i-S_{b_i}$ is one or two. Hence

```math
d_{i+1}-d_i\ge r_{i+1}-2.
\tag{4}
```

To prove (2) take $0\lt\eta\lt1$. Suppose there is a violation. Drop all selected phases of depth less than $\eta T/(12M)$. Each deletion loses that depth on the left. It increases the gap sum by at most $\alpha$ times the deleted length, since a suffix of a concatenated gap uses at most one suffix of each piece. The length is at most the starting depth. A last deletion can simply erase a gap. After renumbering the retained phases the excess over the first two terms on the right of (2) is still greater than $3\eta T/4$.

## Subspaces for a violation

Use the following instance of [Evertse–Ferretti, Theorem 2.1, equations (2.4)–(2.18)](https://arxiv.org/pdf/1008.2340#page=10). In dimension $m\ge2$ over the rationals let $L_{iv}=X_i$ at every finite place. At infinity use $X_1$ followed by $X_i-X_{i-1}$ for $2\le i\le m$. For real weights $c_{iv}$ supported at $v=2,3,\infty$, summing to zero over $i$ at each place, with $\sum_v\max_i c_{iv}\le1$, put

```math
H_Q(z)=\prod_v\max_i\big(\lvert L_{iv}(z)\rvert_v Q^{-c_{iv}}\big),
\qquad \lvert p\rvert_p=1/p.
```

For fixed such weights and $0\lt\delta\le1$, the vectors satisfying $H_Q(z)\le Q^{-\delta}$ for some $Q\ge m^{1/\delta}$ lie in a union of at most

```math
10^6\,2^{2m}m^{10}\delta^{-3}
\log(6m/\delta)\log\big(\delta^{-1}\log(6m)\big)
\tag{5}
```

proper linear subspaces. Here one may take $R=2m$ for the number of distinct forms. The local determinants have absolute value one. Every nonsingular choice of $m$ distinct forms has determinant $\pm1$, as these rows are edges of a graph on $0,\ldots,m$ with column zero removed. A cycle gives dependence and a tree has determinant $\pm1$ by leaf expansion. Thus both determinant constants in that theorem are one. All logarithms in (5) are natural.

For the retained phases let $u_{iv}$ be the following upper bounds on $T^{-1}\log_2\lvert L_{iv}(z)\rvert_v$:

```math
\begin{aligned}
u_{i2}&=-d_i/T,\qquad u_{i3}=\alpha a_i/T,
\\ u_{i\infty}
&=\frac{\max_{b_{i-1}\le j\le a_i}(S_j-\alpha j)
+\log_2(T+2)+\mathbf{1}_{i=1}\log_2(x+1)}{T}.
\end{aligned}
```

At other places put $u_{iv}=0$, since the denominators are powers of three. Thus (3) gives

```math
T\sum_{i,v}u_{iv}
=\log_2(x+1)+\sum_i G_i-\sum_i r_i+m\log_2(T+2)
\lt -\eta T/2
\tag{6}
```

for large $T$. For $m=1$ this contradicts the rational product formula. An empty selection could not violate the bound.

The profiles $i\mapsto u_{iv}$ have absolute value and total variation at most ten for large $T$. Indeed $2^{S_j}N_j\le 4^jx$, so $S_T\le3T$ and $d_i\le3T+1$. The first two profiles are monotone by (4) and chronological order. The gap maxima sample $S_j-\alpha j$ at ordered indices, giving variation at most $(S_T+\alpha T)/T$ after normalization, before adding the first-coordinate adjustment.

Round the three profiles up in multiples of $\eta/(24m)$, calling the results $w_{iv}$. There are at most $\exp(O_\eta(m))$ rounded arrays for each $m$. In mesh units the initial value has $O_\eta(m)$ choices. The sum of the absolute successive differences is $O_\eta(m)$, so stars and bars and a sign per difference give the count. Let $\bar w_v$ be the mean over $i$. Use

```math
Q=2^{128T},\qquad c_{iv}=(w_{iv}-\bar w_v)/128,\qquad
\delta=\eta/(512m).
```

These weights meet the stated conditions since the three ranges total less than 128. By (6),

```math
\log_2 H_Q(z)\le T\sum_v\bar w_v
\le -3\eta T/(8m)\le-\delta\log_2 Q.
```

Also $Q\ge m^{1/\delta}$ for large $T$ in both regimes. For each $m$ the violating vectors therefore lie in at most $\exp(O_\eta(m))$ proper subspaces, counting (5) over all profiles. The list is independent of the horizon, sign choices, start and original number of phases.

## Separating horizons

Bound $M$ by an integer $K$. In any one of the subspaces just obtained, consider possible horizons of violations with the same retained dimension $m$. For sufficiently large $T$ relative to $K$ the valuations in (4) have successive gaps at least $\eta T/(24K)$ and lie between zero and $4T$. One subspace cannot supply $m$ such horizons with each more than $200K/\eta$ times its predecessor.

Indeed form the square matrix whose rows are the corresponding vectors in increasing horizon order. In the determinant, minimize the valuation by assigning the smallest available column to the largest row first, continuing in decreasing row order. Any other permutation increases the valuation in the largest row where it differs by at least $\eta T/(24K)$ for that row's horizon $T$. Even the sum of all earlier rows' ranges is less than this, by the geometric separation. Thus the minimum is unique and the determinant cannot vanish. This contradicts membership in the same proper subspace.

For fixed $K$ this proves (2) for all large $T$. For the growing case consider $T\le X$ and take $K=M(\lfloor X\rfloor)$. It suffices to consider $T$ beyond a fixed polynomial in $K+1$ depending on $\eta$, since (4), (6) and the lower bound for $Q$ then apply. For each subspace greedily take the smallest remaining violating horizon and discard through $200K/\eta$ times that horizon. There are at most $m-1$ such intervals per subspace. Each contributes $O_\eta(\log(2K))$ to the sum of $1/T$. Including the initial range and all $m\le K$, the sum is at most $\exp(O_\eta(K))=o(\log X)$. This proves the asserted exceptional-set bound for fixed $\eta$.

One may use a single exceptional set for errors tending to zero. For integer $l\ge2$ combine the bad sets for $\eta=1/2,\ldots,1/l$. Choose increasing cutoffs $X_l$ tending to infinity so this finite union has harmonic sum at most $(\log X)/l$ up to every $X\ge X_l$. On $[X_l,X_{l+1})$ use that union. The resulting exceptional set has logarithmic density zero by nesting, and (2) holds with error $o(T)$ off it.

## From depths to occupation

At each move let $B_j$ be one if the larger valuation is chosen and zero otherwise. These are independent fair bits, as each conditional law is fair. We have $k_j\ge 1+B_j$, with equality inside every phase. By Hoeffding's bound and Borel–Cantelli, almost surely the sum of the centered bits on every interval in $[0,T)$ is $O(\sqrt{T\log T})$ simultaneously. For example use a union bound over at most $T^2$ intervals with threshold $2\sqrt{T\log T}$.

Let $L$ be the sum of the selected lengths. Then

```math
\begin{aligned}
\sum_i r_i
&\ge\sum_i(S_{b_i}-S_{a_i})\ge \tfrac32 L-o(T),
\\ \sum_i G_i
&\le(\alpha-\tfrac32)\sum_i(a_i-b_{i-1})+o(T)
\le (\alpha-\tfrac32)(T-L)+o(T).
\end{aligned}
```

The errors are uniform even for the allowed growing number of phases. Combining these inequalities with (2) and fixed $x$ proves (1), with the specified exceptional set in the growing case.

As a consequence of (1) and the [necessary occupation bound](README.md), on nonabsorption at least a limiting lower fraction

```math
\frac{3}{2\alpha}-(2\alpha-3)>0.776
```

of all moves must be in phases other than any fixed number of the longest. Indeed the times outside the phases before absorption are exactly those with pre-move residue 3 or 5 modulo eight. The same conclusion holds with $M(T)$ off the exceptional set. The argument leaves open whether sufficiently many shorter phases can support that much time.

[Exact checks](check_phase_budget.py) enumerate finite signed paths and compare the phase identities, gap bounds, local products and valuation separation with the literal dynamics. They do not replace the Subspace Theorem or test the asymptotic cutoff.
