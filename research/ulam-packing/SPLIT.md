# A lower bound for dependence across the two layers

Research for <https://github.com/1337isnot1337/solved-conjectures/issues/3036>.
OpenAI Codex developed this argument for the project directed by Cinna Davis.
A separate OpenAI Codex session checked this partial result on 27 December 2026.

Take any limiting law of the constant-width sequence in
<https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ulam-packing/LIMIT.md>.
Call the contacts at $`Rx_j^+`$ the upper layer and those at
$`Rx_j^-`$ the lower layer. Each layer consists of three contacts.

**Theorem.** With probability greater than $`1/12000`$ over the ergodic
components, the three fields of one layer together with a single
field of the opposite layer fail to be jointly independent.
In every such component, up to a null set, there is a corresponding
relation of the four frequencies described in
<https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ulam-packing/RIGIDITY.md>.
The absolute values of the integer coefficients are $`1,2,2,3`$,
with the coefficient of size three at the lone contact of its layer.
The constant in this result is just an explicit bound.

Independence of every triple is given in
<https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ulam-packing/TRIPLE.md>.
The qualitative argument at
<https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ulam-packing/FOUR.md>
rules out a balanced cut on a set of positive probability. Here we
quantify the gap for the particular partition into layers.

## 1. Energy and gaps

Work in a component where each layer is independent of each single
field across from it. We use the estimates in Section 1 of the
balanced-cut proof. Write $`a_i=\mathbb E|\nabla\phi_i(0)|^2`$,
$`E=\sum_i a_i`$. Choose one of the signs and write $`U_i=S_i`$ or
$`U_i=-I_i`$ simultaneously at all six contacts. Suppress the sign
when only one is in use. Define the following marginal quantities.

```math
\begin{aligned}
M_i&=\mathop{\mathrm{ess\,sup}} U_i(0),\quad
G_i=M_i-U_i(0),\quad p_i=\nabla U_i(0),
\\ A_i&=\mathbb E G_i,\quad
s_i=\mathbb E(G_i-|p_i|^2),\quad
D=\sum_i M_i-12 .
\end{aligned}
```

The essential supremum here equals that of the original signed
field at zero, by stationarity, continuity and the envelope formula.
In particular the gap $`G_i`$ is nonnegative and $`G_i\ge |p_i|^2`$
almost surely. Write $`s=\sum_{i,\pm}s_i^\pm`$. The mean and gradient
identities give

```math
\sum_{i,\pm}A_i^\pm=2E+s,\qquad
D^++D^-=3E+s-24.
\tag{1}
```

For a layer $`V`$ put

```math
L_V=\sum_{j\in V} A_j-D.
```

We prove that $`L_V\ge0`$ and

```math
D\le 49210\,L_V+741\sum_{j\in V}s_j.
\tag{2}
```

## 2. A conditional law and the geometry of one layer

Condition the three fields outside $`V`$ to have their original
signed values at zero within $`1/n`$ of their respective upper
endpoints. The event has positive probability by triple independence.
Pass to a weak subsequential limit as in Section 2 of the balanced-cut
proof. The uniform local compactness and closed contact bounds apply.
In this law the three chosen signed values equal their upper
endpoints, and the single-field marginals in $`V`$ are unchanged.
For the chosen fields zero itself is an optimizing test point in
their envelope. Their lower supporting paraboloid at zero has
linear term zero. At $`j\in V`$ the gradients still exist almost
surely by their unchanged individual laws.

Write $`u_j=Rx_j`$ using the six original directions in any order.
For $`j\in V`$ put $`q_j=u_j\times p_j`$. The simultaneous contact
bound at all shifts $`h\times u_i`$ and the supporting paraboloids
with quadratic term $`-|h\times u_i|^2/4`$ now imply

```math
B=\sum_{j\in V}G_j-D
\ \ge\ h\cdot\sum_{j\in V} q_j-\tfrac14\sum_{i=1}^6|h\times u_i|^2
\quad\text{for every }h.
```

The last sum is at most $`5|h|^2`$, by the Gram calculation in
Section 1 of the energy estimate at
<https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ulam-packing/ENERGY.md>.
Consequently with $`r=\sum_{j\in V}q_j`$,

```math
|r|^2\le5B,\qquad B\ge0,\qquad\mathbb E B=L_V\ge0.
\tag{3}
```

Fix $`j\in V`$, let $`k,l`$ be the other two indices, write $`x=q_j`$
and $`z=q_k-q_l`$. The three directions in the layer have pairwise
scalar product $`1/2`$. Their Gram matrix has least eigenvalue $`1/2`$,
while any two have Gram matrix with greatest eigenvalue $`3/2`$.
Since $`x\perp u_j`$,

```math
\begin{aligned}
|x|/\sqrt2
&\le \left|(x\cdot u_k,x\cdot u_l)\right|
\\ &=\left|((r+z)\cdot u_k,(r-z)\cdot u_l)\right|
\\ &\le\sqrt{3/2}(|r|+|z|).
\end{aligned}
```

Thus $`|x|\le |r-x|+|r|`$ and $`|x|/\sqrt3\le|z|+|r|`$.
Use $`(a+b)^2\le(8/7)a^2+8b^2`$ on each. It follows that

```math
\sum_{i\in V}|q_i|^2
=|x|^2+\tfrac12|r-x|^2+\tfrac12|z|^2
\ge\tfrac{19}{12}|x|^2-7|r|^2.
```

The sum is at most $`D+B`$ by the marginal gap bounds. Hence

```math
|p_j|^2\le\tfrac{12}{19}D+\tfrac{432}{19}B .
\tag{4}
```

## 3. Clipping the gap

If $`D\le0`$, (2) follows from (3). Assume $`D>0`$ and put
$`b=37D/57`$. In the law just constructed write

```math
H_j=\tfrac{432}{19}B+G_j-|p_j|^2\ge0 .
```

By (4) we have $`G_j\le 36D/57+H_j`$. Hence the excess of $`G_j`$
over $`b`$ is at most $`H_j`$, and on $`G_j\ge b`$ we have $`D/57\le H_j`$
and so $`G_j\le37 H_j`$.

For the unchanged marginal law we also have

```math
\mathbb E[|p_j|^2 1_{\{G_j\lt b\}}]
\le\mathbb E\max(b-G_j,0).
\tag{5}
```

Indeed replace the stationary function $`U_j`$ by its maximum with
the constant $`M_j-b`$. This maximum is still uniformly Lipschitz
and has distributional Laplacian at least $`-1`$, since adding
$`|v|^2/4`$ gives a convex function. Smooth as in the proof of (3)
in the balanced-cut argument. Integration by parts in expectation
bounds the mean squared gradient of the clipped function by its
mean excess over $`M_j-b`$. On the event in (5) the gradient agrees
with the original gradient, giving (5).

Adding the estimate on the complementary event and writing
$`\mathbb E\max(b-G_j,0)\le b-A_j+\mathbb E H_j`$, we get

```math
A_j-s_j=\mathbb E|p_j|^2\le b-A_j+38\mathbb E H_j.
```

Since $`\mathbb E H_j=(432/19)L_V+s_j`$, this says
$`2A_j\le b+864L_V+39s_j`$. Summing over $`j\in V`$ gives

```math
2(D+L_V)\le(37/19)D+2592L_V+39\sum_{j\in V}s_j,
```

which proves (2).

## 4. Counting components

By (1) the four values of $`L_V`$ over both signs and layers sum to
$`48-4E-s`$. Summing (2) over these choices gives

```math
2(3E+s-24)\le49210(48-4E-s)+741s .
```

Since $`s\ge0`$, this yields $`E\le12-12/98423`$.

On the remaining components the general estimate is $`E\le1224/91`$.
The mean energy over components is twelve. Thus the probability of
these remaining components is at least

```math
\frac{12/98423}{12/98423+132/91}
=\frac{91}{1082744}>\frac1{12000}.
```

On them a layer together with a single opposite contact is dependent.
Every triple is independent, so this quadruple is minimal. Section 6
of the limit theorem gives the nonzero frequencies. In the notation
of the rigidity proof the two singleton horizontal indices have
equal signs. Its formula for the unique primitive relation gives
the listed coefficients, completing the proof.
