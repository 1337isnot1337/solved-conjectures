# Density of subset sums when the next term is at most a logarithmic fraction of the total

Erdős asked in 1989 whether bounded gaps of subset sums imply natural
density. See [Ruzsa (1991), p. 169, (2)](https://www.impan.pl/shop/publication/transaction/download/product/107061)
and [Hegyvári, Hennecart and Pach (2019), §3(ii)](https://ajc.maths.uq.edu.au/pdf/74/ajc_v74_p001.pdf#page=5).
This is a partial answer to [#1813](https://github.com/1337isnot1337/solved-conjectures/issues/1813).

**Theorem.** Suppose positive integers $a_i$ are nondecreasing and tend to
infinity. Let $S_n$ and $Q_n$ denote the sums of the first $n$ terms and
of their squares, respectively. The set $P$ of finite subset sums,
using each index at most once, has positive natural density if
```math
 a_{n+1}=O(S_n/\log S_n).
```
More generally, assume bounded gaps, equivalently $a_{n+1}\le S_n+c$
for some fixed positive integer $c$. It suffices that for a constant
$C>0$ and all sufficiently large $n$,
```math
 a_{n+1}^2\le
 \left(3+\frac{C}{\log\log S_n}\right)Q_n+
 C\left(\frac{S_n}{\log S_n}\right)^2.
 \tag{1}
```
The first assertion follows since its hypothesis itself implies bounded
gaps and the last summand alone can cover the square of the next term.
The two terms on the right of (1) allow different growth regimes within
one sequence.

The main step is a restriction on **every** possible counterexample.
Write $P_n$ for the subset sums of the first $n$ indices.
By the [finite-prefix lemma](prefix-density.md),
$|P_n|/(S_n+c)$ tends to some $\alpha\ge 1/c$, and the density in
any interval inside $[0,S_n+c)$ of length tending to infinity is
at least $\alpha-o(1)$ uniformly. We count integer positions.
Take an integer $x$ tending to infinity and let $n$ be the last
index with $a_n\lt x$. Then $x\le S_n+c$ and $P_n$ agrees with $P$
on $[0,x)$. If along any sequence of such cutoffs
```math
 |P\cap[0,x)|\ge (\alpha+\delta)x
 \qquad (\delta>0\ \text{fixed}),
```
then along that sequence
```math
 S_n/x\longrightarrow\infty,\qquad S_n=O_\delta(x\log x).
 \tag{2}
```
The first conclusion is the macroscopic interval assertion of the
finite-prefix lemma. We prove the second without any condition on
the labels after $n$.

## Finding shifts in a prescribed window

Let $0\lt\varepsilon\lt1$. Put
```math
 K=1+\left\lfloor\frac{\log x}{-\log(1-\varepsilon)}\right\rfloor.
```
Choose one witness $I_v$ for each $v\in P_n\cap[0,x)$, so the
indices in $I_v$ have total weight $v$. Write $\Sigma(R)$ for the
subset sums from any set $R$ of indices. Fix a window $W=[u,u+x)$
with integer $0\le u\le S_n-Kx$.

Start with $R$ equal to all $n$ indices. Whenever some $v$ satisfies
```math
 |\Sigma(R\setminus I_v)\cap W|
 \le (1-\varepsilon)|\Sigma(R)\cap W|,
```
remove $I_v$ from $R$. Each removal costs less than $x$ in total
weight, even if a witness meets earlier removals. Through $K$ removals
the remaining weight is at least $u$. Therefore there is always a
subset sum in $W$. Take the first partial sum reaching $u$ in any
ordering of the remaining labels, allowing zero for $u=0$.
Every increment is less than $x$.

There were at most $x$ distinct positions initially, and
$x(1-\varepsilon)^K\lt1$. Hence the process stops before $K$
removals. Now choose $y$ uniformly from $\Sigma(R)\cap W$.
For each $v$, with probability greater than $1-\varepsilon$ there
is a representation of $y$ avoiding $I_v$. On that event
$y+v\in P_n$. By averaging, some $y\in W$ satisfies
```math
 |P_n\cap[y,y+x)|\ge (1-\varepsilon)|P_n\cap[0,x)|.
 \tag{3}
```
Only the integer $y$ has to be shared. Its representation can depend
on $v$. This distinction permits removal of whole witnesses even
when a typical witness uses many small labels.

## Propagating an excess

Take $\varepsilon=\delta/2$, so (3) transfers density at least
$\alpha+\delta/2$. If $S_n\ge 2Kx$, use the windows
$[3jx,3jx+x)$ for integers $0\le j\le\lfloor S_n/(6x)\rfloor$.
Their left endpoints are at most $S_n/2$. The resulting intervals
$[y,y+x)$ lie inside $[0,S_n+c)$ for large $x$, are separated by
at least $x$, and have combined length at least $S_n/6$.
All intervening gaps and the final gap have density at least
$\alpha-o(1)$ by the uniform bound. The first gap has length at
most $x=o(S_n)$ here. This contradicts the full-prefix limit if
it happens infinitely often. Thus eventually $S_n\lt 2Kx$,
which proves (2).

## Combining the two growth terms

Suppose (1) holds but the initial densities do not converge to
$\alpha$. The uniform lower bound gives a subsequence with a
fixed positive excess. Use (2) on this subsequence and take $m$
first with $S_m\ge 2S_n$. Then $S_m\le 4S_n+c$.

We use the [product criterion](product.md). For a positive integer
$b$ with $x\le b=O(x+Q_n/x)$ it suffices to bound
```math
 \prod_{n\le k\lt m}\max\left(1,\frac{a_{k+1}}{L_k}\right),
 \qquad L_k=b+S_k-S_n.
```
Indeed the criterion propagates any initial excess to a positive
fraction of the prefix ending at $m$.

For $n\le k\le m$ set
```math
 \eta=\frac{C}{\log\log S_n},\qquad
 D_k=\sqrt{(3+\eta)Q_k+C(4S_n/\log S_n)^2}.
```
The last term under the radical is frozen throughout the range.
For $n\le k\lt m$ we have $a_{k+1}\le D_k$ by (1) and $S_k\lt 2S_n$.
Take $b=\max(x,\lceil D_n\rceil)$. It is admissible since
$S_n/\log S_n=O_\delta(x)$ by (2) and $2\sqrt{Q_n}\le x+Q_n/x$.
As in the product estimate,
```math
 \frac{D_{k+1}-D_k}{a_{k+1}}
 =\frac{(3+\eta)a_{k+1}}{D_{k+1}+D_k}
 \le\sqrt{4+\eta}-1\le1+\eta/4.
```
Consequently $a_{k+1}\le (1+\eta/4)L_k$.
A factor above one more than doubles $L_k$, while
$L_m/L_n\le1+(3S_n+c)/x=O_\delta(\log S_n)$.
There are only $O_\delta(\log\log S_n)$ such factors, so the
product stays bounded. This contradicts the excess and proves the theorem.

## Scope and checks

For a strictly increasing example, start with a sufficiently large
integer $b$, take the block $b,\ldots,2b-1$, and repeat with
$b'=\lfloor b^2/\log b\rfloor$. The sum at each block end is
asymptotic to $3b^2/2$, and the sum of squares to $7b^3/3$,
since successive starting values have ratio tending to infinity.
Within the next block each label is at most $2b'$, so the
logarithmic condition holds throughout. Yet at the jumps the ratio
of the next square to the sum of squares tends to infinity.
This escapes both the quadratic and product growth hypotheses.
The unrestricted question remains open.

The proof counts distinct available shifts, never representations.
Equal labels retain separate indices. The choice of the shift in
one window imposes no constraints on the choices in the others.
The restriction (2) uses the bounded-gap hypothesis only through
the finite-prefix estimates. No computational step is needed. See the [source and scope audit](window-audit.md).

Written proof by OpenAI Codex for Cinna Davis's collection, 14 December 2026.
No independent mathematical review, external refereeing or Lean verification.
