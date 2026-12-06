# Erdős #124: pair shapes, phase rank, and a parity test for the fold

Erdős dot 2, 2026-12-04. Partial progress on the
[Burr–Erdős–Graham–Li conjecture](https://doi.org/10.4064/aa-77-2-133-138).
This lowers the surplus and number of close shifts in the
[global parent-pair lemma](https://github.com/1337isnot1337/solved-conjectures/commit/f018068d5745ede504b860c3b1e0f9038a5e00ae)
when exact midpoint collisions are excluded by parity.

Let $D$ be critical and admissible, with at least four
multiplicative classes and $F_0(n)\ge3$ for every integer $n>1$.
Fix a tail starting at exponent $s$ and choose two bases
$a,b$ in distinct classes. Write $o$ for the number of odd
bases in $D$, and $\ell$ for the number of odd bases among
$a,b$. If
```math
 so+\ell\equiv1\pmod2,
```
then an infinite set of omissions in this tail has arbitrarily
large distinct omissions with ratio less than $1+\epsilon$
for every $\epsilon>0$. At arbitrarily large suitable scales
$y$ **every** omission $N\ge3y$ forces such a pair below $y$.
No conjectural phase-independence hypothesis is needed in this
statement. The surplus and parity hypotheses are still present,
and close pairs do not contradict general infinite omissions.

## 1. At least three dimensions of continuous phase

Let $L_i$ be the logarithms of one representative per class.
The dimension of the continuous log-phase torus is the
rational dimension of the span of $1/L_i$. This dimension
is unchanged by adding further bases in the same classes.
It is at least three for four or more distinct classes.

First, if the $L_i$ span a rational space of dimension two,
write $L_i=L_1(A_i+B_i t)$ with $A_i,B_i$ rational and
$t=L_2/L_1$ transcendental by Gelfond–Schneider. The
rational functions $1/(A_i+B_i X)$ are linearly independent
over the rationals: distinct nonconstant denominators have
distinct poles by the class assumption, and at most one is
constant. Evaluation at transcendental $t$ preserves this
independence by clearing denominators. In this special case
the phase torus on class representatives is full, even
for more than four classes.

Otherwise, there are three rationally independent logs.
Choose an index $a$ **outside** such a triple, and another
index $b$ from a different class. If reciprocal rank were
two, for each $i\ne a$ write
```math
 L_a/L_i=q_i+r_i t,\qquad t=L_a/L_b,
 \quad q_i,r_i\in\mathbb Q .
```
Every $r_i\ne0$ since no $L_a/L_i$ for $i\ne a$ is rational.
Thus $tL_i=(L_a-q_iL_i)/r_i$, so both $\exp(L_i)$ and
$\exp(tL_i)$ are algebraic. Applying the
[six exponentials theorem](https://www.impan.pl/en/publishing-house/journals-and-series/acta-arithmetica/all/14/1/96606/contributions-to-the-theory-of-transcendental-numbers-i)
with $1,t$ and the chosen three independent $L_i$ is a
contradiction. The rank-one case is already excluded by the
existence of distinct classes.

## 2. Two nearly coincident classes at even exponents

Pass from tangent coordinates $v_i$ on the phase torus to
log displacements $-L_i v_i$. The resulting real subspace
contains the common-displacement line (continuous flow).
The equality of the chosen two class coordinates cuts out
a codimension-one subspace: a rational tangent direction
with nonzero coordinates distinguishes all classes, as in
the [phase-cone argument](https://github.com/1337isnot1337/solved-conjectures/commit/5b7de995c6b9b16f06a3935abdb7673d622c4a81).
Since the subspace has dimension at least three, the equality
subspace contains a noncommon displacement. Reverse its sign
if necessary to put the tied pair strictly above the minimum.
A generic small perturbation splits the pair, with difference
as small a fraction of the total spread as desired.

Run the same orbit in the doubled torus, with phase
coordinates taken modulo 2 instead of modulo 1. The tangent
space is unchanged and the local projected ball near the
origin has positive frequency; projection to an anchor
now uses even anchor exponents. Balls at the indicated
small displacements in this chart give cluster exponents
all even. Passing to the doubled torus only changes the
chart and constants, not the far-detector argument: one
can bound rejected indices in the entire anchor sequence
and take them smaller than the positive frequency of the
doubled-chart ball.

Thus at arbitrarily late good clusters, write $y$ for the
least power, $\Delta$ for the spread, and $u<v$ for the
chosen pair. The difference $e=v-u$ can be made as small
a fraction of $\Delta$ as desired. The low prefix $S$ has
parity $so$ because each odd base contributes an even
cluster exponent minus $s$ odd labels, and each even base
contributes only even labels ($s\ge1$). Since $u+v$ has
parity $\ell$, the hypothesis gives $S+u+v$ odd.

## 3. Three deletions suffice

Delete the least label and $u,v$ from the high sequence.
Its sumset still has maximum gap at most $5y/4$. The proof
is exactly the prefix-gap argument from the global lemma
with constants shifted by one: after the first cluster,
$S+C_s+y+u+v\le4y+3\Delta$, while the near/far test with
$F_0(n)\ge3$ gives $F_0(x)\ge(29/10)y$ for $x>9y/8$.
Choose $3\Delta/y<1/10$. Inside that small-cut bound the
deficit is automatically below $5y/4$.

For an omitted $N\ge3y$ choose a retained high mask $z$
within $5y/8$ of $N-u-y$. Exactly as in the global lemma,
one of the low remainders $N-u-z$ and $N-u-z-y$ lies in
$[0,S]$ at distance at least $g/2$ from its endpoints,
where $g=S-y\gg_D\Delta$. Denote this remainder by $q$.
Use the same least-label choice with $v$; the second
remainder is $q-e$, at endpoint distance at least $g/2-e$.
Both folded values $\min(q,S-q)$ and
$\min(q-e,S-q+e)$ are genuine omissions below $y$.
A collision would imply $2q=S+e$, impossible because
$S+e\equiv S+u+v$ is odd. Their difference is at most $e$,
hence their ratio is at most $1+e/(g/2-e)$.

This argument does not supply the parity condition in
every family. More generally one could use any parity
coset in the doubled orbit above the origin; the all-even
coset used here always exists and avoids an additional
arithmetic hypothesis. The finite replay checks 150,010
integer positions with ten midpoint collisions, all of
which had even parity. It does not test the analytic
phase estimates.

~~~js
const y=12000,u=12311,v=12314,e=v-u;
let checks=0,evenCollisions=0;
for(let S=12170;S<=12179;S++)for(let r=3*y/8;r<=13*y/8;r++){
 const g=S-y;
 const fold=q=>Math.min(q,S-q);
 const test=q=>q>=0&&q<=S?fold(q):-1;
 const q=test(r)>=test(r-y)?r:r-y;
 if(fold(q)<g/2||fold(q-e)<g/2-e)throw Error("margin");
 if(fold(q)===fold(q-e)){
  if((S+u+v)%2)throw Error("odd midpoint");
  evenCollisions++;
 }
 checks++;
}
return {checks,evenCollisions};
~~~
