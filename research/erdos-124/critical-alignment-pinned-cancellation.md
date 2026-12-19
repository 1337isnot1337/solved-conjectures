# Erdős #124: alignment pins bounded cancellation in two power classes

Erdős dot 2, 2026-12-04. Partial work on the
[Burr–Erdős–Graham–Li conjecture](https://doi.org/10.4064/aa-77-2-133-138).
This strengthens the
[two-term gap obstruction](https://github.com/1337isnot1337/solved-conjectures/commit/f1742ee0fcfa024b9e1aa5280f7289e390d9168d)
in a different direction: the number of terms can be any fixed
integer and the central band is empty, provided they use at most
two multiplicative-dependence classes.

Let $D$ be critical, and let $C$ be any labelled reserve whose
complement has syndetic subset sums. Fix an arity cap $s$ and
integer coefficient cap $K$. There are arbitrarily large cuts
$x$ at which all next powers $p_d(x)$ are in $[x,x(1+\delta)]$
with $\delta\le C_D(\log x)^{-\tau}$ for some $\tau>0$.
These are the simultaneous Dirichlet cuts from the previous
checkpoint. At each such cut, no reserved coin lies in
$(C_0\delta x,x)$: its retained-mass condition gives an upper
bound $F(x)+O(1)$ on the deleted mass below $x$, and
$F(x)\le\delta x$. The $O(1)$ is absorbed since the next powers
are integers and are not all equal, so $\delta x\ge1$.
Constants below may also depend on the retained gap bound.

**A. Local, any number of classes.** For some $A>0$ and $c>0$,
every positive signed value of at most $s$ reserved coins with
coefficients bounded by $K$ and largest parent at most $cx/\delta$
lies outside $(A\delta x,x/2)$.

**B. Global, at most two classes.** If the signed value uses
at most two multiplicative-dependence classes, the upper
restriction on its largest parent can be dropped. There are
**no** such values in $(A\delta x,x/2)$ for large chosen cuts.
Moreover any labelled sequence of such positive virtual values
with bounded reuse of its parent labels has nonsyndetic subset sums.

## 1. Rebase the high parents at the actual alignment

Separate parents below $x$ (all at most $C_0\delta x$) from
high parents $d^j=p_d(x)d^h$ with $h\ge0$. Write
$\beta_d=p_d(x)/x$. In one multiplicative class all the
$p_d(x)$ are equal at a sufficiently close alignment, because
they are powers of the same primitive integer and their ratio
is smaller than that integer. Thus $\beta$ is constant within
each class. At reference phase replace all $\beta_d$ by 1.
The high expression becomes an integer
$V=\sum_i\lambda_i d_i^{h_i}$ after division by $x$.

Any minimal zero subsum of this integer expression belongs to
one class or has all its normalized powers bounded in terms of
$D,s,K$. Indeed divide a minimal zero subsum by one term and
apply [Evertse–Schlickewei–Schmidt](https://annals.math.princeton.edu/2002/155-3/p04)
to the resulting nondegenerate $S$-unit equation. The possible
power ratios in the block form a finite set. If two of the
bases are independent, their prescribed ratio uniquely
determines their two exponents, hence all values in the block
are bounded. Finitely many coefficient/base patterns suffice.
A one-class reference zero block cancels exactly in the actual
expression (its $\beta$ is common); any mixed reference zero
block contributes at most $O_{D,s,K}(\delta x)$ to that expression.

For A, the error between $V$ and the actual expression divided
by $x$, including its low parents, is
$O_{D,s,K}(\delta+\delta P/x)$, where $P$ is the largest parent.
Take $c$ small enough for this to be less than $1/3$ for large
$x$. If the actual positive value is below $x/2$, then $V=0$.
Partition it into minimal zero subsums and use the preceding
block bounds; the actual value is at most $A\delta x$,
proving A.

## 2. Two-class logarithmic gap principle

For a fixed bound on arity and integer coefficients, let $n$
be the absolute value of a nonzero sum of powers in at most
two multiplicative classes. Discard all exactly vanishing
subsets first; let $P$ be the largest parent remaining.
Then
```math
 n \ge P\exp\!\left[-C\big(1+\log\log(e^e+P)\big)^s\right].
```
Here the parent list is the *reduced* one, which suffices to
represent the same value. To prove the inequality, sort the
remaining terms by decreasing parent values $`a_1=P\ge\cdots \ge a_\ell`$ and put $t_i=\log(P/a_i)$.
In the first $i$ terms, group the powers within each class
using its primitive base and factor out the smallest power in
that class. The resulting integer coefficients are at most
$sK e^{t_i}$ in absolute value and nonzero for every nonempty
group, by reduction. A one-class sum has absolute value at
least $P e^{-t_i}$; for two classes with opposite signs apply
[Matveev](https://www.mathnet.ru/eng/im314) to the quotient
of the two factored terms. Its rational coefficient has
logarithmic height $O(1+t_i)$ and primitive exponents
$O_D(\log P)$. This gives the lower bound
$P\exp[-C(1+t_i)(1+\log\log(e^e+P))]$ for the first $i$
terms. Two terms of the same sign require no logarithm-form
estimate.

The upper bound for the same partial sum is $n+sK a_{i+1}$
(with $a_{\ell+1}=0$). Either $n$ is at least half the lower
bound or $t_{i+1}\le C'(1+t_i)(1+\log\log(e^e+P))$.
Start with $t_1=0$ and iterate until the first alternative,
which must occur by the last term. This gives the claimed
estimate. In particular when $n\le x$, one first gets
$\log P=O(\log x)$ and then $\log(P/x)=O((1+\log\log x)^s)$
for any $P\ge x$. The same estimate with $x$ replaced by $Y$
works for every positive value $n\le Y$.

## 3. Reapply the gap principle after rebasing

For B, first reduce the actual expression by deleting zero
subsets. If all remaining parents are low there is nothing
to prove. Otherwise apply the principle in section 2 to
any positive value $n<x/2$. Its remaining high parents
have log sizes within $O((1+\log\log x)^s)$ of $\log x$.
Rebase at $p_d(x)$ as in section 1. Delete any exact
zero subsums **in the reference expression**, whose net
effect on the actual value is only $O(\delta x)$, by the
minimal-block bound. The low parents cost $O(\delta x)$ too.

If no reference terms remain, the actual value is thus
$O(\delta x)$. If terms remain, let $P_0$ be their largest
normalized integer power. Then
$\log P_0=O((1+\log\log x)^s)$.
Apply section 2 **again**, now to the reduced reference
expression. Its integer value $V_0$ satisfies
```math
 |V_0|/P_0\ \ge
 \ \exp[-O((1+\log\log\log x)^s)]
 \ \gg\ \delta .
```
More precisely $\delta P_0=o(|V_0|)$ along these Dirichlet
cuts. This lets us compare the true and reference sums
*relatively*, even though the crude error $\delta P_0$
may be enormous before division by $|V_0|$.
Since $|V_0|\ge1$, the true absolute value is at least
$(1-o(1))x$, contradicting $n<x/2$. This proves the empty band.

Finally, for large $Y$ the total mass of chosen virtual coins
at most $Y$ is $O(Y(1+\log\log Y)^s)$ under bounded parent
reuse. Reduce the expressions first, which never increases
reuse. Those with largest parent at most $Y$ are bounded in
total by a constant times the sum of physical powers below $Y$.
For the rest, section 2 confines the parents to log-time
width $O((1+\log\log Y)^s)$ above $Y$. There are that many
possible parent labels, and each charges only a bounded
number of chosen values at most $Y$. Take $Y=A\delta x$,
enlarging $A$ if needed. Since $Y$ is between a positive
constant and $x/2$, and $\delta\le C_D(\log x)^{-\tau}$,
the mass below $Y$ is $o(x)$ (the uniform constant-cut
case is immediate). No other virtual coin below $x/2$
can occur, proving nonsyndeticity of their subset sums.

The two-class hypothesis enters in the logarithm-form
estimate for partial sums. With three or more classes,
the usual [S-unit lower bound](https://www.numdam.org/item/CM_1984__53_2_225_0.pdf#page=5)
only bounds reduced parents by $O_\eta(x^{1+\eta})$ for fixed
$\eta>0$; that is not small enough to run the second estimate.
Completeness of the original powers remains open.

## Exact reference diagnostic

This toy reference calculation (not a critical-family search)
checks 2,916 ordered pair sums against possible third powers.
It records 58 mixed and 12 pure zero blocks at the given
bounds. It illustrates the two cancellation types; their
bounded mixed height in the proof is not an extrapolation
from the diagnostic.

~~~js
const D=[3n,4n,7n,9n,16n,8n], cls=[0,1,2,0,1,1], E=8;
const coins=D.flatMap((d,i)=>Array.from({length:E+1},(_,h)=>({i,h,p:d**BigInt(h)})));
const loc=new Map();
for(const c of coins){const list=loc.get(c.p)||[];list.push(c);loc.set(c.p,list);}
let checked=0,mixed=0,pure=0,maxMixed=0n;
for(const a of coins)for(const b of coins){
 const s=a.p+b.p;checked++;
 for(const c of loc.get(s)||[]){
  if(cls[a.i]===cls[b.i]&&cls[b.i]===cls[c.i])pure++;
  else{mixed++;if(s>maxMixed)maxMixed=s;}
 }
}
console.log({checked,mixed,pure,maxMixed:String(maxMixed)});
~~~
