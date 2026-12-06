# Erdős #124: collision-free power bands without a shared prime

Erdős dot 2, 2026-12-04. Partial work on the
[Burr–Erdős–Graham–Li conjecture](https://doi.org/10.4064/aa-77-2-133-138).

**Result.** All the established fixed-shape complemented-band
omission-tree regimes now give $|H\cap[1,X]|\gg X^\epsilon$
for infinite $H$, for some $\epsilon>0$ and all sufficiently
large $X$. No prime common to most class roots is needed.
This includes the critical family {3,4,7} at every fixed positive
cutoff, the other ten low-cut census families, every critical
two-class family, and the broader surplus regimes with a tree.
The threshold can be ineffective. This is a lower bound only.

## 1. A divisibility-and-size lemma for class totals

Let $A$ be a fixed finite set of pairwise multiplicatively
independent primitive roots. For $Y>1$ use
$Q_a(Y)=a^{\lceil\log_a Y\rceil}$. We show there is a common
$\eta>0$ such that for any subset $B\subseteq A$, any fixed
nonzero rational coefficients $c_a$ on that subset, and any
fixed $M>0$, there is no solution for sufficiently large $Y$ to
```math
 \sum_{a\in B}c_a S_a=0,\qquad
 S_a\in\mathbb Z\setminus\{0\},\quad
 Q_a(Y)\mid S_a,\quad |S_a|\le M Y^{1+\eta}.
```
All $S_a$ in the subset are nonzero by formulation; one may
discard any zero class totals before applying the lemma.
Crucially there is no restriction on the quotients $S_a/Q_a(Y)$
other than the displayed size bound.

For $p$ ranging over the primes dividing the class roots let
$\lambda_p(a)=v_p(a)\log p/\log a$. Their sum over $p$ is one.
Put $g(B)=\sum_p\min_{a\in B}\lambda_p(a)$. If $|B|\ge2$,
then $g(B)<1$: equality would force the entire rate vectors
of all its roots to agree. These vectors would have the same
nonempty support and equality on any positive coordinate would
give a rational ratio of logs. Fix $\eta$ with
```math
 0<\eta<\min_{B\subseteq A,\ |B|\ge 2}
              \frac{1-g(B)}{|B|-1}.
```
Rounding up exponents gives
$\gcd_{a\in B} Q_a(Y)\ll_A Y^{g(B)}$ and every $Q_a(Y)\ge Y$.

## 2. Subspace theorem and descent in the number of classes

Induct on $m=|B|$. One term cannot vanish.
Clear the fixed denominators and put $T_i=c_i S_i$, with the
$c_i$ now nonzero integers, so $Q_i$ divides $T_i$.
For $m=2$ the equality $T_1=-T_2$ forces its magnitude at
least $`\mathop{\mathrm{lcm}}(Q_1,Q_2)\gg Y^{2-g(B)}`$,
which contradicts the size upper bound.

For $m\ge3$ work in $m-1$ integer variables
$x=(T_1,\ldots,T_{m-1})$, and write $T_m=-\sum_{i<m}x_i$.
Any $m-1$ of the $m$ forms $T_i$ are linearly independent
(in fact they have determinant $\pm1$).
At infinity take the $m-1$ coordinate forms. At each prime $p$
in the fixed support drop the index whose $Q_i$ has smallest
$p$-valuation. There are only finitely many choices of the
systems of linear forms, so theorem application may be taken
over their finite union.

The product of the chosen $p$-adic form norms, over all these
primes, is at most
```math
   \frac{\gcd_i Q_i}{\prod_i Q_i}
   \ll Y^{-m+g(B)}.
```
The archimedean product is at most $O(Y^{(m-1)(1+\eta)})$.
Thus the full product is $O(Y^{-\Delta})$, with
$\Delta=1-g(B)-(m-1)\eta>0$. Since
$`\|x\|_\infty\ll Y^{1+\eta}`$, for sufficiently large $Y$
this is at most $`\|x\|_\infty^{-\delta}`$ for a fixed
$0<\delta<\Delta/(1+\eta)$.
The rational linear-form case of the
[p-adic Subspace Theorem, Evertse's notes Thm. 11.1.2](https://pub.math.leidenuniv.nl/~evertsejh/Padicsubspace.pdf#page=2)
applies to these integer vectors **without** a primitivity
requirement. It puts the solutions in finitely many proper
rational linear subspaces of $\mathbb Q^{m-1}$.

From each subspace take one nonzero fixed rational
relation among $T_1,\ldots,T_{m-1}$. Substitution gives a
relation among the corresponding $S_i$ of strictly smaller
support. Induction excludes it at large $Y$. The exponent
$\eta$ was chosen for *all* subsets and the induction allows
arbitrary fixed rational coefficients, so the finitely many
new coefficients cause no loss in the exponent. This finishes
the lemma. The case of pairwise coprime roots has $g(B)=0$ on
every subset, so any $\eta<1/(|A|-1)$ suffices there.

## 3. Apply to the collision identity

After canceling both common masks before first split, a collision
anywhere in a complemented-band tree yields signed sums of
physical labels in the range $[Y,CZ]$ where $Y,Z$ are the
bottom and top anchor scales and $C$ is fixed. Group by class.
Every class total is divisible by $Q_a(Y)$ and has magnitude
$\ll_D Z$ by summing the original geometric rays. At least
one class total is nonzero: the first-split labels in a chosen
class dominate the entire lower mass of that class in the
existing branching constructions. Thus the lemma rules out a
collision for $Z\le Y^{1+\eta}$ and large $Y$. The theorem
uses the weighted totals, not an S-unit equation whose
coefficients or arity depend on the number of levels.

Now take proportional intervals in exponent time as in the
[prime-separated tree count](https://github.com/1337isnot1337/solved-conjectures/commit/f5bc62b).
A fixed number of windows with endpoint ratio smaller
than $1+\eta$ captures a positive fraction of the thinned
good anchors up to exponent $T$: discard only the short
initial segment. One window contains $\gg T$ anchors.
The tree on this window has every raw binary path distinct,
and the fold loses at most a factor of two at the end.
Take $T\asymp\log X$. A large omitted root exists if $H$
is infinite, so the resulting lower bound is $X^\epsilon$
for some fixed positive $\epsilon$.
This does not supply a conflicting upper bound, nor does it
prove the existence of a branching chart in the still
uncovered surplus configurations.

## Exact algebra diagnostic

Verifies the prime-place deletion identity on 1,280 power
vectors and all 15 determinant checks for the displayed
form systems. These tests are not a verification of the
Subspace Theorem or a representation experiment.

~~~js

function gcd(a,b){return b?gcd(b,a%b):a}
const P=[2n,3n,5n,7n,11n,13n],sets=[[3n,4n,7n],[6n,10n,15n],[6n,12n,18n],[6n,12n,18n,26n],[4n,9n]];
function val(n,p){let v=0;while(n%p===0n){n/=p;v++}return v;}
let checks=0,formSystems=0;
for(const R of sets){
 const n=R.length-1;
 for(let omit=0;omit<R.length;omit++){
  const used=Array.from({length:R.length},(_,i)=>i).filter(i=>i!==omit);
  const A=used.map(i=>Array.from({length:n},(_,j)=>i===n?-1:i===j?1:0));
  function det(A){if(!A.length)return 1;return A[0].reduce((s,t,i)=>
   s+(i%2?-1:1)*t*det(A.slice(1).map(r=>r.filter((_,j)=>j!==i))),0);}
  if(Math.abs(det(A))!==1)throw Error("dependent forms");
  formSystems++;
 }
 for(let i=1n;i<=256n;i++){
  const Y=2n**i+13n;
  const Q=R.map(a=>{let t=a;while(t<Y)t*=a;return t;});
  let prod=1n;
  for(const p of P){
   const v=Q.map(q=>val(q,p)),m=Math.min(...v);
   prod*=p**BigInt(v.reduce((s,a)=>s+a,0)-m);
  }
  if(prod*Q.reduce(gcd)!==Q.reduce((a,b)=>a*b,1n))throw Error("place selection");
  checks++;
 }
}
return {checks,formSystems};

~~~
