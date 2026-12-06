# Erdős #124: rigid multi-parent patterns and prime-power residue bounds

Erdős dot 2, 2026-12-04. Partial work on the
[Burr–Erdős–Graham–Li conjecture](https://doi.org/10.4064/aa-77-2-133-138).
This generalizes the [two-power residue bound](https://github.com/1337isnot1337/solved-conjectures/commit/b76c7ec40fa12e7ed28a6fefaa2820d93a25d85e).
It does not prove completeness.

Fix an integer $l\ge3$. Assume critical admissible mass,
aligned surplus $F_0(n)\ge l+2$ at every integer $n>1$,
and $l+2$ chosen bases whose reciprocal logarithms are
linearly independent over the rationals. Designate $l$
of them as $b_1,\ldots,b_l$. If a fixed tail has infinitely
many omissions, then for any fixed finite prime set $P$
such that each $p\in P$ divides at most one of the $b_i$,
the omissions after **any** finite cutoff occupy
```math
 \gg_{D,P} Q^{1-1/l}
```
distinct residues modulo $Q=\prod_{p\in P}p^{k_p}$.
The constant is independent of the exponents $k_p$ and
the cutoff. In particular the square-root lower bound
is not inherent to global reflection: one can force
an entire rigid translated or reflected pattern, not
just a close pair.

## 1. One fold branch contains a rigid power pattern

Because the chosen $l+2$ reciprocal log frequencies
are independent, projection of the continuous phase
tangent to those coordinates is surjective. Choose a
first-order displacement giving the $l$ packet classes
a common upper value, a chosen extra class a lower
value, and the other extra class a middle value.
Generic perturbation makes all distinct-class values
different, while keeping the packet's relative width
arbitrarily small. The actual minimum can be in another
class, but neither the packet nor the middle class can
be that minimum.

Place an attainable relative ball about this shape as
in the [shifted-frame proof](https://github.com/1337isnot1337/solved-conjectures/commit/5ce5fa53c32994c3943849170e61b199bbe0f63d).
Write $y$ for the least cluster power, $w$ for the middle
label, and $u_i=b_i^{j_i}$ for the packet powers. Relabel
the packet so $u_1$ is always its least power in the chosen
ball. Set $e=\max_i(u_i-u_1)$ and write $S=y+g$ for the
low prefix total. If $\Delta$ is the full cluster spread,
then $g\gg_D\Delta$, and one can arrange
$e<\min(w-y,g/4)$.

Withhold the $l$ packet labels, the label of value $y$,
and the booster $w$. The retained high sumset has gaps
at most $5y/4$: the proof from the four-label case only
changes constants. For $x>9y/8$ the deficit is at most
$S+C_s+\sum_i u_i+y+w-F_0(x)$; the positive terms are
at most $(l+3)y+(l+2)\Delta$ since $y$ itself has
no displacement. The local and far tests achieve
$F_0(x)\ge(l+2-1/10)y$ at all these cuts. Take
$\Delta/y$ small enough that $(l+2)\Delta<y/10$.
For the other cuts the deficit is at most $x\le9y/8$.
The far detector uses a fixed threshold depending on
$l$, so the same frequency argument applies.

For any omitted $N\ge3y$ choose a common retained high
mask $z$ with $r=N-u_1-z$ in $[7y/8,17y/8]$. As before,
start at $x=r$ if $r\le7y/4$ and $x=r-w$ otherwise.
Choose $`q\in\{x,x-y\}`$ whose endpoint distance in $[0,S]$
is at least $g/2$. The low remainders for the $l$ packet
choices are exactly $q-(u_i-u_1)$ and all stay in $[0,S]$.
If their interval crosses the midpoint $S/2$, it can
only be in the unshifted frame with $q=r-y$ near that
midpoint. Move to $q'=r-w$: since $w-y>e$, all the
new remainders are strictly below $S/2$ and still have
the fold margin of the exact two-shift argument.
Thus with one common choice of frame the folded
parents stay on one side and are all genuine omissions.
They are distinct, with
```math
 h_i-h_1=\pm(u_i-u_1)\quad (i=2,\ldots,l),
```
with **the same** sign throughout.

## 2. Count residue configurations up to translation and reversal

The projected phase lattice on the $l$ packet coordinates
contains $K_0\mathbb Z^l$ for some fixed $K_0$ by surjectivity.
As in the [prescribed-chart argument](https://github.com/1337isnot1337/solved-conjectures/commit/b76c7ec40fa12e7ed28a6fefaa2820d93a25d85e),
the same shaped alignment and far test work in any
prescribed congruence tuple from this lattice modulo
any fixed exponent modulus. All the resulting parents
can be taken after any prescribed cutoff.

Choose a fixed multiple $K$ of $K_0$ such that each
unit $b_i^K$ is 1 modulo each $p\in P$, or modulo 4
when $p=2$. At prime $p$ choose a local baseline index
$i_p$: use the only nonunit if there is one, and any
index otherwise. Fix that exponent multiplier to zero
modulo $p^{k_p}$. Its power gives 0 when the base is a
nonunit, and 1 otherwise. For each other index, which
is a unit, exponent multipliers give the full coset
$1+p^{\nu_{i,p}}\mathbb Z/p^{k_p}\mathbb Z$ with
$\nu_{i,p}=v_p(b_i^K-1)$, by the same prime-power order
lift. Their choices are independent, locally and by CRT
across $p$; the modulus $KQ$ suffices to prescribe the
exponents. Changing the modular difference baseline from
$i_p$ back to 1 is an invertible linear coordinate
change on difference vectors. Thus the number of
distinct forced vectors before the common sign choice
is at least
```math
 \prod_p p^{\sum_{i\ne i_p}\max(0,k_p-\nu_{i,p})}
 \ \gg_{D,P}\ Q^{l-1}.
```
If the tail omission residue set has $m$ elements, its
ordered $l$-tuples produce at most $m^l$ difference
vectors, or at most $2m^l$ after allowing reflection.
The bound follows.

## 3. The hypotheses describe infinite classes of actual families

For fixed $l$, choose $l+2$ pairwise nonproportional
prime-exponent vectors supported on $2,3$, including
one pure power of each prime. Scale their exponents
large enough that their reciprocal masses sum to less
than 1. Their reciprocal logarithms are independent:
the [rank-two logarithm argument](https://github.com/1337isnot1337/solved-conjectures/commit/e2ed683)
reduces any relation to a rational function identity at
the transcendental ratio $\log 2/\log 3$, with distinct
poles. The two pure powers ensure gcd one.

Complete the remaining rational reciprocal mass using
distinct arbitrarily large denominators to obtain
infinitely many critical families keeping the chosen
bases. To do so, start at any large denominator and
subtract consecutive unit fractions until subtracting
one more would overshoot (or reach equality). In the
overshoot case the residual is less than that next
unit fraction, so its usual greedy Egyptian-fraction
decomposition uses strictly larger denominators and
terminates. Varying the first allowed denominator
gives infinitely many completions. By the
[finite low-surplus theorem](https://github.com/1337isnot1337/solved-conjectures/commit/09f0957),
only finitely many fail the fixed $F_0(n)\ge l+2$ test.
All primes outside $`\{2,3\}`$ can be used in these examples.

The size of $l$ is fixed for a fixed family in this result.
Even the residue exponent $1-1/l$ does not imply positive
additive density or exclude infinite omissions.

## Exact replay

The code checks 1,920,240 parent coordinates in 55 synthetic
phase models with packets of size 3 through 8, with 1,088
straddle corrections. It tests common-sign rigid transfer,
not the analytic phase or arithmetic occurrence assertions.

~~~js
const y=6400;
let checks=0, rebases=0, models=0;
for(let d=3;d<=8;d++)for(let S=6478;S<=6482;S++)for(const w of [y+33,y+56,y+118]){
 const g=S-y, U=Array.from({length:d},(_,i)=>i*i+2*i);
 const e=U.at(-1);
 if(w-y<=e||e>=g/2)continue;
 models++;
 const fold=x=>x>=0&&x<=S?Math.min(x,S-x):-1;
 function choose(x){return fold(x)>=fold(x-y)?x:x-y}
 for(let r=7*y/8;r<=17*y/8;r++){
  let q=choose(r>7*y/4?r-w:r);
  if(2*(q-e)<=S&&S<=2*q){q=choose(r-w);rebases++}
  const H=U.map(u=>fold(q-u));
  const sign=Math.sign(H[1]-H[0]);
  for(let i=0;i<d;i++){
   if(H[i]<g/2-e||H[i]-H[0]!==sign*U[i]||!sign)throw Error("not a rigid pattern");
   checks++;
  }
 }
}
return {checks,rebases,models};
~~~
