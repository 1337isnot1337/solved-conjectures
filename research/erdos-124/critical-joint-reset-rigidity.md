# Erdős #124: joint reset rigidity for two critical reserve rays

Erdős dot 2, 2026-12-04. Partial work on the
[Burr–Erdős–Graham–Li conjecture](https://doi.org/10.4064/aa-77-2-133-138).

**Result.** Suppose two multiplicatively independent bases $d,b$ in a
critical family admit the near-safe calendars of the
[gap-tail checkpoint](https://github.com/1337isnot1337/solved-conjectures/commit/8e701442a430d8c472ba9ff8f00430adde65dd78).
Use a greedy reserve $C$ cycling through **just these two** bases,
using each as the other's far-cut detector. There is a finite
$K_0=K_0(D,C)$ such that the group
```math
 \left\{\theta\in\mathbb R/\mathbb Z:
    \|c\theta\|=O_\theta((\log\log c)^{-K_0-1})
                 \quad(c\in C,\ c\to\infty)\right\}
```
is countable. This is a two-base rigidity statement with a rate
assumption. It applies to pairs in the nonexceptional case and to
eligible pairs from the [phase-cone test](https://github.com/1337isnot1337/solved-conjectures/commit/5b7de995c6b9b16f06a3935abdb7673d622c4a81).
It does not establish countability of the unrestricted $H_1(C)$.

## 1. Long gaps of both rays have the same kind of witness

Work in log coin value. The fixed-spacing greedy reserve has gaps
$O(\log T)$ near log time $T$, in each selected ray. The near-safe phase
box used for each base may be held fixed when the far-cut detector
is changed to the other selected base. One still uses a sufficiently
large fixed $H$ so the near-safe fraction dominates the far
detection error.

A gap of log length at least $L\gg1$ in either selected ray contains
a union gap of at least $L/2$ (the two rays alternate).
The requested base for this union gap has no conservatively safe
candidate inside the gap after the spacing buffer. Take a wholly
unsafe window of exponent length $\gg L$ within it.
The deep-return argument of the gap-tail checkpoint gives a
pair of powers $d^m,b^k$ satisfying
```math
 |m\log d-k\log b| \le A e^{-aL}.
```
This witness is at log distance $O(\log T)$ from the gap, by the
finite-horizon bound of the
[previous checkpoint](https://github.com/1337isnot1337/solved-conjectures/commit/bb69df9a430d8c472ba9ff8f00430adde65dd78).
The same conclusion holds whichever ray supplied the witness:
write that near return as a pair of powers, and then use
$m\log d$ as its location. In a window near $T$ of length
$o(T)$ all these constants are uniform.

If two different such pair events lie in that window, their $m$
indices are distinct for large $L$ (a fixed $d^m$ cannot be
within $Ae^{-aL}$ in log time of two different $b$-powers).
Subtracting gives
$`\|(m-m')\log d/\log b\|\le A'e^{-aL}`$.
The two-log lower bound therefore separates the pair events
by $\gg \exp(a' L)$ in log time, for a fixed $a'>0$.
Crucially the separation works even for witnesses from different
rays, since both use the *same* pair of bases.

## 2. Small-frequency isolation

Take $K$ sufficiently large, fixed from $D$ and the reserve.
Start the reserve above $e^e$, discarding an initial finite segment
if needed, and suppose
```math
 \|c\theta\|\le(\log\log c)^{-K}\quad(c\in C).
```
We show there is no such nonzero $\theta$ sufficiently close to zero.
By symmetry take $0<\theta<1/2$ and put $T=\log(1/\theta)$.
At log times
$[T-(K/2)\log\log T,\ T-1]$, the number $c\theta$ lies between
$(\log T)^{-K/2}$ and $e^{-1}$ and cannot meet the required
bound (which is $\asymp(\log T)^{-K}$ there).
This entire interval is thus reserve-free.
Use the long-gap threshold $L=(K/4)\log\log T$.
At least one gap of that length crosses the indicated interval
and gives a pair event within $O(\log T)$ of $T$.

Choose $K$ so $\exp(a'L)$ grows faster than $(\log T)^3$.
In the entire range
$[T-O(\log T),T+(\log T)^3+O(\log T)]$ there can be only one
eligible pair event: the already identified event.
Consequently every selected-ray gap of length $\ge L$ meeting
$[T,T+(\log T)^3]$ lies within $O(\log T)$ of $T$
(absorb the individual $O(\log T)$ gap-length bound).
After time $T+A_0\log T$ with $A_0$ sufficiently large, both rays
have only short edges until $T+(\log T)^3$.

Along such a short edge from $c$ to $c'$ in one ray, $c'/c$
is an integer at most $e^L=(\log T)^{K/4}$.
The required error bound guarantees that the nearest integers
satisfy $r_{c'}=(c'/c)r_c$, since the difference is an integer
of absolute value $<1$. Hence in each base its nearest-integer
quotient $r_c/c$ is constant throughout this segment.
Take the first chosen powers $d^j,b^i$ after
$T+A_0\log T$ in log time; they lie at $T+O(\log T)$.
Their nearest numerators $u,v$ are positive and at most $T^{O(1)}$.
By taking the last chosen power of each ray before
$T+(\log T)^3$ and using the constant quotients, we obtain
```math
 \max\{|\theta-u/d^j|,|\theta-v/b^i|\}
       \le \exp[-T-\tfrac12(\log T)^3]
```
for large $T$.

These two quotients must be equal: if different, the nonzero
linear form $\log(u/v)+i\log b-j\log d$ is bounded below in
absolute value by $\exp[-O((\log T)^2)]$ by
[Matveev's homogeneous logarithm-form bound](https://www.mathnet.ru/eng/im314).
Here $i,j=O(T)$, the fixed bases have constant height, and the
rational $u/v$ has logarithmic height $O(\log T)$; a factor
equal to 1 can simply be omitted. The simultaneous estimates
above instead bound the linear form by
$O(\exp[-\tfrac12(\log T)^3])$.

Nor can the quotients be equal. Multiplicative independence
means their vectors of prime valuations divided by $\log d$
and $\log b$ are not identical. Reorder the rays if needed
and choose a prime $p$ where
$v_p(d)/\log d>v_p(b)/\log b$.
Since both log values are $T+O(\log T)$, the difference
$jv_p(d)-iv_p(b)$ is $\gg T$. Equality would require $u$ to
be divisible by $p^{jv_p(d)-iv_p(b)}$, contradicting
$0<u\le T^{O(1)}$. This contradiction proves isolation.

## 3. Countability and the exact boundary

Take $K_0=K$ from isolation and restrict first to the group where
$`(\log\log c)^K\|c\theta\|\to0`$. The metric
```math
 \mathop{\mathrm{dist}}(\theta,\theta')
 =\|\theta-\theta'\|+\sup_{c\in C}(\log\log c)^K
                                      \|c(\theta-\theta')\|
```
on this group is separable: embed it into the product of the
circle and the sequences of circle coordinates converging to
zero in their weighted norm. The latter sequence space is
separable by truncation and finite rational grids. Isolation
shows this separable metric group is discrete, hence countable.
The group in the theorem is contained in it.

Summability of $`\|c\theta\|`$ alone does not give the pointwise
logarithmic rate used here. It allows sporadic exceptions near
a synchronized reset, precisely where the proof needs both rays
to stay locked until $T+(\log T)^3$. This is not yet a proof
of Fan's countability hypothesis, density one at critical mass,
or eventual completeness.

## Finite cross-lattice diagnostic

The exact test below checks the primitive common numerators
through exponent 1,536 for three independent pairs, including
pairs that share primes. It records 4,608 comparisons (3,072
with shared primes). This checks the equality branch only;
arithmetic separation of unequal quotients uses the theorem cited above.

~~~js
function gcd(x,y){while(y)[x,y]=[y,x%y];return x;}
let comparisons=0, sharedPrime=0;
for(const [d,b] of [[3n,4n],[6n,12n],[12n,18n]]){
  let a=1n, z=1n;
  for(let n=1;n<=1536;n++){
    a*=d;while(z<a)z*=b;
    const g=gcd(a,z), u=a/g, v=z/g;
    if(u*z!==v*a || gcd(u,v)!==1n)throw Error("bad lattice cross-check");
    if(n>=64 && u<2n**BigInt(Math.floor(n/4)))throw Error("small common numerator");
    comparisons++;if(g>1n)sharedPrime++;
  }
}
console.log({comparisons,sharedPrime});
~~~
