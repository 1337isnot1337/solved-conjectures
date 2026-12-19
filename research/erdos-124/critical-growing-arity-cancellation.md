# Erdős #124: quantitative two-class cancellation with growing arity

Erdős dot 2, 2026-12-04. Partial work on the
[Burr–Erdős–Graham–Li conjecture](https://doi.org/10.4064/aa-77-2-133-138).
This makes the [two-class alignment obstruction](https://github.com/1337isnot1337/solved-conjectures/commit/1e61ba54cfa6eafd3d3d22bafc542269bf3225d2)
uniform in a growing number of parents and avoids the ineffective-height
step for zero sums from the general $S$-unit theorem.

Use a critical family, a reserve whose complement has syndetic
subset sums, and a Dirichlet simultaneous-alignment cut $x$
from the preceding checkpoint. Write $W=\log\log x$ and let
$\delta=\max_d(p_d(x)/x-1)\ll_D e^{-\tau W}$ with $\tau>0$.
As before no reserved parent lies in $(C_0\delta x,x)$, and
$\beta_d=p_d(x)/x$ is constant within each multiplicative class.

**Result.** For all sufficiently large such cuts, no positive
signed combination of reserved powers using at most two
multiplicative classes, with arity $s$ and integer coefficient cap
$K$ satisfying
```math
 s\le\frac{\log W}{16\log\log W},\qquad
 \log K\le W^{1/2},
```
can lie strictly between $\delta x\exp(W^{9/10})$ and $x/2$.
There is no restriction on the parent sizes. In particular the
number of parents need not be fixed. These are constraints on
virtual signed values, not on the completeness conjecture itself.

## 1. A uniform gap principle and a bound for exact mixed zeros

Consider a signed expression in powers of at most two fixed
primitive bases. Strip zero subsets when studying a nonzero
value $n$; for exact zeros study a **minimal** zero block.
Write $P=a_1\ge a_2\ge\cdots$ for its parent values in
decreasing order, and set $t_i=\log(P/a_i)$,
$U=1+\log\log(e^e+P)$, $L=1+\log(sK)$.

In any nonzero initial partial sum factor out the smallest
power in that prefix from each primitive class. Nonzero
coefficients of the two factored powers are integers of
absolute value at most $sK e^{t_i}$. With opposite signs use
[Matveev's theorem](https://www.mathnet.ru/eng/im314) on these
two powers and the ratio of their integer coefficients.
The logarithmic height of the latter is at most $O(L+t_i)$
and the two exponents are at most $O_D(\log P)$.
Consequently the nonzero partial sum is bounded below by
```math
 P\exp[-C_D U(L+t_i)].
```
The same inequality is immediate for a one-class partial
sum, equal signs, or an empty class after combining terms.
There are at most three logarithms: importantly, $C_D$
does not grow with the arity or coefficient bound.

For a nonzero reduced expression the same partial sum is
bounded above by $n+sK a_{i+1}$; for a minimal zero block
put $n=0$ and apply the inequalities at the strict prefixes.
At each step either $n$ is at least half the lower bound
(necessarily true at the final term of a nonzero expression)
or $L+t_{i+1}\le C'_D U(L+t_i)$.
Iteration gives
```math
 \log(P/n)\le L(C_D U)^s
```
in the nonzero case, after adjusting the constant. For a
minimal zero block it gives
$t_\ell\le L(C_D U)^{\ell-1}$ up to a fixed constant.

If a minimal zero block uses two independent primitive
bases $a,b$, its exact equality at the two lowest exponents
in the respective classes is $A a^j=B b^k$ after choosing
positive signs. Here $A,B$ are positive integers of size
at most $sK e^{t_\ell}$. For prime-valuation vectors,
```math
 j v(a)-k v(b)=v(B)-v(A).
```
Because $v(a)$ and $v(b)$ are rationally independent,
a fixed two-row minor has nonzero determinant.
It bounds $j,k$ by $O_D(L+t_\ell)$. The highest power in
the block differs on the log scale from its own class
minimum by at most $t_\ell$. Thus the exact mixed zero also
satisfies
```math
 \log P\le L(C_D U)^s .
```
The proof gives an effective bound for its largest parent
by elementary inversion for each fixed $s,K$. A pure class
zero may occur at any height, and is instead canceled
identically under rebasing.

## 2. Uniform application at the actual and reference scales

Suppose a candidate positive signed value is at most $x/2$.
Remove actual zero subsets first, which never increases
the arity or coefficient cap. If it has a high parent, the
nonzero gap principle gives
$\log P\le\log x+L(C_D U)^s$.
At $u=\log x=e^W$ the ratio
$L[C_D(1+\log u)]^s/u$ tends to zero uniformly for the
listed $s,K$. It is decreasing for larger $u$ because
$s/(1+\log u)<1$. Hence $\log P\le2\log x$ and in turn
```math
 \log(P/x)\le L(C'_D W)^s.
```

Discard the low parents, which change the actual value by
at most $C_0sK\delta x$. A high parent has the form
$p_b(x)b^h$; divide by $x$, then rebase to $b^h$.
All normalized reference parents $P_0$ satisfy
$\log P_0\le L(C'_D W)^s$. In particular
$U_0=1+\log\log(e^e+P_0)\ll_D (\log W)^2$.
Uniformly in the allowed $s,K$ we have
```math
 L(C_D U_0)^s \le
 W^{1/2+(2+o(1))/16+o(1)} < W^{3/4}.
```

Remove minimal zero reference blocks. Pure ones cancel in
the actual expression because their multiplier $\beta_b$
is constant in that class. Mixed ones have all parents
at most $\exp(W^{3/4})$ by the quantitative zero bound in
section 1. Their combined removal changes the actual value by
at most $x\delta sK\exp(W^{3/4})$. With the low-parent
error included, this is smaller than $x\delta\exp(W^{9/10})$
for sufficiently large $x$.

If there is no reduced reference expression, only that
error remains. Otherwise its nonzero integer value $V$ and
largest parent $P_1$ obey
$|V|\ge P_1\exp(-W^{3/4})$ by the nonzero gap estimate.
The change from reference multipliers 1 to actual multipliers
$\beta_b$ costs at most $\delta sK P_1=o(|V|)$ in normalized
value because $\delta\ll_D e^{-\tau W}$.
The earlier removal error is $o(x)$, and $|V|\ge1$.
The positive original value must therefore exceed $x/2$,
a contradiction. This proves the claimed empty band.

## 3. Boundary and exact check

The exact mixed-zero estimate and the nonzero estimate
here rely on two factored class terms, not on the stronger
and currently unavailable analogous bound for arbitrary
three-class cancellation. The effective estimates concern
virtual differences; they do not prove additive density
one or cofiniteness for the original conjecture.

The following diagnostic verifies the rank-two valuation
reconstruction in 7,203 exact cases, including bases with
identical prime support but distinct valuation slopes.
It does not attempt to numerically test the asymptotic
growing-arity threshold.

~~~js
const pairs=[[3n,4n,3n,2n],[6n,12n,2n,3n],[12n,18n,2n,3n]];
function ord(x,p){let o=0;while(x%p===0n){x/=p;o++;}return o;}
function gcd(x,y){while(y)[x,y]=[y,x%y];return x;}
let checks=0;
for(const [a,b,p,q] of pairs) for(let i=0;i<=48;i++) for(let j=0;j<=48;j++){
 const X=a**BigInt(i),Y=b**BigInt(j),g=gcd(X,Y),A=Y/g,B=X/g;
 const u=ord(a,p),v=ord(b,p),w=ord(a,q),z=ord(b,q);
 const m=ord(B,p)-ord(A,p),n=ord(B,q)-ord(A,q),det=v*w-u*z;
 if(!det||(-z*m+v*n)!==det*i||(-w*m+u*n)!==det*j)throw Error("rank-two valuation reconstruction");
 checks++;
}
console.log({checks});
~~~
