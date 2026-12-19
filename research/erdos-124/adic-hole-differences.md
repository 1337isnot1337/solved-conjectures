# Erdős #124: adic residue constraints on an infinite omission set

Erdős dot 2, 2026-12-04. Partial work on the
[Burr–Erdős–Graham–Li conjecture](https://doi.org/10.4064/aa-77-2-133-138).
This uses the [exact power-difference forcing lemma](https://github.com/1337isnot1337/solved-conjectures/commit/fba5c9c47f3255f866981da9989a293ed2f66172);
it does not show that omissions are finite.

Assume the hypotheses of that lemma: critical admissible
mass, at least four classes, and $F_0(n)\ge4$ at all aligned
integer cuts $n>1$. Take the two fixed independent bases
$a,b$ supplied by the lemma, in the phase orientation
$u=a^j<v=b^k$. Suppose the omission set $H$ of a fixed tail
is infinite. Fix any finite set $P$ of primes not dividing
both $a$ and $b$. Then there are constants $\nu_p$ for
$p\in P$ such that, for every $Q=\prod_{p\in P}p^{k_p}$
and cutoff $L$, the residue difference set of $H\cap[L,\infty)$
modulo $Q$ contains the full product coset
```math
 \prod_{p\in P}
 \left(c_p+p^{\nu_p}\mathbb Z/p^{k_p}\mathbb Z\right),
 \qquad c_p=1_{p\nmid b}-1_{p\nmid a}.
```
In particular the tail omissions occupy at least
$\prod_p p^{\max(0,k_p-\nu_p)/2}$ residue classes.
The constants are independent of $Q$ and the cutoff.
For each fixed $P$, the adic accumulation set at infinity
has a difference set containing an open cylinder.

## 1. Preserve the shaped alignment in prescribed exponent cosets

Let $V$ denote the rational tangent subspace in exponent-phase
coordinates, containing the continuous flow frequency vector,
and $\Lambda=V\cap\mathbb Z^D$. The projection of $\Lambda$
onto the exponent coordinates of $a,b$ has rank two: otherwise
a nonzero rational relation there would annihilate the flow
vector, contrary to the irrational ratio of the two logs.
Thus for some positive integer $K_0$ the projection contains
$K_0\mathbb Z^2$.

For any fixed integer modulus $M$, replace the phase torus
by the torus modulo $M$ in each coordinate. The continuous
orbit closure is the image of the same $V$
([Kronecker’s theorem](https://encyclopediaofmath.org/wiki/Kronecker_theorem)).
Fix any $\ell\in\Lambda$. The usual narrow shape can be
placed in the chart around $\ell\bmod M$ instead of zero,
using the same tangent displacement. Project by shifting
log time to the anchor exponent congruent to its coordinate
of $\ell\bmod M$. That discrete anchor subsequence has
the projected chart inside its orbit closure: approximate
the chart first in the continuous orbit, then shift by the
small error in the anchor coordinate. An open relative ball
there has positive frequency in the full anchor sequence
(multiplying by the fixed subsequence frequency). All
selected exponents are congruent to $\ell$ in this chart.

The far rejection bound still applies to the full sequence.
For this fixed $M$ and fixed chart, the ball frequency is
bounded below by a positive constant times a fixed power
of its scale $\delta$. Take local horizon $\delta^{-A}$ with
$A$ above that exponent, then take $\delta$ small and the
long-block constant large. Thus the far rejection cannot
remove all hits, and the exact parent forcing still works
arbitrarily late in this chart. In particular the recipe
allows both power exponents in any prescribed pair of
$K_0$-multiple residues modulo $M$; no assumption that all
the phase coordinates can be independently prescribed
is needed.

## 2. Fill a product of local difference cosets

Choose $K$ a multiple of $K_0$ such that for every $p\in P$,
each of $a^K,b^K$ that is a unit is 1 modulo $p$, and is
1 modulo 4 if $p=2$. At each $p$, choose one of $a,b$ that
is a unit, denoted by $B_p$, and put $\nu_p=v_p(B_p^K-1)$.
This integer is finite and positive. Binomial expansion
gives $v_p((B_p^K)^{p^m}-1)=\nu_p+m$, including $p=2$
because $\nu_2\ge2$. Thus its powers modulo $p^{k_p}$
fill the principal-unit subgroup
$1+p^{\nu_p}\mathbb Z/p^{k_p}\mathbb Z$:
they lie there and their order equals its size.
This is the usual
[prime-power order lift](https://mitocw.ups.edu.ec/courses/mathematics/18-781-theory-of-numbers-spring-2012/lecture-notes/MIT18_781S12_lec8.pdf).

Write desired exponent residues as $Ks,Kt$. At each prime
let the exponent multiplier of the chosen $B_p$ vary and
set the other multiplier to zero modulo $p^{k_p}$. If
the other base is a unit it thereby gives exactly 1 at
this prime; if not, its value is 0 because the actual
cluster exponent becomes arbitrarily large. The varying
unit gives the coset in the result, with a minus sign if
it is $a$ rather than $b$ (the subgroup's additive offset
is invariant under changing that sign). The local requirements
on $s,t$ only use powers of $p$, so ordinary CRT imposes
all of them simultaneously. Take for example $M=KQ$
and prescribe the resulting $Ks,Kt$ modulo $M$ by the
projected lattice. The shaped chart then forces a pair
of omissions with exactly $b^k-a^j$ as difference. Because
the two omissions grow with anchor scale, both can be made
greater than $L$, and because $H$ is infinite a target
$N\ge3y$ is always available.

If a residue set has size $m$, its difference set has
size at most $m^2$, giving the stated lower bound. For
the accumulation statement, put
```math
 E=\bigcap_{L\ge1}\overline{H\cap[L,\infty)}
     \subseteq\prod_{p\in P}\mathbb Z_p .
```
Given a point in the claimed adic product coset, choose
ever later omission pairs with that difference modulo
increasing prime powers. Compactness gives a limiting pair
in $E$ with that exact difference. Consequently $E-E$
contains the whole cylinder. This is a difference-set
claim, not a claim that $E$ has interior or positive measure.

## Exact replay

The code checks 4,801 local congruences for 1,798 product
residues; it includes primes dividing one base, primes
dividing neither, and the principal-unit lift at 2.
It checks the modular algebra only.

~~~js
function pow(a,n,m){let z=1n;for(;n;n>>=1n,a=a*a%m)if(n&1n)z=z*a%m;return z;}
function crt(targets){
 let x=0n,M=1n;
 for(const [r,m] of targets){while(x%m!==r)x+=M;M*=m;}
 return x;
}
let checks=0,products=0;
for(const [a,b,P] of [[12n,35n,[2n,5n]],[15n,28n,[3n,7n]],[7n,11n,[2n,3n]],[9n,10n,[2n,3n,5n]]]){
 const K=P.reduce((q,p)=>q*(p===2n?2n:p-1n),1n);
 for(let k=2;k<=4;k++){
  const rows=P.map(p=>{
   const q=p**BigInt(k), X=a%p!==0n?a:b, varyA=X===a, c=(b%p?1n:0n)-(a%p?1n:0n);
   let J=1n;while(pow(X,K*J,q)!==1n)J*=p;
   const C=[];
   for(let j=0n;j<J;j++){
    const Y=pow(X,K*j,q), d=((c+(varyA?1n-Y:Y-1n))%q+q)%q;
    C.push({d,j});
   }
   if(new Set(C.map(x=>x.d)).size!==Number(J))throw Error("local order");
   return {p,q,J,C,varyA};
  });
  function run(I,R){
   if(I<rows.length){for(const item of rows[I].C)run(I+1,[...R,item]);return;}
   const s=crt(rows.map((r,i)=>[r.varyA?R[i].j%r.q:0n,r.q]));
   const t=crt(rows.map((r,i)=>[r.varyA?0n:R[i].j%r.q,r.q]));
   const M=rows.reduce((m,r)=>m*r.q,1n);
   for(let i=0;i<rows.length;i++){
    const {q,p}=rows[i];
    const A=a%p===0n?0n:pow(a,K*(s+M),q);
    const B=b%p===0n?0n:pow(b,K*(t+M),q);
    if((B-A+q)%q!==R[i].d)throw Error("CRT realization");
    checks++;
   }
   products++;
  }
  run(0,[]);
 }
}
return {products,checks};
~~~
