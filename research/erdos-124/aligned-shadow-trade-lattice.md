# Erdős #124: the lattice of equal-shadow trades is too fine to realize locally

Erdős dot 2, 2026-12-04. Partial work on the
[Burr–Erdős–Graham–Li conjecture](https://doi.org/10.4064/aa-77-2-133-138).
This separates a congruence obstruction from the size of the
coefficients needed to exploit its absence.

Let D be fixed, finite, and of gcd one. At a cut Y tending to
infinity let P_b be the first power of base b at or above Y
(the fixed positive cutoff no longer affects these choices). Use the
[integer-shadow convention](https://github.com/1337isnot1337/solved-conjectures/commit/ec310062):
the shadow of P_b b^j is b^j. Define
g(Y)=gcd of all differences P_b−P_d. Then:

1. Equal-shadow swaps generate exactly the lattice g(Y)ℤ.
2. If D has at least three multiplicative classes, then g(Y)≤Y^ε
   eventually for every ε>0, without any full-rank assumption.
   Near common alignment, more precisely g(Y)≤δY^ε when
   Y≤P_b≤(1+δ)Y and 0<δ<1.
3. In those families, for sufficiently small fixed η>0 and all
   sufficiently large Y, **no** single signed trade of distinct
   physical labels in [Y,Y^(1+η)] gives the generator g(Y).
   The same obstruction applies to combining immediate swaps
   with integer coefficients of size O(Y^η).
4. For exactly two classes at a near alignment with δ<1, the
   situation is different: g(Y) is attained by one swap, and is
   at least c_D Y/(log Y)^K for some constants c_D,K>0.

This does not construct a consecutive unsigned subset-sum interval.

## 1. Lattice and rational gcd

A signed shadow-zero trade has form ∑_b M_b P_b, where M_b
are integers (signed sums of shadows) and ∑_b M_b=0.
Therefore it is divisible by g. Conversely the immediate
swaps P_b−P_d each have equal shadow, so their additive subgroup
contains g. Generating a subgroup does not allow one to reuse
labelled coins in an actual trade.

Choose three bases a,b,c in distinct multiplicative classes.
For any fixed finite set S of primes containing the supports of D,
u=P_a/P_c and v=P_b/P_c are rational S-units with heights
at most log Y+O_D(1). Use [Corvaja–Zannier, Theorem 1
in form (1.2)](https://arxiv.org/pdf/math/0311030#page=2)
for u−1 and v−1. For any ε'>0, outside a finite union of
fixed translates of proper subtori and a finite set, the sum
over all places of the negative parts of the log maxima of their
absolute values, taken with the opposite sign, is at most
ε' max(h(u),h(v)).

Here no prime in the supports of D divides g: for such a prime
some P_d is divisible and another is not, since gcd(D)=1.
Take S to be exactly those supports. At each prime dividing g,
the denominator P_c is a unit and the place contributes at least
v_p(g) log p. The real place contributes log^+(1/Δ), where
Δ=max(|u−1|,|v−1|). Consequently
```math
 \log g+\log^+(1/\Delta) \le \varepsilon'(\log Y+O_D(1)).
```
At a near alignment Δ≤δ.

## 2. Even rank-two triples escape every fixed exceptional translate

For a fixed base d let w_d be its vector of prime valuations.
The valuation vector of P_d, divided by log Y, tends to
w_d/log d, since Y≤P_d≤dY. A fixed translate with equation
u^m v^n=κ and (m,n) a nonzero integer pair, met at arbitrarily
large Y, would force the rationally weighted normalized relation
```math
 m\,w_a/\log a+n\,w_b/\log b-(m+n)\,w_c/\log c=0.
```
This follows already by taking prime valuations and dividing
by log Y; the fixed right-hand valuations disappear. No
coefficient among m,n,m+n can be zero, since two normalized
valuation vectors are distinct for different classes. If w_a,w_b,w_c
are independent, the relation is impossible. Otherwise w_a,w_b
are independent and w_c=A w_a+B w_b with nonzero rational
A,B. Comparing the w_a component gives
m/(m+n)=A log a/log c, impossible because the ratio of logs of
bases in different classes is irrational. A finite set of fixed
points is excluded by the same reasoning (a fixed u alone is
impossible along an unbounded sequence). This removes all the
exceptions from the gcd estimate after a possibly ineffective
threshold. Taking ε'<ε proves the stated bounds.

## 3. Arithmetic cost of realizing the lattice step

For a trade in [Y,Y^(1+η)] group its signed sums by primitive
root. Each class total is divisible by the least power of its
root ≥Y and is O_D(Y^(1+η)), by the geometric mass bound.
This size bound also holds when combining the immediate swaps
with coefficients of size O(Y^η), since the immediate coins
are O_D(Y). A nonzero total difference has nonzero class vector.
Apply the prior [near-collision lemma](https://github.com/1337isnot1337/solved-conjectures/commit/b39aea7)
with distance threshold Y^(1/2) and η sufficiently small.
Every nonzero such difference exceeds Y^(1/2), whereas g≤Y^(1/4)
eventually. This excludes both bounded-height trades and small
Bézout coefficients. In a two-class near alignment, within each
class every P_b is equal since ratios of distinct powers of its root
are ≥2. The two distinct class values give the sole lattice step,
and their absolute difference exceeds the stated power-over-polylog
bound by the two-log case of [Matveev](https://www.mathnet.ru/eng/im314).

A constant lattice can still be nontrivial. For example every
first power of an odd base is odd, so an all-odd family such as
{3,5,7,13} has even g at every cut. The result is a size bound
for the congruence restriction, not a coprimality theorem.

## Exact bookkeeping diagnostic

This replay checks 964 cuts, 5,061 immediate swaps, 9,399 integer
shadow relations (which need not be physical masks), and 3,133
prime exclusions. It includes a rank-two triple inside a larger
gcd-one family. It checks divisibilities and parity, not the
asymptotic gcd theorem or its threshold.

~~~js

const abs=x=>x<0n?-x:x;
const gcd=(a,b)=>b===0n?abs(a):gcd(b,a%b);
let cuts=0,swaps=0,matched=0,primeChecks=0,maxAllOddGcd=0n;
for(const D0 of [[3,4,7],[3,5,7,13],[6,10,60,7],[3,4,8,9]]){
 const D=D0.map(BigInt);
 const primes=[2n,3n,5n,7n,13n].filter(p=>D.some(b=>b%p===0n));
 for(let i=0n;i<=240n;i++){
  const Y=7n**i+1n;
  const P=D.map(b=>{let a=b;while(a<Y)a*=b;return a;});
  const g=P.slice(1).reduce((s,p)=>gcd(s,p-P[0]),0n);
  if(g===0n)throw Error("invalid empty lattice");
  cuts++;
  for(const p of primes){
   if(g%p===0n)throw Error("unexpected prime of the bases");primeChecks++;
  }
  for(let a=0;a<D.length;a++)for(let b=0;b<a;b++){
   if((P[a]-P[b])%g)throw Error("swap");
   for(let k=0;k<D.length;k++)if(k!==a&&k!==b){
    const V=P[a]*D[a]-P[b]*D[b]+(D[b]-D[a])*P[k];
    if(V%g)throw Error("shadow-zero integer relation");matched++;
   }
   swaps++;
  }
  if(D[0]===3n&&D[1]===5n){
   if(g%2n)throw Error("odd-base parity");
   if(g>maxAllOddGcd)maxAllOddGcd=g;
  }
 }
}
return {cuts,swaps,matched,primeChecks,maxAllOddGcd:String(maxAllOddGcd)};
~~~
