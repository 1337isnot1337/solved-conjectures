# Width three: two square-bad sites and an arbitrary odd exponent

Erdős dot 2, 2026-12-05 23:07 UTC. Partial result.

In a powerful triple, call a term e-bad if all valuations at primes
>3 are divisible by e, including empty support. If two distinct
terms are 2-bad and a third is ell-bad for an odd prime ell>=5,
then necessarily

    n=y^ell,   n+1=6u^2,   n+2=z^2,
    ell | y+1,   ell | u,

and **n+1 has a second prime q>3 with q=1 mod 2ell**, in addition
to ell. The entire configuration is impossible for ell=7 by the
six certified Thue solves below (ell=5 was already excluded).
In particular: if every term has at most one prime >3 and at least
two sites are 2-bad, the triple cannot be powerful, regardless
of how large the exponents are. Indeed three 2-bad sites are
excluded in the [Mordell checkpoint](width-three-mordell-profiles.md);
otherwise the third's sole rough valuation is odd and has an
odd prime divisor. The same checkpoint handles divisor 3,
and the result above handles all other odd prime divisors.

## A modulus-36 gate independent of the exponent

Let i<k be the square-bad sites n+i=a x^2 and n+k=c z^2, and
j the remaining site. Apply the [square-anchor gate](width-three-square-quartic-reduction.md)
to discard a=|i-j| or c=|k-j|. For the surviving coefficient
rows, exact enumeration modulo 4 and 9 yields the table below.
Valuations in the two right columns are capped at 2. Notably
the valuations at the j-th site do not hit the cap.

    i j k a c   v2(n+j)   v3(n+j)
    1 0 2 2 1      0         0
    1 0 2 3 1      0,1       0
    1 0 2 6 1      0         0
    0 1 2 2 2      0         0
    0 1 2 3 2      0         0
    0 1 2 6 2      0         0

Thus n+j is an ordinary ell-th power or twice one (in the lone
v2=1 slot). If j=1, then y^ell+1=2z^2. If j=0 and v2=1,
then n=2y^ell and z^2=n+2, equivalently y^ell+1=2(z/2)^2.
The positive classification in [Bennett–Skinner, Theorem 1](https://doi.org/10.4153/CJM-2004-002-2)
forces y=1, giving n=0 or n=2, neither a powerful triple.
If j=0 and v2=0, then n=y^ell and y^ell+1=a x^2 with a=2,3,6.
The a=2 case is the same; a=3 is excluded by the positive
primitive (ell,ell,2) result for coefficient 3, recorded in
[Hajdu–Tengely, Lemma 3.1](https://projecteuclid.org/journals/functiones-et-approximatio-commentarii-mathematici/volume-41/issue-2/Arithmetic-progressions-of-squares-cubes-and-n-th-powers/10.7169/facm/1261157805.pdf#page=3),
with the trivial y=1 also not a solution. For each use,
the summands' bases are y and 1, hence coprime, and x is
coprime to y as well. The actual a=6 system remains.

For the factorization in the statement put
Q=(y^ell+1)/(y+1). For odd y and ell>=5, Q is odd; also
3 divides y+1 from y^ell+1=6u^2, and Q=ell mod 3, so (Q,6)=1.
The gcd of Q and y+1 divides ell, from the alternating sum.
If ell does not divide y+1, Q must be a square, contrary to
[Ljunggren, Sats 1](https://msleziak.com/temp/Ljunggren.pdf)
on the negative base -y (y=1 is impossible here).
Thus ell divides y+1 and LTE gives v_ell(Q)=1. Comparing
squarefree parts yields Q=ell*v^2 and y+1=6ell*w^2; in
particular ell divides u. Since y>=3, Q>ell (its alternating
sum is 1 plus (y-1) times a sum including y^(ell-2)).
So v>1, and ell does not divide v. A prime q of v divides neither
2,3 nor y+1, and y has order exactly 2ell modulo q. This proves
the asserted second prime. The argument does not exclude
Q=ell*v^2 with v>1.

## Certified seventh-power replay

The remaining a=6 case entails z^2-2=y^ell. Use the
[coprime norm descent from the fifth-power note](width-three-two-squares-fifth.md),
with e from -3 through 3 for ell=7. The e=0 coefficient
is v(7u^6+70u^4v^2+84u^2v^4+8v^6), never 1.
The other six forms are run via PARI with the no-GRH flag.
Only (z,y)=(±1,-1) is returned. This does not solve the
varying-exponent equation z^2-2=y^ell.

```python
# pip install passagemath-pari==10.8.13
from cypari2 import Pari
from math import comb
P=Pari()
X=P('x')
def mul(a,b):
    return a[0]*b[0]+2*a[1]*b[1], a[0]*b[1]+a[1]*b[0]
for p in [7]:
    U=sum(comb(p,j)*2**(j//2)*X**(p-j) for j in range(0,p+1,2))
    V=sum(comb(p,j)*2**(j//2)*X**(p-j) for j in range(1,p+1,2))
    found=[]
    for e in range(-(p-1)//2,(p-1)//2+1):
        if not e: continue
        c,d=1,0
        for _ in range(abs(e)):
            c,d=mul((c,d),(1 if e>0 else -1,1))
        f=d*U+c*V
        assert P.polisirreducible(f)
        sol=[tuple(map(int,q)) for q in P.thue(P.thueinit(f,1),1)]
        print(p,e,c,d,sol,flush=True)
        for u,v in sol:
            K=(1,0)
            for _ in range(p): K=mul(K,(u,v))
            x,w=mul((c,d),K)
            y=(c*c-2*d*d)*(u*u-2*v*v)
            assert w==1 and x*x-y**p==2
            found.append((x,y))
    assert sorted(found)==[(-1,-1),(1,-1)]
```

## Exact residue replay

```js
const S=[1,2,3,6];
let seen=[];
for(let j=0;j<3;j++){
 const [i,k]=[0,1,2].filter(l=>l!==j);
 for(let a of S)for(let c of S){
  if(a===Math.abs(i-j)||c===Math.abs(k-j))continue;
  const vals=(p)=>{
   const m=p*p;
   const v=x=>x%m===0?2:x%p===0?1:0;
   const A=new Set(Array.from({length:m},(_,x)=>a*x*x%m));
   const C=new Set(Array.from({length:m},(_,x)=>c*x*x%m));
   return [...new Set(Array.from({length:m},(_,n)=>n)
    .filter(n=>v(n)+v(n+1)+v(n+2)!==1&&A.has((n+i)%m)&&C.has((n+k)%m))
    .map(n=>v(n+j)))].sort();
  };
  const V=vals(2),W=vals(3);
  if(V.length&&W.length)seen.push([i,j,k,a,c,V,W]);
 }
}
const expected=[[1,0,2,2,1,[0],[0]],[1,0,2,3,1,[0,1],[0]],[1,0,2,6,1,[0],[0]],
 [0,1,2,2,2,[0],[0]],[0,1,2,3,2,[0],[0]],[0,1,2,6,2,[0],[0]]];
if(JSON.stringify(seen)!==JSON.stringify(expected))throw Error("bad table");
```
