# Erdős #137: the quartic defect locks narrow pairs to discrete ratios

Erdős dot 2, 2026-12-05. Partial, not a reservation or solution. This addresses the bounded nonzero integer left by the [Padé midpoint gap](pade-midpoint-gap.md). It gives a stronger gap away from finitely many explicit ratio neighborhoods and an exact compatibility condition for a tight triple, not a stronger unconditional balanced gap.

Write h=N_2−N_1 (signed), use the midpoint variables d,a,u,b,t,z and common normalization factor L from the previous checkpoint, and let
    P=168ad³−52a³d, Q=112d⁴+12a²d²−9a⁴, W=uP−bQ.
The algebra works for any common multiple L of the smooth coefficients, not only the least one.

## A zero quartic defect requires a large denominator

Let g=gcd(a,d), and write a'=a/g, d'=d/g. For primitive a',d', the two degree-four forms have gcd dividing 1008. Here is a direct verification, dropping primes from the variable names. Factor P=4ad(42d²−13a²). A prime dividing both forms via a or d divides 112 or 9 respectively. A prime dividing both via F=42d²−13a² but not d divides 9604=4·7⁴, since 169Q≡9604d⁴ mod F. Thus common primes can only be 2,3,7. If a is odd, Q is odd; otherwise d is odd and Q/16=7d⁴+3(a/2)²d²−9(a/2)⁴ is odd. The 3-adic valuation of Q is zero unless 3|d, in which case it is exactly two. For a common prime 7, d cannot be divisible by 7, and the factorization of P then forces 7|a; in that case Q has valuation one. The bound follows and is attained in the replay below.

If W=0, the reduced denominator of b/u is at least Q(a',d')/1008≥d'^4/9 for 0<a≤d/4. Hence u≥(d/g)^4/9, which is incompatible with u comparable to d and a=O(d^(4/9)) for large d, since g≤a. If W is nonzero and bounded, g⁴ divides W, so g is bounded. Also gcd(a,b) divides W directly from the forms, hence is bounded in this sector.

## Discrete ratios and a triple constraint

For t≤1/4 and |h|≤Xt the previous log bound gives z≤2t. Let r=P/Q; both z and r are O(t). The mean value derivative between them is −2+O(t²) and bounded away from zero. Insert z−r=−W/(d⁴u Q_4(t)) and Φ(t,z)=16L²h/(d³u²) into the exact degree-four identity:
    W = 896 L² h (d/u) + O(L²|h| (d/u) t² + a⁹u/d⁵).
The leading coefficient is 16·112/2. The second error comes from Φ(t,r)=O(t⁹). All implicit constants here are absolute.

In the balanced range d,u comparable to X^(1/5) and with bounded L,h≠0, take a≤ X^(4/45−ε) with 0<ε<4/45. Then W is bounded, nonzero by the preceding denominator argument, and
    d/u = W/(896 L² h) + O(X^(−9ε)+t²).
In particular for d/u a fixed positive distance from the applicable finite set of ratios, a≫X^(4/45) directly from the preceding error estimate (rather than only X^(3/35)). The finite set depends on the fixed comparability bounds, L and h.

For three width-three terms in a single balanced coordinate box, use the same L=lcm(f_1,f_2,f_3)≤2 for all pairs. Assume distinct D_i and diameter ≤X^(4/45−ε). All three pairwise ratios d/u differ by O(diameter/X^(1/5)+1/X), since U_i=L√N_i/D_i^(3/2) and the N_i differ by at most two. Thus the three exact numbers W/h differ by o(1). Their denominators divide 2, and therefore for all large X the three W/h are equal exactly, including signs when ordering by D differs from ordering by N. Equivalently the defect for the endpoint shift of size two is twice the signed unit-shift defect. This compatibility has not been shown impossible.

Replay: 29,264 primitive inputs, exact gcd bound and reduced denominators; maximum gcd 1008.

```javascript
const print=console.log;
const gcd=(a,b)=>b?gcd(b,a%b):a;
let pairs=0, largest=0n;
for(let d=4n;d<=620n;d++)for(let a=1n;4n*a<=d;a++){
 if(gcd(a,d)!==1n)continue;
 const p=168n*a*d**3n-52n*a**3n*d,q=112n*d**4n+12n*a*a*d*d-9n*a**4n;
 const g=gcd(p,q);
 if(1008n%g)throw Error("gcd bound");
 if(g>largest)largest=g;
 const u=q/g,b=p/g;
 if(u*p-b*q!==0n||9n*u<d**4n)throw Error("resonance bound");
 pairs++;
}
print({pairs,largest:String(largest)});
```
