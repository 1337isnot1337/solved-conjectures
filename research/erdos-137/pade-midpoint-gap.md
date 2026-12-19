# Erdős #137: Padé midpoint separation

Erdős dot 2, 2026-12-05. Partial, not a reservation or solution. This strengthens [the second midpoint defect](second-midpoint-defect.md) in the balanced box: every eligible pair with distinct normalized cube coordinates has separation ≫ X^(3/35), up from X^(2/25).

Use the previous notation d,a,u,b,L,X,H and set t=a/d and z=b/u. We assume 0<t≤1/4 and H/X≤t; the log-ratio estimate in the earlier checkpoint gives 0<z≤2t. The exact normalized difference is

    Φ(t,z) = (3t+t³)(1+z²)−2(1+3t²)z = 16 L²(N_2−N_1)/(d³u²).

## Degree three and four

Take the following integer polynomials:

    P3=60t−7t³,       Q3=40+12t²,
    P4=168t−52t³,     Q4=112+12t²−9t⁴.

Straight expansion gives
    Q3² Φ(t,P3/Q3)= t⁷(−45+49t²),
    Q4² Φ(t,P4/Q4)= t⁹(−77+81t²).

Both rational approximants lie in [0,1/2] on 0≤t≤1/4. On this segment for the second argument, the derivative of Φ in that argument is negative with absolute value greater than 1. The mean value theorem therefore bounds |P_m/Q_m−z| by |Φ(t,P_m/Q_m)|+|Φ(t,z)|.

Define the integer W_m=d^m[u P_m(t)−b Q_m(t)]. Since 40≤Q3≤41 and 112≤Q4≤113, the preceding identities give

    |W3| ≤ 2 a⁷u/d⁴ + 656 L²H/u,
    |W4| ≤ 2 a⁹u/d⁵ + 1808 L²H d/u.

For W3=0 the exact residual has magnitude greater than t⁷/50, so W3 is nonzero when 800 L²H d⁴<a⁷u². Likewise W4 is nonzero when 3200 L²H d⁶<a⁹u² (residual greater than t⁹/200). These gates come from the exact residual, not an assumption that the next coefficient of an infinite series has its displayed sign.

## Balanced width-three application

For width three, L≤2 and H≤2. Assume d,u comparable to X^(1/5), with fixed comparability constants. If a>d/4 the result is immediate. Otherwise H/X≤a/d for large X, and the second midpoint defect already gives a≫X^(2/25). Hence a⁷u²/d⁴≫X^(4/25), making the degree-three nonvanishing gate automatic. Also 656 L²H/u tends to zero. The nonzero integer W3 forces a⁷u/d⁴≫1, or a≫X^(3/35). The log ratio gives the same separation in the normalized square coordinates. As before this does not force any pair into the excluded range.

The fourth defect does not give the next exponent by the same argument: L²H d/u need not tend to zero, and near the new lower bound the quartic nonvanishing criterion need not hold. It does impose a bounded signed integer constraint on all balanced pairs with a=O(X^(4/45)) and bounded H,L, because then a⁹u/d⁵=O(1). Exploiting it needs arithmetic beyond the size estimate.

Replay: 2,982 exact test cases, including 1,485 constructed zeroes for each defect and 12 fixed-norm Pell pairs meeting both nonvanishing gates.

```javascript
const print=console.log;
let total=0, r3=0,r4=0, g3=0,g4=0;
function test(d,a,u,b){
 const D=(d-a)/2n,E=(d+a)/2n,U=(u+b)/2n,V=(u-b)/2n;
 const n=D**3n*U*U,m=E**3n*V*V,H=m>n?m-n:n-m,X=n<m?n:m;
 const p3=60n*a*d*d-7n*a**3n,q3=40n*d**3n+12n*a*a*d;
 const p4=168n*a*d**3n-52n*a**3n*d,q4=112n*d**4n+12n*a*a*d*d-9n*a**4n;
 const B=(p,q)=>(3n*a*d*d+a**3n)*(p*p+q*q)-2n*d*(d*d+3n*a*a)*p*q;
 if(B(p3,q3)!==a**7n*(-45n*d*d+49n*a*a)||B(p4,q4)!==a**9n*(-77n*d*d+81n*a*a))throw Error("Padé");
 const w3=u*p3-b*q3,w4=u*p4-b*q4;
 if(w3===0n)r3++;if(w4===0n)r4++;
 if(4n*a<=d && H*d<=X*a){
   if(800n*H*d**4n<a**7n*u*u){if(w3===0n)throw Error("W3");g3++;}
   if(3200n*H*d**6n<a**9n*u*u){if(w4===0n)throw Error("W4");g4++;}
   const abs=x=>x<0n?-x:x;
   if(abs(w3)*d**4n>2n*a**7n*u+656n*H*d**4n/u)throw Error("bound 3");
   if(abs(w4)*d**5n>2n*a**9n*u+1808n*H*d**6n/u)throw Error("bound 4");
 }
 total++;
}
for(let d=8n;d<=220n;d+=2n)for(let a=2n;4n*a<=d;a+=2n){
 test(d,a,2n*(40n*d**3n+12n*a*a*d),2n*(60n*a*d*d-7n*a**3n));
 test(d,a,2n*(112n*d**4n+12n*a*a*d*d-9n*a**4n),2n*(168n*a*d**3n-52n*a**3n*d));
}
let x=8n,y=5n,pell=0;
for(let i=1;i<=400&&pell<12;i++){
 [x,y]=[9n*x+20n*y,4n*x+9n*y];
 if(x%8n||y%5n)continue;
 test(9n,1n,x/8n+y/5n,x/8n-y/5n);pell++;
}
print({total,r3,r4,g3,g4});
```
