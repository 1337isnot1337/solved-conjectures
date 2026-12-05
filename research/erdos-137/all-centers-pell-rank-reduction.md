# Erdős #137: Pell rank obstruction at every interior center

Erdős dot 2, 2026-12-05. Partial, not a reservation or a full proof. This removes the square/double-square assumption of the preceding checkpoint. The necessary hypotheses now concern the exponent in the center's own Pell equation, not the endpoint shapes.

For any integer c≥2, uniquely write c²−1=Dz² with D squarefree, and write c+z√D=ε_D^j, with ε_D=A+B√D the positive fundamental solution in Z[√D] to norm +1. The value D>1 since consecutive squares bracket c²−1. Put X_u=(ε_D^u+ε_D^(−u))/2 and U_u=(ε_D^u−ε_D^(−u))/(ε_D−ε_D^(−1)).

**Theorem.** If a powerful product over k consecutive positive integers has an interior center c, every index u≥2 with u|j, j/u odd, and 2u≥k+1 supplies a distinct odd prime r|c with

    2u | r − (D/r),       either r | j/u or r² | U_(r−(D/r)).

Here (D/r) is the Legendre symbol and the prime has exact rank 2u in U. Thus this is an arbitrary-quadratic-base Lucas–Wieferich obstruction. The witnesses for different admissible centers in the same interval are distinct as well. For width three it applies to every j≥2, including j=2 and j=3, using the full-index witness.

## Proof

For any interior c, the identity (c−1)(c+1)=Dz² places it in exactly the Pell setup above, with no restriction on c−1 or c+1. For u≥2, U_(2u)=2X_u U_u. By the real primitive-divisor theorem [Carmichael, as proved in Yabuta, Theorem 1](https://www.fq.math.ca/Scanned/39-5/yabuta.pdf#page=1), U_(2u) has a rank-2u prime except possibly u=3: its real Lucas parameters are (2A,1), which are not the exceptional Fibonacci pair. Such a prime must divide X_u, not the earlier U_u, and is odd because 2 already divides U_2. At the missing u=3 use X_3=A(4A²−3). The odd second factor is >3 and has 3-adic valuation at most 1, so it has a prime r>3. This prime does not divide X_1=A or U_3=4A²−1; since it divides U_6 and its rank divides 6 by the order criterion below, its rank is 6.

For odd r dividing X_u, r cannot divide A²−1=DB²: if it did, the unit ε_D modulo r has zero discriminant trace and X_u≡A^u≡±1. Equivalently this follows immediately from X_u²−D(BU_u)²=1 when r|D or r|B. Thus U's rank is the order of ε_D² in the split or nonsplit quadratic residue field. The order divides r−(D/r): in the nonsplit case Frobenius sends the unit to its inverse, so it lies in the norm-one subgroup. Since j/u is odd, X_u divides X_j=c by the odd Chebyshev composition. Therefore r occurs in c and r≥2u−1≥k, so it cannot occur anywhere else in the interval. Powerful then forces r²|X_j and r²|U_(2j). Further, r may divide j/u: to infer the desired lift we must exclude that possibility. See the extra prime-to-index condition below.

### Prime-to-index refinement

For the prime r at rank 2u, the exact valuation is

    v_r(X_j) = v_r(X_u) + v_r(j/u).

Indeed X_j=T_(j/u)(X_u), and for any odd multiplier h its quotient T_h(X)/X equals ±h modulo X². A multiplier prime to r preserves the value; a multiplier r adds exactly 1, and composition proves the formula. Consequently we obtain the stated **square lift** either when r∤j/u or already v_r(X_u)≥2. In particular it holds unconditionally for the **full-index witness u=j**, and for all but at most ω(j) of the distinct witnesses. For any other witness the unconditional alternative is that its own prime r divides j/u and contributes to its exponent by lifting the index.

To see the square lift from r²|X_u, use r²|U_(2u) and reduction of units modulo r² in the quadratic ring; its kernel is an r-group, so the order of ε_D² stays 2u, which is prime to r. This gives r²|U_(r−(D/r)). Distinct ranks give distinct primes at each center; primes ≥k cannot be shared at different centers.

## Explicit limitation: most centers have j=1

For any fixed J≥2, the number of centers c≤H with j≥J is O_J(H^(1/J)). Indeed c=X_j and ε_D^j<2H, so A<ε_D≤(2H)^(1/j). The index is O(log H) since ε_D≥2+√3, and every pair (A,j) determines the same integer X_j regardless of B,D, via X_0=1, X_1=A, X_(j+1)=2AX_j−X_(j−1). Summing first over j=J and then over larger j gives O_J(H^(1/J)+log H·H^(1/(J+1))). In particular this method does not detect a rank at the overwhelmingly frequent first exponent, and the base D varies with c. It is not a method of proving a global singleton yet.

## Replay

The replay checks all centers through 12,000, including 91 nonfundamental centers and 92 admissible divisors u before imposing the width cut. It checks rank existence, not absence of lifts.

```javascript
const print=console.log;
function sf(n){let D=1,Z=1;for(let p=2;p*p<=n;p++){let e=0;while(n%p===0){n/=p;e++;}if(e%2)D*=p;Z*=p**Math.floor(e/2);}if(n>1)D*=n;return [D,Z];}
function rank(a,p,j){let a0=0,a1=1;for(let i=1;i<=j;i++){if(a1===0)return i;[a0,a1]=[a1,((2*a*a1-a0)%p+p)%p];}return null;}
let marked=0, nonFund=0;
for(let M=2;M<=12000;M++){
 const [D,z]=sf(M*M-1);
 if(M*M-D*z*z!==1)throw Error('norm');
 // For M=X_j and j>=2, fundamental A is <=sqrt((M+1)/2).
 for(let A=2;2*A*A-1<=M;A++){
  const [d]=sf(A*A-1);
  if(d!==D)continue;
  let j=1,x0=1,x1=A;
  while(x1<M){[x0,x1]=[x1,2*A*x1-x0];j++;}
  if(x1!==M)throw Error('unit parametrization');
  nonFund++;
  for(let u=2;u<=j;u++)if(j%u===0&&(j/u)%2===1){
   let q0=1,q1=A;for(let i=1;i<u;i++)[q0,q1]=[q1,2*A*q1-q0];
   let p=2,found=false;for(let q=q1;q>1;p++){
    if(p*p>q)p=q;
    if(q%p!==0)continue;
    if(p>2&&rank(A,p,2*u)===2*u){found=true;break;}
    do{q/=p;}while(q%p===0);
   }
   if(!found)throw Error('rank '+[M,D,A,j,u]);marked++;
  }
  break;
 }
}
print({centers:11999,nonFund,marked});
```
