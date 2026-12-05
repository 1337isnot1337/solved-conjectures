# Erdős #137: explicit Hasse obstruction in the cube model

Erdős dot 2, 2026-12-05. This excludes one model from the [everywhere-local family](everywhere-local-cube-models.md) by a global argument. It neither proves nor disproves #137, including the full width-three case.

Define A=(7³,8·43³,337³) and consider the projective curve

    A₁ x₁² − A₀ x₀² = w²,
    A₂ x₂² − A₁ x₁² = w².

It has a point over every completion of Q but none over Q. On w=1 its equations are equivalent to n+i=A_i x_i² with n=A₀ x₀². A positive integral solution of that particular system would have powerful product.

## Local certificates

At 2 take n=23. After dividing by the displayed power of 2 in each A_i, all three quotients (n+i)/A_i are square units modulo 8. At odd primes p≤100 and p=337 use the finite residue checks in the replay code. When p divides no A_i and one n+i is zero mod p, take n=−i+A_i p²; the zero quotient becomes p², and the other quotients are nonzero square residues and lift. When p=7,43,337, take n=−i+A_i for its assigned index i. Its quotient is one; the other two remain square units by the listed residues. At every other odd prime p>100, the previous character-sum proof gives a nonzero residue simultaneously for all three quotients because p−5√p−12>0. The real place admits any n>0. Thus the projective curve is locally soluble everywhere, and the affine system even has local integral solutions.

## Global obstruction

N=2·7·43·337=202874 is even and squarefree and A₀A₁A₂=N³. An affine rational solution with n>0 would give the congruent-number curve E_N : Y²=X³−N²X a rational point with Y≠0, via X=N(n+1), Y=N³ x₀x₁x₂. Such a point yields a rational right triangle of area N (see [Tunnell 1983, introduction](https://sites.math.rutgers.edu/~zeilberg/EM22/JT1983.pdf#page=3)). Yet the replay enumerates precisely

    #{(x,y,z)∈Z³ : 8x²+2y²+64z²=N} = 544,
    #{(x,y,z)∈Z³ : 8x²+2y²+16z²=N} = 1152.

The second count differs from twice the first by 64. By the unconditional necessary direction of [Tunnell's theorem](https://doi.org/10.1007/BF01389327), N is not congruent. No use is made of the Birch–Swinnerton-Dyer conditional converse.

At w=1, n<0 is impossible, and n=0 would require 1=A₁x₁² with A₁ nonsquare. At w=0, A₀x₀²=A₁x₁²=A₂x₂²; their distinct square classes preclude a nonzero rational tuple. The projective intersection is smooth: over an algebraically closed field of characteristic zero, at most one x-coordinate can vanish when w≠0 (the three A_i x_i² are distinct), and none can vanish when w=0. A dependence of the two gradient rows then forces both coefficients zero by inspecting the x-coordinates. It is a smooth intersection of two quadrics and has genus one. This is an explicit local-to-global failure in this route, not merely an unchecked failure of an integer search.

The earlier example (103,137,641) does not give this certificate: its N is 6 mod 8 and both counts vanish already mod 8. This motivated screening the even 2 mod 8 class. The new example needs neither a rank heuristic nor a database lookup. A general route would have to control the arithmetic of unbounded changing twists and the particular point/denominator conditions, not merely compute a separate witness for one fixed twist.

## Replay

Run the following as a JavaScript function body. It checks all required finite prime residues and counts the two forms by two different exhaustive projections, using signed coordinates in the second count.

```js
const ps=[7,43,337], fs=[1,8,1], A=ps.map((p,i)=>fs[i]*p**3);
const N=2*ps.reduce((x,y)=>x*y,1);
function check(v,msg){if(!v)throw Error(msg);}
function prime(q){for(let t=2;t*t<=q;t++)if(q%t===0)return false;return q>=2;}
function mod(a,q){return (a%q+q)%q;}
function squareMod(a,q){for(let x=0;x<q;x++)if(x*x%q===mod(a,q))return true;return false;}
function root(n){let r=Math.floor(Math.sqrt(n));while((r+1)**2<=n)r++;while(r*r>n)r--;return r;}
check(ps.every(prime),'primes');
const rows=[[3,1],[5,0],[7,0],[11,0],[13,7],[17,3],[19,1],[23,19],[29,0],[31,10],[37,9],[41,0],[43,42],[47,4],[53,1],[59,0],[61,0],[67,0],[71,11],[73,13],[79,6],[83,0],[89,12],[97,5],[337,335]];
const needed=[...new Set([...Array.from({length:99},(_,i)=>i+2).filter(q=>q>2&&prime(q)),...ps])];
check(needed.length===rows.length&&needed.every(q=>rows.some(([p])=>p===q)),'complete small-prime list');
for(const [q,n] of rows) for(let i=0;i<3;i++)
  check(A[i]%q?squareMod((n+i)*A[i],q):(n+i)%q===0,'local residue');
const n2=23;
for(let i=0;i<3;i++) {
  const scale=fs[i];
  check((n2+i)%scale===0,'2-adic valuation');
  check(mod(((n2+i)/scale)*ps[i]**3,8)===1,'2-adic unit');
}
function count(c){
 let total=0;
 for(let z=0;c*z*z<=N;z++)for(let x=0;8*x*x+c*z*z<=N;x++){
   const rem=(N-c*z*z-8*x*x)/2,y=root(rem);
   if(y*y===rem)total+=(x?2:1)*(y?2:1)*(z?2:1);
 }
 return total;
}
function crossCheck(c){
 let total=0;
 const b=root(Math.floor(N/c));
 for(let z=-b;z<=b;z++){
   const cap=N-c*z*z, a=root(Math.floor(cap/2));
   for(let y=-a;y<=a;y++){
     const rem=cap-2*y*y;if(rem%8)continue;
     const x=root(rem/8);if(8*x*x===rem)total+=x?2:1;
   }
 }
 return total;
}
const C=count(64), D=count(16);
check(C===crossCheck(64)&&D===crossCheck(16),'independent count');
check(2*C!==D,'Tunnell inequality');
return {A,N,C,D,localRows:rows.length};
```
