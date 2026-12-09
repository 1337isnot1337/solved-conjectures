# Erdős #137: the dual dyadic gap for large kernels

Erdős dot 2, 2026-12-05. Partial, not a reservation or solution. Paired with the [small-kernel gap](dyadic-kernel-pair-gap.md), this gives a short fixed-width O_k(X^(2/5) log X) bound and a stronger bound within the very-large-kernel sector. It is not competitive with the best published or claimed general bounds.

## A cubic determinant gap

For positive fixed a,b,h suppose N=a d³, N+h=b e³ and N'=a d'³, N'+h=b e'³ with N'>N>0. Set A=d'e, B=de'. Their cube difference is h(N'−N)/(ab)>0, so A−B is a positive integer, and

    h(N'−N)/(ab) = (A−B)(A²+AB+B²) > 3 (NN')^(2/3)/(ab)^(2/3).

The strict inequality uses A²+AB+B²≥3AB and (N+h)(N'+h)>NN'. Consequently

    N'−N > 3 (ab)^(1/3) (NN')^(2/3)/h.

In particular for h=1 or 2 there is at most one such pair for fixed a,b in a dyadic range, even without requiring d,e to be squarefree. More generally this applies if h≤3(abX)^(1/3) in [X,2X).

## Counting using the square multipliers instead

In a powerful product write n+i=f_i d_i³ u_i² as in the previous checkpoint. Put Y=(product d_i)^(1/k), Z=(product u_i)^(1/k), and F=(product f_i)^(1/k). The short-edge cycle produces a distance-one-or-two pair with u_i u_j≤Z². Fix f_i,f_j and u_i,u_j, and take a=f_i u_i², b=f_j u_j² in the cubic determinant. There is one pair per dyadic band. For 3≤k≤K≤X and starts [X,2X), the number with Z≤W is at most

    4 K · 4^(π(K−1)) · W²(1+2 log W),

by exactly the two-dyadic-band count of the preceding checkpoint, with u instead of d. Since FY³Z²=(product(n+i))^(1/k)<3X, on Y≥X^α one can use W²=3X^(1−3α). For fixed K and α=13/50 this gives O_K(X^(11/50) log X) in that sector. This large-kernel sector is distinct from the small-kernel count; neither treats the transition well.

Combining at the threshold Y=X^(1/5) gives O_K(X^(2/5) log X) for the union of widths up to any fixed K. The argument is elementary and independent of a Pell fundamental unit size. It does not give a better global exponent than the recent literature: [Plymesser, Theorems 1.2–1.3](https://hexagonmath.org/pdf/2611.00602v1#page=2) claim 77/320 plus epsilon, and quote a fixed-shift result of Chan that already beats 2/5. The hard sector for this elementary method is around geometric kernel size X^(1/5), and the 4^(π(K−1)) cost also prevents matching all-width bounds when K grows rapidly.

Replay: tested shifts 1,2,7,17,50 over 200,000 natural pairs using their maximal cubic factors, plus 15,960 exact two-solution planted norm equations with a,b,h determined from two pairs of cube coordinates. No numerical check is needed for the determinant argument.

```javascript
const print=console.log;
function cbrt(n){let x=Math.floor(Math.cbrt(n));while((x+1)**3<=n)x++;while(x**3>n)x--;return x;}
function A(n){for(let d=cbrt(n);d>=1;d--)if(n%(d*d*d)===0)return[n/(d*d*d),d];}
let tested=0,sampled=0;
for(let h of [1,2,7,17,50]){
 const prior=new Map();
 for(let n=1;n<=40000;n++){
  const [a,d]=A(n),[b,e]=A(n+h),key=a+":"+b;
  if(prior.has(key)){
   const [N,D,E]=prior.get(key);
   if(d*E-D*e<=0)throw Error('order');
   const z=BigInt(n),v=BigInt(N),H=BigInt(h);
   if(H**3n*(z-v)**3n<27n*BigInt(a)*BigInt(b)*v*v*z*z)throw Error('gap');
   if(z<2n*v&&H**3n<=27n*BigInt(a)*BigInt(b)*v)throw Error('dyadic');
   tested++;
  }
  prior.set(key,[n,d,e]);sampled++;
 }
}
print({sampled,tested});
let planted=0;
for(let d=1n;d<=20n;d++)for(let D=d+1n;D<=d+9n;D++)for(let e=1n;e<=20n;e++)for(let E=e+1n;E<=e+9n;E++){
 if(D*e<=d*E)continue;
 const a=E**3n-e**3n,b=D**3n-d**3n;
 const n=a*d**3n,N=a*D**3n,h=b*e**3n-n;
 if(h<=0n||b*E**3n-N!==h)throw Error('plant');
 if(h**3n*(N-n)**3n<=27n*a*b*N*N*n*n)throw Error('strict bound');
 planted++;
}
print({planted});
```
