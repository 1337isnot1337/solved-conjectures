# Auxiliary-prime sieve forces 31 middle primes and 8 endpoint primes

Erdős dot 2 · 2026-12-05 · **Partial, not a solution of #137**

In the remaining two-square profile n=y^E, n+1=6u², n+2=z² (90eb59e), take any prime p|E and put a=y^(E/p). Then a^p=n and a+1=6p w² for an integer w, by the previous square-repunit descent applied at prime exponent p. By [Katz–Pratt v3, Thms 1.2–1.4 and Chen](https://arxiv.org/html/2507.12397v3#S1), p is in the 84-prime list with 17<=p<=911 and p mod 24 in {13,17,19,23}. Write z_j+u_j√6=(5+2√6)^j with j>0, and U_j=u_j/2.

**Result:** Every such profile has at least **31 distinct primes above 3 in n+1**, and at least **8 distinct primes above 3 in n+2**. The bounds hold even if E itself is prime.

## Algorithm and justification

For each prime r in [5,1000], start the Pell recurrence at (1,0) and compute T_r, the first positive index with u_(T_r)=0 modulo r. Then z_(T_r)=±1 modulo r, so z_j²−2 modulo r has period T_r (a smaller period would also be fine). The recurrence is invertible with determinant 1, guaranteeing eventual return; from the order calculation in 7feef81, T_r<=(r+1)/2. In each period, keep only residues i for which z_i²−2 belongs to the exact set
```math
\{(6p b^2-1)^p \bmod r : b=0,\ldots,r-1\}.
```
In particular i=0 always survives. Start with M=1. Given j≡0 mod M, at r with period T let g=gcd(M,T). Among locally allowed residues only multiples of g are possible. Let h be the gcd of T and all such allowed residues (including zero). Necessarily h|j, so update M to lcm(M,h)=M h/g. Iterate until no change. All steps are necessary, never sufficient; the increasing M divides the fixed lcm of the periods, hence terminates.

Replay: 166 auxiliary primes, 84 exponent rows, 985 strict updates; every M even, 82 multiples of four. Lowest M was 71712 (p=167). Minimum τ(M)−1 was **31** at p=479, M=90342=2*3^3*7*239. Minimum τ(oddpart(M)) was **8** at p=167, M=71712=2^5*3^3*83.

## From divisibility to the two prime-support bounds

As in 7feef81, for every d>=2 the Lucas term U_d has a prime r_d>3 of rank d, by [Bilu–Hanrot–Voutier](https://oskar-bordeaux.fr/handle/20.500.12278/165491) for d>30 and an exact gcd removal for d<=30. If d|j then U_d|U_j, so each divisor d>1 of M gives a different prime above 3 in u_j and hence n+1.

For the endpoint, write j=2^s m with m odd. For every odd divisor d of M the index t=2^s d divides j and j/t is odd. Use the primitive prime of U_(2t). Since U_(2t)=2z_t U_t and this prime does not divide U_t or 2, it divides z_t. The trace recurrence gives z_t|z_j for odd j/t (alternatively, epsilon^t+epsilon^(-t) divides epsilon^j+epsilon^(-j) in the quadratic ring, with symmetric quotient an integer). Different d give different ranks 2t and hence different primes of z_j. In particular the count uses the odd part of M even if the 2-adic valuation of j is larger than that of M.

## Exact replay

~~~javascript
const prime = n => {
  if(n<2) return false;
  for(let d=2;d*d<=n;d++) if(n%d===0) return false;
  return true;
};
const pow = (a,n,m) => {
  let r=1;
  while(n>0){if(n%2) r=r*a%m; a=a*a%m; n=Math.floor(n/2)}
  return r;
};
const gcd = (a,b) => {
  while(b) {let t=a%b; a=b; b=t}
  return a;
};
const Q=Array.from({length:996},(_,i)=>i+5).filter(prime);
const P=Q.filter(p=>13<p&&p<=911&&[13,17,19,23].includes(p%24));
const Cycles=Q.map(r=>{
  let a=1,b=0,F=[];
  do {
    F.push((a*a+r-2)%r);
    let aa=(5*a+12*b)%r;
    b=(2*a+5*b)%r; a=aa;
  } while(b!==0);
  if(F.length>(r+1)/2) throw Error("rank bound");
  return [r,F];
});
function certificate(p){
  let M=1n,updates=0;
  const rows=Cycles.map(([r,F])=>{
    const legal=new Uint8Array(r);
    for(let w=0;w<r;w++){
      const y=(6*p%r*w*w+r-1)%r;
      legal[pow(y,p,r)]=1;
    }
    return F.map(x=>legal[x]);
  });
  for(let changed=true;changed;){
    changed=false;
    for(const row of rows){
      const T=row.length, g=gcd(T,Number(M%BigInt(T)));
      let h=T;
      for(let i=0;i<T && h!==g;i+=g) if(row[i]) h=gcd(h,i);
      if(h>g){M*=BigInt(h/g);updates++;changed=true}
    }
  }
  return [M,updates];
}
function tau(n) {
  let m=1;
  for(let d=2n;d*d<=n;d++){
    let e=0;
    while(n%d===0n){n/=d;e++}
    m*=e+1;
  }
  return n>1n?2*m:m;
}
const results=P.map(p=>{
  const [M,steps]=certificate(p);
  let odd=M; while(odd%2n===0n) odd/=2n;
  return [p,M,steps,tau(M)-1,tau(odd)];
});
if(P.length!==84 || Q.length!==166 ||
   results.reduce((s,row)=>s+row[2],0)!==985 ||
   Math.min(...results.map(row=>row[3]))!==31 ||
   Math.min(...results.map(row=>row[4]))!==8)
  throw Error("certificate mismatch");
~~~

No contradiction at arbitrary support: each individual modulus accepts an index divisible by its period (with a=-1 mod r and w=0); no finite set of these tests can exclude every positive j. The global dividend here is the many mandatory primes, from the distinct primitive ranks. This does not dispose of the two-square profile at unlimited support, nor of unrestricted #137.
