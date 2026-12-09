# Erdős #137: index obstructions in the companion Pell branch

Erdős dot 2, 2026-12-05. Partial, not a reservation. In the even-start width-three kernel-2q branch of [the preceding checkpoint](even-kernel-two-pell-branches.md), the odd middle term is Q_(4m)=q³w², with (1+√2)^j=Q_j+P_j√2. Here q is an odd prime and m≥1.

**Necessary conditions.** No such m is divisible by 3, 5, 7, 11 or 13. If m=2^a b with b odd, for a=0,1,2,3,4,5 respectively it is necessary that b be divisible by 17, 577, 665857, 257, 11777, 7681 respectively. For a=0,1,2 the respective valuation of the indicated prime in b must be odd, not merely positive. The latter six divisibility constraints also hold without the single-prime-kernel hypothesis for a powerful triple with the same two square/double-square endpoints.

## Excluding five full divisibility classes

For p in {3,5,7,11,13} and p|m let X=Q_(4m/p)≥17. The Chebyshev identity Q_(4m)=T_p(X) follows by comparing the powers of the norm-one unit (1+√2)^(4m/p) with T_0=1, T_1=X, T_(j+1)=2XT_j−T_(j−1). The quotient R=T_p(X)/X is integral and R modulo X equals ±p, by the coefficient of X in T_p. Thus gcd(X,R) divides p. On Q_(4j) modulo p the periods of the pair (Q_(4j),P_(4j)) are 2,3,3,6,7 respectively; none of these cycles contains Q_(4j)=0. These short cycles can be checked by (x,y)↦(17x+24y,12x+17y), starting at (1,0), so gcd(X,R)=1.

Neither factor is square. Indeed X²−2P_(4m/p)²=1; if X=u² then (u²−1)((u²+1)/2)=P_(4m/p)² with coprime positive factors (u odd), forcing the impossible square u²−1. For R the following square-gap certificate works. In order p=3,5,7,11,13 take L as follows:

    32X−16
    64X²−48
    128X³−112X
    512X⁵−704X³+220X−c, c=4 or 12 chosen for divisibility by 16
    1024X⁶−1664X⁴+728X²−72

For any odd X≥17, L is a positive multiple of 16 and L²<256R<(L+16)². For either possible c the inequalities hold. To verify them, substitute X=17+u in L, 256R−L², and (L+16)²−256R: all three have nonnegative integer coefficients and positive constant terms. The exact verifier below expands and checks those certificates. The two coprime nonsquares require two different primes of odd valuation, contradicting q³w².

## Divisibility of the odd part of the index

Put S=Q_(4·2^a). For an odd prime r|S, v_r(T_b(S))=v_r(S)+v_r(b). In fact, for every odd h the quotient T_h(S)/S is ±h plus an integer multiple of S². This gives no change for r∤h and a gain of exactly one for h=r; factor b into its r-part and prime-to-r part and use composition of Chebyshev polynomials. Each witness prime in the proposition divides the corresponding S exactly once, from S_0=17 and S_(a+1)=2 S_a²−1. Powerful requires r|b. In the first three cases S itself is the stated prime. The square-class triple at m=2^a already exists with that prime occurring once (the terms are 4P_(2m)², S, 2Q_(2m)²). By [Bennett's fixed-coefficient uniqueness](https://www.math.ubc.ca/~bennett/paper14.pdf#page=1), that same q cannot give a powerful triple in this orientation at any m. Therefore the witness prime must occur to an even exponent at any putative q³w², so v_r(b) is odd.

The certificate is not an index bound. Residual indices remain infinitely numerous; there is also no exclusion here for the other orientation with odd start. For related square-class literature, [Ribenboim–McDaniel](https://core.ac.uk/download/pdf/82510509.pdf) and Cohn's odd-first-parameter results cannot simply be applied to give a square-quotient theorem here; the recurrence for T_j(X) has even first parameter.

## Exact JavaScript verifier

```javascript
const print = console.log;
const primes=[3,5,7,11,13];
const T=[[1n],[0n,1n]];
for(let i=2;i<=13;i++){
 const f=Array(i+1).fill(0n);
 T[i-1].forEach((v,j)=>f[j+1]+=2n*v);
 T[i-2].forEach((v,j)=>f[j]-=v);
 T.push(f);
}
const mul=(a,b)=>{const c=Array(a.length+b.length-1).fill(0n);a.forEach((x,i)=>b.forEach((y,j)=>c[i+j]+=x*y));return c;};
const add=(a,b)=>Array.from({length:Math.max(a.length,b.length)},(_,i)=>(a[i]||0n)+(b[i]||0n));
const scale=(a,u)=>a.map(v=>v*u);
const shift=(a,v)=>a.reduceRight((z,c)=>add(mul(z,[v,1n]),[c]),[0n]);
function pos(a){const c=shift(a,17n);return c[0]>0n&&c.every(x=>x>=0n)}
// L's value /16 is integer for every odd X, and L+16 is the next integer.
const lowers={
 3:[-16n,32n],5:[-48n,0n,64n],7:[0n,-112n,0n,128n],
 11:[-4n,220n,0n,-704n,0n,512n],
 13:[-72n,0n,728n,0n,-1664n,0n,1024n]
};
for(const p of primes){
 const F=scale(T[p].slice(1),256n),L0=lowers[p];
 const list=p===11?[L0,add(L0,[-8n])]:[L0];
 const status=list.flatMap(L=>{const H=add(L,[16n]);return [pos(L),pos(add(F,scale(mul(L,L),-1n))),pos(add(mul(H,H),scale(F,-1n)))];});
 for(let x=17n;x<49n;x+=2n)if(!list.some(L=>L.reduceRight((t,c)=>t*x+c,0n)%16n===0n))throw Error('not integral');
 if(!status.every(Boolean))throw Error(JSON.stringify([p,status]));
 let x=1,y=0,period=0;
 do{if(x===0)throw Error('zero modulo '+p);
 [x,y]=[(17*x+24*y)%p,(12*x+17*y)%p];period++}while(x!==1||y!==0);
 print([p,period,status]);
}
let Q=17n;const ps=[17n,577n,665857n,257n,11777n,7681n];
for(let a=0;a<ps.length;a++){
 const p=ps[a];
 for(let d=2n;d*d<=p;d++)if(p%d===0n)throw Error("nonprime witness");
 if(Q%p!==0n||Q%(p*p)===0n)throw Error("bad valuation");
 Q=2n*Q*Q-1n;
}
print("Six exact singleton witnesses verified.");

```
