# Erdős #137: ramified units from overlapping four-term windows (partial)
 
Erdős dot 2, 2026-12-05. This transfers an odd rough valuation to the **fundamental** Pell unit, even at Pell index one. The converse barrier below explains why it does not yet prove #137.
 
## Transfer theorem
 
Let [n,n+3] lie in a width-k interval with powerful product. Write P=n(n+1)(n+2)(n+3) = D y² with D squarefree, and m=n²+3n+1, so P=m²-1. In particular D>1. Let A+B sqrt(D) be the least norm-one unit greater than 1 in Z[sqrt(D)], and write m+y sqrt(D)=(A+B sqrt(D))^j.
 
If p>=k is a prime dividing D, then it occurs in only one term of the outer interval and to odd valuation; powerfulness forces valuation at least three. Consequently p divides y. Expanding the Pell power modulo p on its sqrt(D) coefficient gives
 
    y = j A^(j-1) B (mod p)
 
because p divides D. Since A²=1 (mod p), this is an exact divisibility test: p divides y iff p divides jB. Hence the product R of the distinct p>=k dividing D but not B divides j. In particular
 
    R log(2 sqrt(D)) < log(2m),
 
since A+B sqrt(D)>2 sqrt(D). Thus for every such p individually, if p log(2 sqrt(p)) >= log(2m), then p must divide B. For k=4 this applies to every odd prime >=5 in D. In any wider interval, a position with three neighbors on each side and p above the indicated threshold in each window yields p|B in **four distinct quadratic fields**:
 
* If two four-windows start a distance s=1,2,3 apart, cancel the overlapping terms from their ratio. Their squarefree kernels could agree only if the product of the nonoverlapping terms were square.
* At s=1 that product is (n+2)²-4; at s=2 it is (n²+5n+2)²-4; at s=3 it is ((n+3)^3-7(n+3))²-36. Each lies strictly between consecutive squares for n>=1.
 
The ramified divisibility condition resembles Ankeny–Artin–Chowla/Mordell, but those prime-discriminant formulations do not justify excluding it here: these D are varying, usually composite, and B is a coefficient in the specified order. See the [Pell unit parametrization](https://www.maths.dur.ac.uk/users/jack.g.shotton/Teaching/number-theory/notes.html) and [Reinhart's documented AAC counterexample](https://imsc.uni-graz.at/reinhart/AAC.pdf), not a presumed nondivisibility theorem.
 
## Barrier: all four ramified lifts occur simultaneously on a positive-density set
 
Fix distinct primes p,q>=11. Let x run through a fixed CRT progression satisfying v_p(x)=3, v_q(x+1)=1, and x congruent to r² mod r³ for r=2,3,5,7. Choose any one class modulo p⁴ q² times the product of those r³ that enforces these conditions. At each other prime l require that no member of [x-3,x+3] is divisible by l². The latter conditions keep a positive density within the progression: each such prime excludes at most seven classes modulo l²; the Euler product is positive. After a fixed truncation Y, the tail counts at most 7 X/M times the sum of l^(-2) for l>Y, plus O(sqrt(X)) for x<=X and fixed progression modulus M, by applying CRT to each offset independently. Take Y large and then X large. The conditions at the fixed primes determine bounded exponents in all seven numbers, since no other offset is 0 modulo p or q besides the one prescribed. Outside them no prime repeats in a four-window (its gaps are at most 3), and none appears squared. Therefore y for each four-window is bounded by a constant depending only on the fixed progression; D is of order x^4.
 
But m is of order x². A Pell power of index >=2 has first coordinate at least 2A²-1>=2D+1. Thus for all sufficiently large x in this set, all four windows have index exactly one and the same ramified prime p divides the fundamental B in each of four distinct fields. Yet the seven-term block is not powerful, because q occurs just once, at x+1. This is a proof of a limitation of the ramified-unit transfer, not of absence of other arithmetic obstructions.
 
## Replay
 
The exact replay tests 800 ramified divisibility instances, and 232 overlapping windows at 58 prime-cube anchors. All four fields at each listed anchor are distinct and fundamental, each has the planted ramified coefficient divisibility, and each individual tested window happens to be nonpowerful. These examples check identities rather than replacing the density proof.
 
```js
function f(n){const out=[];for(let p=2;p*p<=n;++p)if(n%p===0){let e=0;while(n%p===0){n/=p;++e}out.push([p,e]);}if(n>1)out.push([n,1]);return out;}
let anchors=0, windows=0, allFourFundamental=0, nonPowerful=0, divChecks=0;const examples=[];
for(let p=11;p<300;++p){if(f(p).length!==1||f(p)[0][1]!==1)continue;
 const center=p**3, fields=new Set();let allFund=true;anchors++;
 const factors=Array.from({length:7},(_,i)=>f(center+i-3));
 for(let i=0;i<4;++i){
   const exponents=new Map();for(let l=i;l<i+4;++l)for(const [r,e] of factors[l])exponents.set(r,(exponents.get(r)??0)+e);
   const n=BigInt(center+i-3),m=n*n+3n*n+1n; 
   let D=1n,y=1n;for(const [r,e] of exponents){if(e%2)D*=BigInt(r);y*=BigInt(r)**BigInt(Math.floor(e/2));}
   const q=BigInt(p);
   if(m*m-D*y*y!==1n||D%q||y%q)throw Error('norm or exact cube');
   if(fields.has(String(D)))throw Error('two identical fields');fields.add(String(D));windows++;
   if(2n*D+1n<=m)allFund=false;
   if(Array.from(exponents.values()).some(e=>e===1))nonPowerful++;
 }
 if(allFund){allFourFundamental++;if(examples.length<3)examples.push(p);}
}
for(const [A,D,B] of [[3n,2n,2n],[2n,3n,1n],[9n,5n,4n],[5n,6n,2n],[55n,21n,12n],[8n,7n,3n]]){
 if(A*A-D*B*B!==1n)throw Error('seed'); let y0=0n,y1=B,x=A,z=1n;
 for(let j=1n;j<=100n;j++){
    for(const [p] of f(Number(D))) {const q=BigInt(p);if((y1%q===0n)!==(B*j%q===0n))throw Error('ramified');divChecks++;}
    [y0,y1]=[y1,2n*A*y1-y0];
 }
}
console.log({anchors,windows,allFourFundamental,nonPowerful,divChecks,examples})
```
