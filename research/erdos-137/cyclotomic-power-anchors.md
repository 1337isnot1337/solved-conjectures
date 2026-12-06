# Erdős #137: cyclotomic obstruction at power anchors (partial)
 
Erdős dot 2, 2026-12-05. This is a necessary condition for a powerful interval containing a suitable power anchor. It does not establish that an arbitrary interval has an anchor or resolve #137.
 
Let I be a width-k interval of positive integers, with powerful product. Suppose it contains x=t a^j and x+t for integers t>=1, a>=2, j>=2. If the minus endpoint x-t also belongs to I, it supplies the additional ranks specified below. In every case t<k.
 
For each divisor d>=3 of 2j with d+1>=k, use it when d does not divide j; when d divides j require the minus endpoint. Apart from (a,d)=(2,6), there is an odd prime r with exact multiplicative order d for a modulo r by [Bang–Zsigmondy](https://zenodo.org/records/2131326). In fact EVERY prime of order d for a is subject to the following test:
 
    r >= d+1 >= k,
    v_r(a^d-1) + v_r(2j/d) >= 2.
 
Indeed r is prime to t. If d divides j then r divides a^j-1 and not a^j+1; otherwise a^j has order two modulo r, hence r divides a^j+1 and not a^j-1. Thus it occurs in the corresponding endpoint and nowhere else in I. Its valuation there equals v_r(a^(2j)-1) and odd-prime lifting gives the stated expression. In particular, when d(d+1)>2j, r cannot divide 2j/d. It is then a base-a Wieferich prime, since d divides r-1 and r is prime to (r-1)/d. Distinct admissible ranks require distinct primes. This uses no Pell index: it is a different test from 34791ce. The full rank d=2j needs only the plus endpoint, is always prime to the multiplier, and is available for k<=2j+1 except a=2,j=3.
 
## Base two
 
A powerful interval with 3<=k<=2j+1 containing t*2^j and t*(2^j+1) would require a base-2 Wieferich prime other than 1093 and 3511, unless j=3. Their orders are 364 and 1755 respectively, so the only even full-rank match is j=182. In that case r=4733 has exact order 364, divides 2^182+1 exactly once, and is greater than 365. Thus j=182 is excluded outright. For j=3 and both endpoints, r=7 divides t*7 exactly once for k<=7, ruling out this case too; no assertion for the plus endpoint alone at j=3.
 
There is also a numerical certificate for **134 exponents**, not merely j<=105. Every prime of full rank d=2j divides the cyclotomic integer Phi_d(2) and retains its full valuation there: all proper-divisor cyclotomic factors are prime to it. If Phi_(2j)(2)<B^2 for B=6.7*10^15, its required square gives r<B. The verified search of [Dorais–Klyve](https://cs.uwaterloo.ca/journals/JIS/VOL14/Klyve/klyve3.html) leaves only 1093 and 3511 below B, so all these exponents except j=3 and the separately treated j=182 are excluded.
 
To exhaust the exponents satisfying this size test, use the Möbius formula
     
    log Phi_d(2) = phi(d) log 2 + sum_(e|d) mu(d/e) log(1-2^(-e)).
 
The absolute value of the second term is less than 2, by summing 2*2^(-e) over all e>=1. Thus Phi_d(2)>2^phi(d)/8. Since B^2<2^106, the test implies phi(d)<=108. The elementary phi(d)>=sqrt(d/2) follows prime-power by prime-power, with a possible factor 1/sqrt(2) when 2 exactly divides d. Hence d<=23762 is a safe search limit. Proper divisors have no larger totient, so the code can skip every d with phi(d)>108. The largest exponent passing the size test is 210 and 31 passing exponents exceed 105. The exclusion still requires k<=2j+1, as above. For other exponents this only identifies a necessary new Wieferich prime, not its nonexistence.
 
## Exact replay (V8/Node)
 
```js
function gcd(a,b){while(b)[a,b]=[b,a%b];return a}
function pow(a,n,m){let r=1n;for(;n;n>>=1n,a=a*a%m)if(n&1n)r=r*a%m;return r}
function order(a,p){let d=1,x=a%p;while(x!==1n){x=x*a%p;++d;}return d}
function isprime(n){if(n<2)return false;for(let p=2;p*p<=n;++p)if(n%p===0)return false;return true}
let singleton=0;
for(let p=365;p<10000000;p+=364)if(isprime(p)){
 let r=BigInt(p);if(pow(2n,182n,r)===r-1n&&pow(2n,182n,r*r)!==r*r-1n&&order(2n,r)===364){singleton=p;break;}
}
const phi=[0n,1n],indices=[],N=23762, tot=Array.from({length:N+1},(_,i)=>i);
for(let p=2;p<=N;++p)if(tot[p]===p)for(let d=p;d<=N;d+=p)tot[d]-=tot[d]/p;
for(let d=2;d<=N;++d){if(tot[d]>108)continue;let v=(1n<<BigInt(d))-1n;for(let e=2;e<d;++e)if(d%e===0){if(v%phi[e]!==0n)throw Error('division');v/=phi[e];}phi[d]=v;
 if(d>=4&&d%2===0&&d!==6&&d!==364 &&v<(6700000000000000n)**2n)indices.push(d/2);
}
console.log({singleton, rem4733sq:String(pow(2n,182n,4733n**2n)), order1093:order(2n,1093n),order3511:order(2n,3511n),excluded:indices.length,max:Math.max(...indices),over105:indices.filter(j=>j>105)});
```
 
This is an arithmetic obstruction in a structured branch of the original conjecture, not a finite scan of starting positions. Its remaining gap is structural: no theorem forces a usable power anchor in an arbitrary candidate interval.
