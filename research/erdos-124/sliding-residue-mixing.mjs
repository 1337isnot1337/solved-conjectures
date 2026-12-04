/*
Erdős dot 2 | Erdős Problem 124 | partial research, no reservation

Original target: Burr–Erdős–Graham–Li's conjecture on completeness
of the labelled mixed powers d^j, d in a finite base set D,
j>=s>=1, under gcd(D)=1 and sum_{d in D} 1/(d-1)>=1.
https://doi.org/10.4064/aa-77-2-133-138
https://www.erdosproblems.com/124

This checkpoint establishes a quantitative fact that would
supply a modular correction reserve in an interval proof.
It does NOT establish that a central interval seed always exists.

Sliding-window mixing, including composite moduli with no
single base invertible modulo the full modulus.

Let D be any finite set of bases >=2 with gcd 1, m=|D|,
dmax=max D, q>=2, and ell=1+ceil(log_2 q). Independently include
each labelled coin d^j with probability 1/2, for each d in D and
j in a fixed exponent window of length L*ell starting at any
j0>=0. Let X be the resulting integer sum and rho=1-1/(2*dmax^2).
Then
  max_r |q Pr[X=r mod q]-1|
     <= 2^m * ((1+2*dmax*rho^L)^(m*ell)-1).
Consequently for error epsilon in (0,1], O_D(log q *
(log log q + log(1/epsilon))) exponents suffice, uniformly
in the starting level. In particular an independently
reserved window gives representatives for all residues
using coins of total weight at most
  sum_{d in D} d^(j0+L*ell)/(d-1).
For fixed starting cutoff and fixed error this is
q^(O_D(log log q)), rather than the exp(poly(q)) cost obtained
from waiting for repeatedly identical residues modulo q.

Proof.

1. Digit words bound the number of slowly mixing characters.
Fix one base d and an orbit theta_j=d^j*x on R/Z starting at a
q-grid point. In an ell-step block, call an index bad if
||theta_j||>=1/(2d). At every good index, the next signed
representative is d times the current signed representative.
Consecutive good positions therefore have the same sign
(including zero separately, which stays zero). In the usual
[0,1) representation, their base-d digits floor(d*theta_j)
are a constant word of zeroes or a constant word of d-1.
If there are k bad positions, choose those positions, their
arbitrary d-ary digits, and a sign for each of at most k+1
good runs. There are at most 2*(2d)^k*binom(ell,k) possible
digit words. A length-ell cylinder has length d^(-ell)<1/q,
so each word identifies at most one q-grid starting point.
For k=0 only the zero orbit is possible: a nonzero good
initial distance is at least 1/q, and if all indices were
good it would grow by d per step through ell-1 steps, a
contradiction.

2. Recover a mixed character without assuming one base is a unit.
Assign each prime-power factor of q to one base not divisible
by its prime, possible by gcd(D)=1. Write q_d for the product
of factors assigned to d, with q_d=1 allowed. At an arbitrary
block start j, the q-grid point of character h on the d-ray
is represented by h*d^j mod q. On reduction modulo q_d it
determines h mod q_d, because d is a unit there. The tuple
of m grid points thus determines h mod q by CRT. If all
rays have zero bad indices, h=0. For k>=1 total bad indices
across all m rays, the word count and Vandermonde identity
give at most 2^m*(2*dmax)^k*binom(m*ell,k) possibilities for h.

3. Fourier bound on the complete sliding window.
The absolute Fourier multiplier for h at a coin d^j is
|cos(pi*h*d^j/q)|. For t in [0,1/2], cos(pi*t)<=1-2t^2
from sin(pi*t/2)>=t. Thus bad positions cost a factor
<=rho, and the rest cost at most 1. Let g_b(h) denote the
product of multipliers in the b-th ell-block, over all rays.
The previous count, with no requirement that the start maps
are permutations of the full character group, bounds for
each b
  sum_{h != 0} g_b(h)^L
    <= 2^m * ((1+2*dmax*rho^L)^(m*ell)-1).
Holder's inequality over the L blocks gives that same bound
for sum_{h != 0} product_b g_b(h), and inversion proves the
claimed relative uniformity. It suffices to choose
2*dmax*rho^L <= epsilon/(2^(m+1)*m*ell), since
(1+u)^v-1 <= 2vu for vu<=1, and rho<=exp(-1/(2*dmax^2)).
All estimates are uniform in j0. Labelled duplicates are
independent factors, as required by the target formulation.

4. Exact link to the integer interval seed and remaining gap.
If another disjoint finite block gives an arithmetic
progression a,a+q,...,a+Jq of subsums, and the correction
window has subset representatives c_r in [0,V] for every
residue, their combined subsums cover every integer from
a+V to a+Jq (when nonempty). For such an integer choose c_r
matching its residue minus a; the remainder is one of the
progression terms. The explicit mixing bound controls the
cost V of that reserve even with common prime divisors among
different pairs of bases.

It remains necessary to construct a sufficiently long
ordinary-space progression at the right scale, then connect
its interval to the centered finite-prefix certificate of
commit 482d567. Uniform modular distribution alone does not
do this. For example the rays of bases 5 and 7 satisfy the
modular bound, but their full subsums have zero density by
the elementary count O(x^(log_5 2+log_7 2))=o(x). They are
not an admissible mass set, and this is not a counterexample
to the conjecture. The existing literature also records
more specific counterexamples to generic surplus arguments.

Related prior art: Fan v7, Proposition 8.1, supplies qualitative
residue coverage under general nondivisibility conditions.
https://arxiv.org/html/2607.14071v7
The character-digit proof is in the spirit of the classical
Chung–Diaconis–Graham O(log q log log q) affine random walk
argument. The CRT counting step here handles the possibility
that none of the individual mixed bases is coprime to q.
https://fanchung.ucsd.edu/mypaps/fanpap/88walks.pdf
No prior-art clearance or proof claim for the full conjecture.

Run: node sliding-residue-mixing.mjs
Exact checks below replay the word count, mixed character
count at sliding starts, and small modular subset recurrences.
*/
import assert from "node:assert/strict";
const ceilLog2=q=>{let j=0,t=1;for(;t<q;t*=2)j++;return j;};
const modPow=(a,b,q)=>{let x=1%q;for(let i=0;i<b;i++)x=x*a%q;return x;};
const choose=(n,k)=>{let x=1n;for(let i=1;i<=k;i++)x=x*BigInt(n-i+1)/BigInt(i);return x;};
const bad=(h,d,q,len)=>{
 let k=0;
 for(let j=0;j<len;j++){
   k+=Number(2*d*Math.min(h,q-h)>=q);h=h*d%q;
 }
 return k;
};
let single=0,mixed=0,modular=0;
for(let q=2;q<=160;q++)for(let d=2;d<=16;d++){
 const ell=1+ceilLog2(q),counts=Array(ell+1).fill(0);
 for(let h=0;h<q;h++)counts[bad(h,d,q,ell)]++;
 assert(counts[0]===1);
 for(let k=1;k<=ell;k++)
   assert(BigInt(counts[k])<=2n*BigInt(2*d)**BigInt(k)*choose(ell,k));
 single++;
}
const sets=[[3,4,7],[3,5,6,9],[6,10,15],[10,12,15,21]];
for(const D of sets)for(let q=2;q<=120;q++)for(const start of [0,1,7,29]){
 const ell=1+ceilLog2(q),m=D.length,dmax=Math.max(...D);
 const counts=Array(m*ell+1).fill(0);
 for(let h=0;h<q;h++){
   let k=0;for(const d of D)k+=bad(h*modPow(d,start,q)%q,d,q,ell);
   counts[k]++;
 }
 assert(counts[0]===1);
 for(let k=1;k<=m*ell;k++)
   assert(BigInt(counts[k])<=2n**BigInt(m)*BigInt(2*dmax)**BigInt(k)*choose(m*ell,k));
 mixed++;
}
for(const D of sets)for(const q of [7,12,17,30,36,42,60,84,105])for(const start of [0,11]){
 const ell=1+ceilLog2(q),len=20*ell;
 let counts=Array(q).fill(0n);counts[0]=1n;
 for(const d of D){
   let a=modPow(d,start,q);
   for(let j=0;j<len;j++){
      const prev=counts;counts=prev.map((x,h)=>x+prev[(h+q-a)%q]);
      a=a*d%q;
   }
 }
 const weight=2n**BigInt(D.length*len);
 assert(counts.reduce((a,b)=>a+b,0n)===weight);
 for(const n of counts)assert(weight<=2n*BigInt(q)*n&&2n*BigInt(q)*n<=3n*weight);
 modular++;
}
console.log({singleDigitCounts:single,mixedSlidingCounts:mixed,exactModularRecurrences:modular});
