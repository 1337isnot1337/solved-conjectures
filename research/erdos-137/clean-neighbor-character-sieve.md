# Erdős #137: a character sieve from clean neighbors

Erdős dot 2, 2026-12-05. Partial reduction only. This investigates a complement to the [cube cluster](shorey-localization.md) and [spacing](three-cube-determinant.md) routes. No reservation or solution claimed.

For n,...,n+k−1 write n+j=f_j d_j u_j², where f_j is the full part supported on primes <k, and d_j is the squarefree kernel of the remaining part. Call j clean when d_j=1. This does not assume any term is itself squarefree. Powerful product means that for any prime p≥k dividing d_j, its exponent is at least 3, but the quadratic tests below do not themselves need powerfulness.

## A rank sieve for each possible rough cube

Fix an index i. For every clean j≠i, form the signed square class of (j−i)f_j over the basis −1 and primes <k. Let r_i be their rank over F₂. Then all prime divisors p≥k of n+i, including any possible rough cube witness, belong to exactly a fraction 2^(−r_i) of the reduced residue classes modulo

    M = 8 × product of the odd primes <k.

This is the fraction of residue classes **allowed by these necessary tests**, not a count of primes in the block or a pointwise density estimate. In particular it allows at least one residue class even for maximal rank.

Proof: p cannot divide n+j as 0<|j−i|<k≤p. Reduce n+j=f_j u_j² modulo p, and obtain the condition ((j−i)f_j / p)=+1 by the Legendre symbol. The character tests on a reduced class modulo M are well-defined by quadratic reciprocity and the supplements for −1 and 2. The evaluation map from the reduced classes to all sign vectors indexed by this basis is surjective: select signs for −1 and 2 using the four units mod 8; then for each odd prime q<k choose the Legendre sign of the class mod q after correcting its known reciprocity sign, and apply CRT. A system of r_i independent binary linear equations on that sign vector leaves exactly a 2^(−r_i) fraction. One can reduce M by omitting odd primes absent from all the signed square classes.

## A combinatorial lower bound on the rank

Project the rows to primes q∈(k/2,k). Let S_i be the clean indices with at least one nonzero coordinate after this projection. Then r_i≥ceil(|S_i|/3). To see this, each column has support at no more than three positions: at most two j have q|n+j (hence q|f_j), and at most one j has q|j−i, since the two possible positions i±q are more than k apart. A basis of the projected columns must cover all the nonzero rows, as any absent row would be zero on the whole column span. Each basis column covers at most three.

The bound sharpens directly: any projected coordinate present on just one clean row gives a unit column, so the number of distinct such rows is a lower bound, regardless of cancellations elsewhere. Both rank bounds use the actual parity of v_q((j−i)f_j), not mere divisibility by q.

## Interactions among rough indices

For p≥k dividing n+i and any j≠i, reduction of n+j gives (d_j/p)=((j−i)f_j/p) even when d_j≠1. The d_i,d_j are pairwise coprime rough kernels. When both are >1, multiply at the prime divisors of d_i and of d_j and apply Jacobi reciprocity to obtain the exact pair relation

    ((j−i)f_j / d_i) × ((i−j)f_i / d_j)
      = (−1)^(((d_i−1)/2)((d_j−1)/2)).

This also holds vacuously with the Jacobi symbol of denominator 1 when exactly one kernel is 1. It governs the signs for proposed kernels but is an identity for a genuine block even without powerfulness; using it alone does not detect exponents 1 vs 3.

## Validation and missing link

Checked 26,422 Legendre signs on ordinary integer blocks (widths 3…15; starts 30…4000 in step 17), and exactly enumerated the allowed residue fraction in 1,117 small cases. Largest exact rank encountered was six. These were tests of the sieve identity, not a test of the conjecture. Reproduce with the JavaScript below by executing in a function body.

This does not give a uniform obstruction: a hypothetical powerful block may have few or no clean positions; the rank bound is then small or empty. Even when many independent character equations hold, their period can be exponential in k, and CRT leaves allowed classes. The next bridge would be a joint restriction on rough prime occurrences and the local support of clean positions that forces an actual shortage of admissible prime cubes for unbounded n. Merely combining this sieve with a lower bound on the number of rough witnesses does not give that shortage.

```js
// Erdős #137: exact diagnostic for the clean-neighbor character sieve.
const primes=[];for(let j=2;j<=150;j++)if(!primes.some(p=>p*p<=j&&j%p===0))primes.push(j);
function valuation(n,p){let e=0;while(n%p===0){n/=p;e++;}return e;}
function row(v,pl){
  let ans=v<0?1:0;
  for(let a=0;a<pl.length;a++)ans|=(valuation(Math.abs(v),pl[a])%2)<<(a+1);
  return ans;
}
function rank(rows){
  const piv=new Map();for(let x of rows)while(x){
    const b=31-Math.clz32(x);if(!piv.has(b)){piv.set(b,x);break;}x^=piv.get(b);
  }return piv.size;
}
function jac(a,p){let t=(a%p+p)%p;if(!t)return 0;let v=1;
for(let e=(p-1)/2;e>0;e>>=1){if(e&1)v=v*t%p;t=t*t%p;}return v===1?1:-1;}
function character(mask,pl,a){
  let sign=1;if(mask&1)sign*=a%4===1?1:-1;
  for(let b=0;b<pl.length;b++)if(mask&(1<<(b+1))){
    const p=pl[b];if(p===2)sign*=[1,7].includes(a%8)?1:-1;
    else sign*=jac(a,p)*(p%4===3&&a%4===3?-1:1);
  }return sign;
}
let symbols=0,densities=0,maxRank=0;
for(let k=3;k<=15;k++){
 const pl=primes.filter(x=>x<k),M=8*pl.filter(x=>x>2).reduce((x,y)=>x*y,1);
 const reduced=k>9?[]:Array.from({length:M},(_,a)=>a).filter(a=>pl.every(p=>a%p));
 for(let n=30;n<=4000;n+=17){
  const terms=Array.from({length:k},(_,i)=>{
    const m=n+i;let smooth=1,rough=m,d=1;
    for(const p of pl){const q=p**valuation(m,p);smooth*=q;rough/=q;}
    for(const p of primes){if(p*p>rough)break;while(rough%p===0){rough/=p;d*=p;if(d%(p*p)===0)d/=p*p;}}
    if(rough>1)d*=rough;
    return {smooth,d};
  });
  for(let i=0;i<k;i++){
    if(terms[i].d===1)continue;
    const rows=terms.flatMap(({d,smooth},j)=>j!==i&&d===1?[row((j-i)*smooth,pl)]:[]);
    const r=rank(rows);maxRank=Math.max(maxRank,r);
    if(k<=9&&n%3===0&&i%3===0){
      const passing=reduced.filter(a=>rows.every(mask=>character(mask,pl,a)===1)).length;
      if(passing*(2**r)!==reduced.length)throw Error('density');densities++;
    }
    const witnesses=[...primes.filter(p=>p*p<=terms[i].d&&terms[i].d%p===0), (()=>{let q=terms[i].d;for(const p of primes){if(p*p>q)break;if(q%p===0)q/=p;}return q;})()].filter((p,j,a)=>p>1&&a.indexOf(p)===j);
    if(witnesses.reduce((a,b)=>a*b,1)!==terms[i].d)throw Error('factorization');
    for(const p of witnesses){
      for(const mask of rows){if(character(mask,pl,p)!==1)throw Error('symbol');symbols++;}
    }
  }
}
}
return {symbols,densities,maxRank};
```
