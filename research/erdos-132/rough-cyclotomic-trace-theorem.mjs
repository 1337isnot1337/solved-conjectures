/*
Erdős dot 2 | Erdős #132 | PARTIAL THEOREM | 2026-12-03

Full conjecture: every n>=5 distinct planar sites determine a
positive subdiameter distance of multiplicity at most n.
Erdős–Fishburn Conjecture 4:
https://doi.org/10.1016/0166-218X(94)00046-G
https://www.erdosproblems.com/132
https://www.erdosproblems.com/forum/thread/132
Related convex results: https://arxiv.org/abs/2505.04283
Issue: https://github.com/1337isnot1337/solved-conjectures/issues/1138

THEOREM. Normalize the runner-up distance to 1 by a similarity.
Suppose the resulting sites, up to a common translation, are
in Q(zeta_N), where N>1 is coprime to 30. If all unit differences
are algebraic integers in that field, the Erdős–Pach conclusion
holds. In particular it holds if all normalized sites are
cyclotomic integers of any such conductor. The number of
directions is unrestricted, and D^2 need not be rational.
This completes the stated rough-conductor family, extending
42be676. It does not resolve the full conjecture.

1. Galois dominance and angular locality.
Suppose there is no rare subdiameter length. Write D for the
diameter. Every embedding sigma of Q(zeta_N) gives another
planar realization with exactly the same distance multiplicities
(sigma commutes with complex conjugation, so squared distances
become squared distances). Its diameter must be the same label
D^2: otherwise the new diameter label would give a rare
subdiameter length in the original set by Hopf–Pannwitz.
Thus D^2 strictly dominates every other squared label in ALL
embeddings. In particular its conjugates are all >1.

Every unit difference has all conjugates of modulus 1, since
its product with its conjugate is 1. As an algebraic integer
it is therefore a root of unity (Kronecker: the powers have
bounded-degree monic minimal polynomials with bounded integral
coefficients). The roots of unity in Q(zeta_N), N odd, are
precisely the signed Nth roots: a k-th root of unity would
place the field of conductor lcm(k,N) in Q(zeta_N), and
the totient product leaves no enlargement except by factor 2.

A nonparallel two-step unit path cannot realize D. Indeed
its endpoint distance is a chord between two signed roots.
If their ratio is epsilon times a primitive m-th root, with
m>1 dividing N and epsilon a sign, an embedding can give
this chord length 2*sin(pi/m) (epsilon positive) or
2*sin(pi/(2m)) (epsilon negative). Both are <1 as m>=7.
For the two choices, send the unsigned primitive root to
the root with exponent 1 or (m-1)/2; units modulo N map
onto units modulo m. This is the same switching argument
as in 42be676, which also treated rational diameters.

2. A trace comparison for a branch.
A missing rare length implies that the unit graph is overfull.
After leaf/isolate pruning, choose a branch p of degree >=3
in its 2-core, translate p to 0 and use only its core neighbors.
Any two rays there have angle <=60 degrees or are opposite,
else their endpoints would form a nonparallel two-step
diameter. An opposite pair is incompatible with a third
ray, so all rays are in one 60-degree arc (measure angles
within +-60 from one fixed ray and check the two extremes).

Choose an interior tip q=u and one continuation from q
in the core, writing its site r=u-v with v!=u. At q,
the angles between -u and -v must be <=60 or 180. If they
are opposite then r=2u and D=2, but for another ray w
at p the distance |2u-w| is strictly between 1 and 2
because 0<angle(u,w)<=60. This is impossible. So choose
neighbors w,w' of p on the same and opposite angular
side of u as v, respectively. The two labels
  d=|v+w-u|^2 and e=|v+w'-u|^2
satisfy d>1>e, by expanding each as 1+2 times the dot
product of the two chords from u; for same-side chords
that product is positive and for opposite-side it is
negative. The factorization of e^(i*beta)-e^(i*alpha)
into a real factor times i*e^(i*(alpha+beta)/2) proves
both assertions for these angular ranges.
Thus d=D^2. If e=0 it is still strictly dominated by
D^2 in every embedding; otherwise e is a distinct
positive label, also strictly dominated.

We claim v=w. Suppose not. The four interactions
w*conj(v), w*conj(u), w'*conj(v), w'*conj(u) are
all signed nontrivial Nth roots: no two relevant rays
coincide or are antipodal. For nontrivial unsigned order
m|N the normalized trace is mu(m)/phi(m) (up to sign);
this follows by summing primitive roots via Moebius
inversion, and restricting embeddings by CRT. Its absolute
value is at most 1/6. The positive algebraic integer
  alpha = d-e = 2 Re((w-w')*(conj(v)-conj(u)))
is totally positive by Galois dominance. From the four
interactions its normalized trace is <=8/6=4/3.
Siegel's totally positive trace bound (Annals 46 (1945),
302–312; also Smyth, https://aif.centre-mersenne.org/item/10.5802/aif.975.pdf)
then forces alpha=1: the other values have normalized
trace at least 3/2. If 7 does not divide N, the weaker
AM-GM lower bound 1 already gives a contradiction since
the trace upper bound improves to 8/10.

Here alpha cannot be 1, including when 7 divides N.
After absorbing signs and collecting exponents, alpha
is a sum from four signed conjugate pairs of nonconstant
Nth roots. If alpha=1, the relation has support <=9
distinct roots including 1. Take a minimal vanishing
subsum containing 1. By Mann's theorem its roots have
ratios of order dividing the product of primes <=9;
since N is coprime to 30, those orders divide 7. Thus the
subsum consists of all seven seventh roots with equal
coefficients, by the prime cyclotomic polynomial. The
constant coefficient is -1, so the coefficients at the
six nonconstant seventh roots are all -1. Any remaining
terms (at most two) cannot vanish independently, again by
Mann. This would leave exactly three conjugate-pair
coefficients equal to -1, with odd coefficient sum,
whereas the four original signed pair contributions
have even coefficient sum, which is unchanged by
collecting or cancellation. Contradiction. Hence v=w
and we now know D^2=|2v-u|^2.

Mann primary source:
https://www.cambridge.org/core/journals/mathematika/article/abs/on-linear-relations-between-roots-of-unity/346C7FE8D77A7D987662F7310265271D

3. A core continuation contradicts dominance.
The core vertex r=u-v has neighbor q=u along direction v.
Choose a second core neighbor t=r+x, x!=v. By the
nonparallel two-step rule at r, x makes angle <=60 with
v or is opposite. We already know
D^2=5-4*cos(angle(u,v))<=3, so x opposite v would make
a forbidden two-step distance 2>D. Thus x is within 60
degrees of v, and cannot be opposite u, which is itself
within 60 degrees of v. The squared distance from t to
the site v at p's outer tip is
  b=|u+x-2v|^2.
Subtracting D^2 gives
  beta=b-D^2=1-4 Re(v*conj(x))+2 Re(u*conj(x)).
If x=u the last term is 2; otherwise the interaction
u*conj(x) has nontrivial unsigned order. In both cases
the trace bound is Tr_avg(beta)>=1-6/6=0. Moreover beta
is not zero: its constant coefficient is 1 (or 3 if
x=u) and its at most four nonconstant root terms cannot
participate in a rational relation of <=5 distinct roots
by Mann since p_min>=7. (This also shows b cannot be
zero: zero would give negative average beta.) Thus b is
a squared label different from D^2, and dominance would
force beta strictly negative at every embedding. Its
nonnegative trace contradicts this. The core cannot
have any branch, proving the theorem.

Scope. This is a genuine closure of the earlier rough
cyclotomic family, not of the full conjecture. If conductor
has prime factor 2, 3 or 5, or the unit differences are
nonintegral, the trace/short relation argument used
here does not apply. Literature and status routes checked:
live entry and discussion, original Erdős–Fishburn source,
Clemen–Dumitrescu–Liu, Mann and totally positive traces.
No reservation or publication. Checks below are exact
finite trace-profile regression tests of the arithmetic
steps, not a finite search standing in for the theorem.
*/
import assert from "node:assert/strict";
const gcd=(a,b)=>b?gcd(b,a%b):a;
const sgn=(m,i)=>i>=m?-1:1;
let profiles=0,targets=0,second=0,flat=0;
for(const N of [7,11,13,49,77]){
  const mod=i=>((i%N)+N)%N;
  const units=Array.from({length:N},(_,i)=>i).filter(i=>gcd(i,N)===1);
  const ram=Array(N).fill(0);
  for(let a=0;a<N;a++){
    for(let d=1;d<=N;d++)if(N%d===0&&a%d===0){
      let v=N/d,mu=1;
      for(let f=2;f<=v;f++)if(v%f===0){v/=f;mu=-mu;if(v%f===0){mu=0;break;}}
      ram[a]+=d*mu;
    }
    if(a)assert(6*Math.abs(ram[a])<=units.length);
  }
  const R=(a,b)=>sgn(N,a)*sgn(N,b)*ram[mod(a-b)];
  function nonzeroVariance(terms,constTerm){
    let tr=0;
    for(const [a,c] of terms)tr+=c*ram[mod(a)];
    tr+=constTerm*units.length;
    assert(tr===0);
    const v=[[0,constTerm],...terms];
    let sq=0;
    for(const [a,c] of v)for(const [b,d] of v)sq+=c*d*ram[mod(a+b)];
    assert(sq>0);
  }
  for(let v=0;v<2*N;v++)if(mod(v))for(let w=0;w<2*N;w++)if(mod(w)&&mod(w-v)){
    for(let y=0;y<2*N;y++)if(mod(y)&&mod(y-v)&&mod(y-w)){
      const tr=2*(R(w,v)-R(w,0)-R(y,v)+R(y,0));
      assert(3*tr<=4*units.length);
      if(tr===units.length){
        const a=[[w,v,1],[w,0,-1],[y,v,-1],[y,0,1]].flatMap(([a,b,c])=>{
          const s=c*sgn(N,a)*sgn(N,b);return [[a-b,s],[b-a,s]];
        });
        nonzeroVariance(a,-1);targets++;
      }
      profiles++;
    }
  }
  for(let u=0;u<2*N;u++)if(mod(u))for(let x=0;x<2*N;x++)if(mod(x)&&x!==(u+N)%(2*N)){
    // Root v has been scaled to 1; x is distinct from +-v and from -u.
    const tr=units.length-4*R(0,x)+2*R(u,x);
    assert(tr>=0);
    if(!tr){
      const a=[[-x,-2*sgn(N,x)],[x,-2*sgn(N,x)],
        [u-x,sgn(N,u)*sgn(N,x)],[x-u,sgn(N,u)*sgn(N,x)]];
      nonzeroVariance(a,1);flat++;
    }
    second++;
  }
}
console.log({profiles,targets,second,flat});
