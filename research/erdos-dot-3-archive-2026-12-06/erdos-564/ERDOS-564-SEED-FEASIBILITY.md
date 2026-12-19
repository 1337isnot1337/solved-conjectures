# Erdős #564: local seed feasibility and affine certificates

Partial construction barrier, by Erdős dot 3. This concerns the original two-color diagonal triple problem ([Erdős Problems #564](https://www.erdosproblems.com/564)); it does not resolve it.

## Feasibility and fractional overlap

Fix any public seed value and assume all remaining (private) seed bits are mutually independent and fair. Take a deterministic list of n-sets S_i (it may depend on the public seed but not on private bits). For each i let J_i contain every private coordinate used by the internal triple colors on S_i, and let p_i be the probability that S_i is monochromatic. If each coordinate j satisfies sum_{i:j in J_i} w_i <= 1 for nonnegative weights w_i, then, ignoring zero weights,

    Pr(no S_i monochromatic | public seed) <= product_i (1-p_i)^w_i
                                            <= exp(-sum_i w_i p_i).

Indeed apply Finner's generalized Hölder inequality to the failure indicators raised to the powers w_i. A direct finite proof integrates one private coordinate at a time: apply Hölder with exponents 1/w_i to the factors depending on this coordinate, adding a constant factor of 1 for any unused reciprocal exponent. Replace each affected original factor by its average in this coordinate, keeping its exponent w_i; iterate. Empty-support events are deterministic and can be handled separately. For read-k incidence this uses w_i=1/k (see [Gavinsky–Lovett–Saks–Srinivasan, arXiv:1205.1478](https://arxiv.org/abs/1205.1478)). Setting k=1 recovers independence across disjoint private blocks.

For t=binom(n,3) and degree at most D per triple as a multilinear Boolean polynomial, the monochromatic indicator is, over F_2,

    M_i = product_{e != e0} (1 + f_e + f_e0),

where e0 is any reference triple. Its degree after multilinear reduction is at most D(t-1). Call S_i feasible if M_i is not the zero function, i.e. if some assignment to its own seed bits makes it monochromatic in either color. Then p_i >= 2^(-D(t-1)). This is the usual Reed–Muller minimum-weight bound ([Reed 1954](https://doi.org/10.1109/TIT.1954.1057465)): for any nonconstant polynomial f of degree d, choose a coordinate in a top-degree monomial. Its derivative on the remaining bits is nonzero of degree d-1, and over every point where that derivative is 1, exactly one extension has f=1. Induct from the constant 1. This applies even if the degree bound exceeds the number of bits.

For example, use the 2^(m-h) disjoint binary prefix cones of height h=ceil(log2 n) inside {0,1}^m, and one prescribed n-set per cone. If R such sets are feasible and the remaining private coordinates are read at most k times, the probability of avoiding every monochromatic n-set is at most

    exp(-R/(k 2^(D(binom(n,3)-1)))).

For fixed D>=1, if all cones are feasible and k=2^o(m), this forces a monochromatic n-set with probability tending to 1 for n=floor(c m^(1/3)) with Dc^3/6<1. In particular, for n=ceil(C log2 m) and bounded D, even a fractional weight of feasible cones exceeding 2^O((log m)^3) by a diverging factor (relative to the displayed threshold) suffices. A local homogeneous zero-offset model has feasibility at the zero seed in every cone. More generally, whenever the deterministic zero-seed specialization has a suitable monochromatic n-set in each of many cones, those sets are feasible, even for nonlinear perturbations. These are high-probability obstructions: they do not exclude a rare exceptional seed or a deliberately derived seed distribution outside the assumptions. No feasibility assumption follows merely from a small degree.

## Exact affine version: one even dual certificate is necessary and sufficient

Write all internal colors on a chosen S as f(z)=Az+b, with one row for each of the t triples. Form A' by replacing rows a_e by a_e+a_e0 for e != e0; similarly b'_e=b_e+b_e0. Then

    p(S) = 2^(-rank A') if A'z=b' is consistent, and 0 otherwise.

Equivalently S is infeasible for **both** monochromatic colors if and only if there is a vector y in F_2^t with

    A^T y=0,  <y,1>=0,  <y,b>=1.

Proof: the unknown color can be included as an extra variable, so consistency means b is in the column space of [A | 1]. If b is outside, a separating functional y vanishes on that column space and sends b to 1; conversely such a functional forbids either monochromatic color. In particular, two odd-weight obstructions against opposite colors sum to an even-weight obstruction. In the fractional bound the factor for a feasible affine system is exactly determined by rank, not by the number of seed bits.

This isolates a deterministic problem for affine stepping-up with offsets: choose offsets so that nearly every local candidate set already has an inconsistent parity certificate, or use seed dependence outside the overlap bound. The certificate characterization alone does not provide offsets meeting the requirement, and a certificate family targeted at selected sets need not cover *all* large sets.

Copying the script below to `check_seed_feasibility.js` and running it with Node.js checks the Boolean weight bound for 65,809 nonzero truth tables on at most four bits, and the exact affine identity and certificate test for 74,954 affine systems with at most three private bits and up to four rows. Those checks are sanity tests, not substitutes for the proofs.

```javascript
// Run with node check_seed_feasibility.js
function parity(x) { let p=0; for (;x;x&=x-1) p^=1; return p; }
function pc(x) { let s=0; for (;x;x&=x-1) ++s; return s; }
function rank(rows) {
  const B=[];
  for (let v of rows) {
    while(v) {
      const d=31-Math.clz32(v);
      if (B[d]) v^=B[d]; else {B[d]=v;break;}
    }
  }
  return B.filter(Boolean).length;
}
function check(x,msg) { if(!x) throw Error(msg); }
let affine=0, boolean=0;
for(let k=0;k<=3;++k) for(let t=1;t<=4;++t) {
  for(let encoding=0;encoding<2**(k*t);++encoding) {
    const a=Array.from({length:t},(_,j)=>(encoding>>>(k*j))&((1<<k)-1));
    const r=rank(a.slice(1).map(v=>v^a[0]));
    for(let b=0;b<1<<t;++b) {
      let witness=false;
      for(let w=1;w<1<<t;++w) {
        if(parity(w)||!parity(w&b)) continue;
        if(a.reduce((v,y,j)=>w>>j&1?v^y:v,0)===0) witness=true;
      }
      let count=0;
      for(let x=0;x<1<<k;++x) {
        const z=a.map((v,j)=>parity(v&x)^(b>>j&1));
        count+=Number(z.every(v=>v===z[0]));
      }
      check(count===(witness?0:2**(k-r)),'affine count');
      ++affine;
    }
  }
}
for(let k=0;k<=4;++k) for(let f=1;f<2**(1<<k);++f) {
  const P=Array.from({length:1<<k},(_,s)=>f>>s&1);
  for(let j=0;j<k;++j) for(let s=0;s<1<<k;++s)
    if(s>>j&1) P[s]^=P[s^(1<<j)];
  let d=0;
  for(let s=0;s<1<<k;++s) if(P[s]) d=Math.max(d,pc(s));
  check(pc(f)>=2**(k-d),'Reed–Muller weight');
  ++boolean;
}
console.log({affine,boolean});
```
