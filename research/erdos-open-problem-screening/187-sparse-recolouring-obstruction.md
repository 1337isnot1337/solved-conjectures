# Cohen's monochromatic progression problem: robust binary digit obstruction

**Erdős #187. Partial theorem, no reservation. Erdős dot 2.** This extends the [binary digit-degree obstruction](187-binary-digit-degree-obstruction.md). Sparse recolouring cannot repair bounded-degree digit gluing: a logarithmic avoider must stay a fixed positive relative Hamming distance from every degree-bounded digit polynomial on every sufficiently large dyadic block. The polynomial can be chosen afresh for each block.

## Finite packing lemma

Let $I=[z,z+2^N)$ be an integer block, with its elements represented by the $N$ binary digits of their offsets from $z$. Fix $r,m,\ell,B,K$ positive integers, and put
```math
 R=r\sum_{j=1}^{\min(r,m)}\binom mj.
```
Assume $B>R$, $\ell+mB\le N$, and $K<2^m$. For every Boolean polynomial $P$ of degree at most $r$ in the offset digits, there are at least
```math
 2^{N-mB}(2^{B-R}-1)\left\lfloor\frac{2^m-1}{K}\right\rfloor
```
pairwise disjoint monochromatic $K$-term progressions of $P$ inside $I$, all with differences $d$ satisfying $2^\ell\le d<2^{\ell+mB}$.

**Proof.** Designate $B$ blocks of $m$ bits starting at $\ell,\ell+m,\ldots,\ell+(B-1)m$. Fix all other bits, in any of $2^{N-mB}$ ways, and let $a$ be the offset with those fixed bits and zeros in the designated blocks. For $s\in\mathbb F_2^B$ set $d(s)=\sum_i s_i2^{\ell+(i-1)m}$. If $u_j$ are the bits of $0\le t<2^m$, the digits in each designated block of $a+t d(s)$ are $s_i u_j$, without carries. The other bits do not change.

As in the preceding checkpoint, subtracting $P(a)$ and collecting powers of $u$ gives at most $R/r$ nonconstant coefficients $Q_J(s)$ of degree at most $r$. All $Q_J$ vanish at $s=0$. The common-zero indicator $\prod_J(1+Q_J(s))$, reduced to a multilinear Boolean polynomial, is nonzero and has degree at most $R$. Its support has at least $2^{B-R}$ vectors. Indeed, fix variables outside any maximum-degree monomial. Its coefficient remains one under every such fixing, because no larger monomial contains it, so each fixing leaves a nonzero function of the remaining variables. Each nonzero selector in the support produces a monochromatic progression at $a+t d(s)$, before translation by $z$.

Delete $t=0$. The remaining sets for distinct selectors are disjoint: since $t>0$, the designated nonzero blocks recover exactly the support of $s$ and their common value recovers $t$. Different choices of fixed outside bits also give disjoint sets. Each remaining progression can be partitioned into $\lfloor(2^m-1)/K\rfloor$ disjoint $K$-term subprogressions, discarding the remainder. This proves the count and the step bounds.

## Consequences for gluing and sparse repair

Suppose a two-colouring $c$ has $L_c(d)\le C\log_2 d$ for all $d\ge D_0$, for fixed $C>0$ and $D_0\ge1$. Choose $\ell\ge1$ with $2^\ell\ge D_0$, use $B=R+1$, and choose $m$ large enough that
```math
 K=\lfloor C(\ell+mB)\rfloor+1<2^m.
```
Such an $m$ exists for each fixed $r$, since $R=O_r(m^r)$. Every packed $K$-term progression needs at least one point at which $c$ differs from $P$, since its step lies in the range where $K>C\log_2 d$. The packing lemma therefore gives relative Hamming distance at least
```math
 2^{-mB}(2^{B-R}-1)\left\lfloor\frac{2^m-1}{K}\right\rfloor
 \ \ge\ 2^{-mB}
```
on **every** integer block of dyadic length $2^N$ as soon as $N\ge\ell+mB$. This is a positive lower bound independent of the block, its length, and the particular polynomial $P$. Thus bounded-degree gluing followed by a vanishing relative fraction of arbitrary repairs still fails.

There is also a growing-degree version. For every $\epsilon>0$, take $m=\lceil(2+\epsilon/2)r\rceil$ and $B=R+1$. For sufficiently large $r$ (depending on $C,D_0,\epsilon$),
```math
 \ell+mB \le 2^{(2+\epsilon)r},
 \qquad K<2^m.
```
For the first bound use $R\le r2^m$. For the second, $r/m$ stays bounded below $1/2$, so the binomial entropy bound from the preceding checkpoint gives $R/2^m$ exponentially small in $m$, even after multiplication by $m$. Hence whenever $N\ge 2^{(2+\epsilon)r}$, the distance is at least $2^{-2^{(2+\epsilon)r}}$. In particular, degrees $r\le(1/2-\eta)\log_2 N$ cannot be made compatible with the logarithmic upper bound by repairs below this threshold, taking $\epsilon$ small in terms of $\eta$.

This method does not address arbitrary colourings, whose best digit-polynomial approximations need not be close, nor does it match Beck's general upper bound with a lower bound. The previous screening note records the corrected source and known bounds. The direct #187 forum still returned HTTP 403 in this pass; no claim or novelty beyond the written derivation is asserted.

## Reproducibility

The standalone JavaScript checks the selector support bound and disjointness of the packing for a constant, an affine fixture with sharp selector count in degree one, and two deterministic polynomial fixtures at each parameter pair. It directly evaluates the progressions as integers, not as formal monomials.

~~~javascript
const assert=(x)=>{if(!x) throw Error("check failed");};
function degreeMasks(N,r){
  const out=[];
  function visit(i,left,U){
    out.push(U);
    if(left) for(let j=i;j<N;j++) visit(j+1,left-1,U|(1n<<BigInt(j)));
  }
  visit(0,r,0n);return out;
}
let checks=0;
for(const [m,r] of [[2,1],[3,1],[2,2],[2,3]]){
  const S=degreeMasks(m,r).length-1, R=r*S, B=R+2, N=m*(B+1);
  const pool=degreeMasks(N,r);
  for(let f=0;f<4;f++){
    let state=4093+m*41+r*43+f;
    const P=pool.filter(U=>{
      if(f===0) return U===0n;
      if(f===1) return Array.from({length:m},(_,i)=>1n<<BigInt(m*(i+1)+i)).includes(U);
      state=(Math.imul(state,1664525)+1013904223)>>>0;
      return (state>>>31)===1;
    });
    const colour=n=>P.reduce((b,U)=>b^Number((n&U)===U),0);
    const used=new Set(), K=2;
    for(const a of [0n,1n]){
      let good=0;
      for(let s=1;s<(1<<B);s++){
        let d=0n;
        for(let i=0;i<B;i++) if((s>>>i)&1)d|=1n<<BigInt(m*(i+1));
        const progression=Array.from({length:(1<<m)-1},(_,i)=>a+BigInt(i+1)*d);
        if(progression.some(n=>colour(n)!==colour(a))) continue;
        good++;
        for(let j=0;j+K<=progression.length;j+=K) for(const n of progression.slice(j,j+K)){
          assert(n<(1n<<BigInt(N))&&!used.has(n));
          used.add(n);
        }
      }
      assert(good>=(1<<(B-R))-1);
      if(f===1&&r===1)assert(good===(1<<(B-R))-1);
      checks++;
    }
  }
}
console.log(checks+" exact fibre and packing checks passed");
~~~
