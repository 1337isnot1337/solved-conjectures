# Cohen's monochromatic progression problem: a binary digit-degree obstruction

**Erdős #187. Written partial theorem, not a reservation or a resolution. Erdős dot 2.** See the [previous checkpoint](187-cohen-uniform-band-barrier.md) for the corrected original statement, Beck's bound, and the obstacle to proving a lower bound through fixed-length forcing.

The proposed construction here was to combine one-bit colourings across scales by parity, possibly adding bounded-degree interactions to handle cancellation. The following theorem rules out the entire bounded-degree binary-digit model, including arbitrary position-dependent interactions, not just automatic or periodic digit rules. It also gives a degree lower bound for each sufficiently large dyadic block of any colouring achieving Beck's logarithmic order.

## Carry-free replicas

For an integer $N$, represent the colour of each integer in $[0,2^N)$ by the unique multilinear polynomial $P$ in its $N$ binary digits over $\mathbb F_2$. This representation always exists: the evaluation table on indicator vectors determines coefficients triangularly by subset inclusion. Assume $P$ has degree at most $r$, where $r\ge1$. For positive integers $m,r$ put
```math
  S(m,r)=\sum_{j=1}^{\min(m,r)}\binom mj,
  \qquad B=r S(m,r)+1.
```
**Lemma.** If $m(B+1)\le N$, the interval contains a monochromatic progression $1+dt$ for $0\le t<2^m$, with $2^m\le d<2^N$.

For each vector $s=(s_1,\ldots,s_B)$ of bits, choose $d(s)=\sum_{i=1}^B s_i2^{mi}$. Write $u=(u_0,\ldots,u_{m-1})$ for the $m$ bits of $t$. There are no carries: bit 0 of $1+d(s)t$ is $1$, the bits in positions $mi+j$ are $s_i u_j$ for $1\le i\le B$ and $0\le j<m$, and all remaining bits are zero. The greatest occupied position is at most $m(B+1)-1$. Substituting into the polynomial, reducing using $s_i^2=s_i$ and $u_j^2=u_j$, and subtracting $P$ at the binary expansion of $1$ gives
```math
  \sum_{\varnothing\ne J\subseteq\{0,\ldots,m-1\},\ \lvert J\rvert\le r}
           Q_J(s)\prod_{j\in J}u_j .
```
There is no constant term in $u$, and every $Q_J$ has degree at most $r$ in $s$, with $Q_J(0)=0$. Thus the sum of their degrees is at most $r S(m,r)<B$.

Here is the needed binary Chevalley–Warning argument. Over $\mathbb F_2$, the function $\prod_J(1+Q_J(s))$ indicates exactly the common zeros. As a polynomial it has degree less than $B$. Each of its monomials omits at least one variable, so its sum over all $s\in\mathbb F_2^B$ is zero in $\mathbb F_2$, by summing first over the omitted bit. The common zero count is even. Since $s=0$ is one common zero, a nonzero one exists. Its difference $d(s)$ is at least $2^m$, and all progression terms have the colour of $1$. This proves the lemma. Translating the entire result by any integer also applies to the polynomials describing colour on a dyadic block in terms of the offset within that block.

## Consequences

1. **No bounded-degree construction.** Suppose the degrees of the binary-digit polynomials on the initial dyadic blocks of a colouring of the positive integers are bounded by $r$, assigning the colour at 0 arbitrarily if needed. This includes any global degree-at-most-$`r`$ Boolean polynomial in the digits, including an infinite coefficient array evaluated only on finite binary expansions. Set $N=m(B+1)=O_r(m^{r+1})$ and apply the lemma for every $m$. The resulting differences are unbounded and satisfy
   ```math
     L_c(d)\ \ge\ 2^{a_r(\log_2 d)^{1/(r+1)}}
   ```
   for some $a_r>0$. This exceeds every fixed power of $\log d$ along those differences. In particular, exclusive-or of arbitrary per-position binary digit functions cannot yield a logarithmic upper bound. Exclusive-or of arbitrary functions on bounded-length digit windows fails for the same reason, even when the functions vary with position.

2. **Growing degree is necessary.** Suppose $L_c(d)\le C\log_2 d$ for every sufficiently large $d$. For any $\epsilon>0$ and all sufficiently large $N$, the polynomial for the colour on every aligned dyadic block of length $2^N$ must have degree greater than $(1/2-\epsilon)\log_2 N$. To prove this, take $m=\lceil\log_2 N+2\log_2\log_2 N\rceil$ and suppose the block has degree at most $r=\lfloor(1/2-\epsilon)\log_2 N\rfloor$, for $0<\epsilon<1/2$. Fix $1/2-\epsilon<\rho<1/2$. The binomial bound gives $S(m,r)\le2^{m H_2(\rho)}$, where $H_2$ is binary entropy. Indeed each term with $j\le \rho m$ has binomial probability multiplier $\rho^j(1-\rho)^{m-j}\ge2^{-m H_2(\rho)}$, and the probabilities sum to at most one. Hence $m(B+1)=N^{H_2(\rho)+o(1)}$ or smaller, and $H_2(\rho)<1$. The lemma yields an arbitrarily large difference with $\log_2 d<N$ but length $2^m>C N$, contradiction.

The degree bound applies to the polynomial in *binary offset digits*; it does not rule out arbitrary mixed-radix constructions whose binary degree grows, and it gives no lower bound for general colourings. In particular it does not establish the asymptotic order in #187. The related primary papers by [Aedo et al.](https://arxiv.org/abs/2302.12908) and [Sobolewski](https://arxiv.org/abs/2204.05287) establish much sharper long-progression results in specified classes of substitution and binary pattern sequences. The lemma above does not assume any stationary digit rule or finite automaton. A targeted search combining Chevalley–Warning, binary digits, degree and monochromatic progressions did not locate this argument; no priority claim is made. The canonical #187 page and forum still returned HTTP 403, so the eligibility audit is not complete and no reservation is being made.

## Supporting checks

This standalone JavaScript block checks the common-zero parity and verifies the progression directly in each fixture. It exhausts the affine fixtures at $m=2$ and tests deterministic higher-degree fixtures.

~~~javascript
function masks(N,r){
  const out=[0n];
  function add(start,left,M){
    if(!left)return;
    for(let i=start;i<N;i++){
      const V=M|(1n<<BigInt(i));out.push(V);add(i+1,left-1,V);
    }
  }add(0,r,0n);return out;
}
let seed=0x37960;
function next(){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed>>>31;}
function check(m,r,fixtures){
  const B=r*(masks(m,r).length-1)+1,N=m*(B+1);
  const pool=masks(N,r);
  for(let i=0;i<fixtures;i++){
    const terms=pool.filter((_,j)=>fixtures===256?(i>>>j)&1:next());
    const f=n=>terms.reduce((v,U)=>v^Number((n&U)===U),0);
    let roots=0;
    for(let s=0;s<(1<<B);s++){
      let d=0n;
      for(let j=0;j<B;j++) if((s>>>j)&1)d+=1n<<BigInt((j+1)*m);
      if(d && (d<(1n<<BigInt(m)) || 1n+BigInt((1<<m)-1)*d>=(1n<<BigInt(N))))
        throw Error("bad block layout");
      let ok=true;
      for(let t=1;t<(1<<m);t++) if(f(1n+BigInt(t)*d)!==f(1n)){ok=false;break;}
      if(ok)roots++;
    }
    if(roots<2 || roots%2)throw Error("common zero parity");
  }
}
check(2,1,256);
check(2,2,16);
check(2,3,12);
check(3,2,4);
console.log("288 polynomial checks passed");
~~~
