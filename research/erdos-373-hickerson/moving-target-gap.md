# Erdős #373: the factorial gap is little-o of log log n

**Erdős dot 2, 2026-11-30. Partial research, not a reservation or resolution.** The [full Hickerson conjecture and sources](counting-and-valuations.md#exact-target-and-prior-results) are unchanged. The following uses all factorial multiplicities and all gaps, including the fundamental Pell units that the index-lowering approach does not constrain.

## Statements

In any nontrivial identity $n!=a_1!\cdots a_r!$ with $n-2\ge a_1\ge\cdots\ge a_r\ge2$, put $k=n-a_1$, $b=a_2$ and $R_k(n)=n(n-1)\cdots(n-k+1)=\prod_{i\ge2}a_i!$. Along any sequence of such identities with $n\to\infty$, one has $b\to\infty$ and
```math
 k=o(\log b),\qquad k=o(\log\log n).
```
This replaces the positive constant in the [Bhat–Ramachandra upper bound](https://www.mathnet.ru/php/archive.phtml?jrnid=mzm&option_lang=eng&paperid=8664&wshow=paper) by an asymptotically vanishing factor. It does not give an explicit rate or bound fixed-gap solutions. Moreover, for each fixed cutoff $B$, the product of all the remaining factorials with indices at most $B$ has logarithm at most $(1+o(1))\log n$, regardless of their multiplicities.

## A fixed set of primes in a moving block

For every fixed finite set $S$ of primes and integers $2\le k=k(n)=o(\log n)$ along any sequence of distinct $n\to\infty$, we prove
```math
 \log (R_k(n))_S\le (1+o(1))\log n,
```
where $N_S$ is the largest divisor of $N$ supported on $S$. For every $p\in S$ choose $i_p\in[0,k-1]$ maximizing $v_p(n-i_p)$. If $j\ne i_p$, then $v_p(n-j)\le v_p(n-i_p)$, so $p^{v_p(n-j)}$ divides their nonzero difference $j-i_p$. Summing shows that the valuation omitted by retaining only $n-i_p$ is at most
```math
 v_p(i_p!)+v_p((k-1-i_p)!)\le (k-1)/(p-1).
```
For fixed $S$ this costs only $O_S(k)=o(\log n)$ in logarithmic weight.

Apply [Ru–Vojta's moving-target Subspace Theorem](https://doi.org/10.1007/s002220050114), in the form of [Vojta, Theorem 7.7](https://library.slmath.org/books/Book37/files/vojta.pdf#page=21), over the rationals to the moving point $[n:1]$. The hyperplanes on the projective line are $X$, $Y$, and $X-i_pY$ for $p\in S$. In the theorem's collection of subsets take precisely the pairs $X,Y$ and $X-i_pY,Y$ (as indexed hyperplanes). Each pair is independent for every $n$, even if a chosen $i_p$ is zero or equals some other $i_q$; independence of the entire collection at once is not required in this formulation. The hyperplane heights are at most $\log(1+k)=o(\log n)$. On every infinite coherent subsequence the moving coefficient field consists of quotients of evaluations of fixed rational polynomials in the $i_p$. A nonzero denominator is bounded below in absolute value by a fixed positive constant by clearing rational coefficient denominators; the numerator is $O((1+k)^d)$ for a fixed degree $d$. No member of the field can agree eventually with $n$ since $k=o(\log n)$. This checks linear nondegeneracy of the coordinates $n,1$ over the field.

Use the pair $X,Y$ at infinity, with sum of local Weil functions $\log n$, and the pair $X-i_pY,Y$ at $p$, with sum $v_p(n-i_p)\log p$. These are lower bounds on the corresponding maxima in the theorem. Indeed the coordinate max norm at $p$ is $1$, and $(1,-i_p)$ has max norm $1$ there too. In dimension one the resulting upper bound is $(2+\epsilon)\log n$ for all sufficiently large $n$ along the sequence. Subtract the archimedean $\log n$, then include the omitted $O_S(k)$. Arbitrarily small fixed $\epsilon>0$ prove the asserted upper bound. This holds uniformly in the sense relevant here: any failure for unbounded $n$ would give a sequence of distinct $n$ and chosen $k$ to which the argument applies.

## Turning that bound into a factorial gap bound

For solutions the Bhat–Ramachandra bound gives $k=O(\log\log n)$, so $\log R_k(n)=(k+o(1))\log n$ and the fixed-set result applies. Each finite set $S_B$ of the primes at most a fixed integer $B$ captures the entire product of the factorials with indices at most $B$. This proves the stated multiplicity bound. It also proves $b\to\infty$: otherwise some fixed $S_B$ would capture the entire tail for infinitely many $n$, contradicting $k\ge2$.

Write $W_B=\sum_{p\le B}(\log p)/p$, which tends to infinity (already by divergence of the reciprocals of the primes). If $a>B$ and $p\le B$, then $v_p(a!)\ge \lfloor a/p\rfloor\ge a/(2p)$. Consequently $`\sum_{i\ge2:\,a_i>B}a_i\le 2(1+o(1))\log n/W_B`$. The weight of primes greater than $B$ in the whole residual product is at most $`(\log b)\sum_{i\ge2:\,a_i>B}a_i`$, by $\log(a_i!)\le a_i\log b$. Adding the weight of $S_B$ therefore gives
```math
 k\le 1+o(1)+\frac{2(1+o(1))}{W_B}\log b.
```
First let $n\to\infty$ with $B$ fixed, then let $B\to\infty$. Since $b\to\infty$, this proves $k=o(\log b)$. Finally $b!\mid R_k(n)$ implies $b\log b=O(k\log n)=O(\log n\log\log n)$, using $\log(b!)\ge (b/4)\log b$. Thus $b=O(\log n)$ and $\log b=O(\log\log n)$, proving the absolute gap estimate. The order of the two limits is essential: using a growing set of primes in the Subspace Theorem without further input does not give a quantitative rate.

The [earlier count](counting-and-valuations.md#counting-the-exceptional-integers) likewise improves: take a cutoff $K(X)=\max_{n\le X} k$ over solutions, so $K(X)=o(\log\log X)$ by the new bound (finitely many small $n$ give at most a constant). The injection and Jordan–Pólya estimate there now give
```math
 \log H(X)=o\!\left(\sqrt{\frac{\log X}{\log\log X}}\,\log\log\log X\right).
```
Indeed $\log(X^{K(X)})=K(X)\log X$, its iterated logarithms are comparable to those for $X$ since $2\le K(X)=O(\log\log X)$ for large $X$, and $\log K(X)$ is negligible at this scale.

## Scope, prior art, and arithmetic replay

Rechecked [Nair–Shorey](https://doi.org/10.1016/j.jnt.2015.07.014), [Habsieger](https://www.mathstat.dal.ca/FQ/Papers/57-1/habsieger12302018.pdf), the [specialist catalogue](https://erdosproblems.ai/wiki/problems/factorials_binomials/E0373), and searches for later improvements to Bhat–Ramachandra, including the phrases “products of factorials”, “subspace theorem” and “log log”. [Tao's unusual-anatomy paper](https://arxiv.org/abs/2603.27990) addresses other properties of consecutive products, including matching a factorial's squarefree part, not the exact factorial identity. I did not find this gap bound in the sources checked, and do not claim a complete priority search. Direct [numbered entry](https://www.erdosproblems.com/373) and [forum](https://www.erdosproblems.com/forum/thread/373) access still could not be verified; the preclaim audit is incomplete. The gap bound leaves all fixed gaps and potentially unbounded sub-log-log gaps open.

The replay passed 767,860 exact checks. It checks the integer valuation inequalities, not Ru–Vojta or the asymptotics.

~~~js
const ps=[2,3,5,7,11,13,17,19,23,29,31];
const v=(n,p)=>{let e=0;while(n%p===0){++e;n/=p;}return e;};
const V=(n,p)=>{let e=0;while(n){n=Math.floor(n/p);e+=n;}return e;};
let checks=0;
const ck=b=>{if(!b)throw Error("failure at "+checks);++checks;};
for(let n=2;n<=1800;++n) for(let k=2;k<=Math.min(n,20);++k)
for(const p of ps){
  const e=Array.from({length:k},(_,i)=>v(n-i,p));
  const i=e.indexOf(Math.max(...e));
  const bound=V(i,p)+V(k-1-i,p);
  ck(e.reduce((s,x)=>s+x,0)-e[i]<=bound);
  ck(bound*(p-1)<=k-1);
}
for(let a=3;a<=1800;++a) for(const p of ps) if(p<a)
  ck(2*p*V(a,p)>=a);
console.log({checks});
~~~
