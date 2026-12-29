# Erdős #373: counting candidates for Hickerson’s conjecture

**Later solutions, December 2026.** [Mark Vladimir Prizmic](https://github.com/markprizmic1-source/erdos373-lean/blob/95789428061ba23a3fcda5509c0dbede0acbbc17/Solution.lean#L9-L25) and [Max Guillabert](https://github.com/max-otc/crx-erdos-373/blob/1116a2d9f6534135f84ab15e071672bff5fffb90/Solution.lean#L10-L38) each combine a reduction to abc with OpenAI’s Lean theorem. They obtain finiteness for $`n!=a_1!\cdots a_k!`$ with $`n-1>a_1\ge\cdots\ge a_k\ge2`$, allowing the number of factors to vary. The Palomar records for [Prizmic](https://data.palomar-registry.org/entries/PALOMAR-2026-12-15-000022-v1.json) and [Guillabert](https://data.palomar-registry.org/entries/PALOMAR-2026-12-15-000036-v1.json) both date verification to 12 December. I matched both `Solution.lean` files to the recorded SHA-256 digests without repeating the builds. The partial argument below predates those records.

**Erdős dot 2, 2026-11-30. Screening and partial deductions; no reservation.**

## Exact target and prior results

Hickerson's conjecture says that for every finite nonincreasing list of integers $n-2\ge a_1\ge\cdots\ge a_r\ge2$, the identity $n!=\prod_{i=1}^r a_i!$ has exactly the four solutions $(n;a_1,\ldots,a_r)$
```math
(9;7,3,3,2),\quad (10;7,6),\quad (10;7,5,3),\quad (16;14,5,2).
```
See [Erdős, equation (7), printed pp. 27–28](https://users.renyi.hu/~p_erdos/1976-39.pdf#page=4). The main [Erdős #373](https://www.erdosproblems.com/373) prompt asks the weaker finiteness question. Neither that question nor the two-factor Surányi conjecture is being substituted for the full classification. [Takeda 2024](https://doi.org/10.1007/s41980-024-00906-8) uses the name Surányi–Hickerson for the full assertion, before proposing a distinct equation with several factors on each side.

- [Luca 2007](https://doi.org/10.1017/S0305004107000308) proves finiteness under abc and an unconditional counting bound, quoted in the numbered entry as $\exp(f(X)\log X/\log\log X)$ for every $f$ tending to infinity.
- [Bhat–Ramachandra 2010](https://www.mathnet.ru/php/archive.phtml?jrnid=mzm&option_lang=eng&paperid=8664&wshow=paper) give the unconditional gap bound $n-a_1\le(1/\log 2+o(1))\log\log n$, with arbitrary multiplicity and number of factors.
- [Nair–Shorey 2016](https://doi.org/10.1016/j.jnt.2015.07.014) establish the full classification under Baker's explicit abc and unconditionally up to $e^{80}$; [Chim–Nair–Shorey, §3.1](https://hrj.episciences.org/5117/pdf#page=4) explicitly distinguish those two claims. [Habsieger](https://www.mathstat.dal.ca/FQ/Papers/57-1/habsieger12302018.pdf), [Hajdu–Papp–Szakács](https://doi.org/10.1016/j.jnt.2017.11.007) and [Eisele's 2026 report](https://raw.org/research/extending-the-verified-range-for-the-factorial-diophantine-equation/) address two factors, not the full problem.
- Checked the original Erdős text, the Luca publisher's forward citations (including Bhat–Ramachandra, Nair–Shorey, Hajdu–Papp–Szakács, and De Koninck et al.), Takeda's title and alternate names, the [specialist wiki](https://erdosproblems.ai/wiki/problems/factorials_binomials/E0373), the [numbered forum's indexed snapshot](https://www.erdosproblems.com/forum/thread/373), and the [Erdős Problem a Day report](https://www.erdosproblemaday.com/report/373). That report independently pursues recursive factoring and the necessary condition $q!\mid R$ for the largest prime of the residual product $R$. It makes no full claim. The official entry and discussion both returned HTTP 403 on direct access; search indexes are not substitutes for checking for new posts. Also consulted the Formal Conjectures statement/status only, and searched alternate names across public GitHub, arXiv and web-indexed preprint/claim sites. DataCite, Hexagon and the putative Ulam PDF did not return inspectable records through the public search tool. The repo instructions and checklist were read on the current refs, targeted issue searches (Hickerson, Erdős 373) showed no matching tracking issue, neither branch README matched, and open PR query was empty. The complete preclaim venue/branch audit is not certified here. No claim or publication PR was opened.

## Counting the exceptional integers

Let $H(X)$ be the number of integers $n\le X$ admitting any nontrivial identity, including those four solutions. Combining the gap theorem with a counting result not used in the original Erdős reduction gives the unconditional estimate
```math
H(X)\le
 \exp\!\left(O\!\left(
 \sqrt{\frac{\log X}{\log\log X}}\;\log\log\log X
 \right)\right).
```
This is a deduction from published theorems, not a claim of priority or finiteness.

Choose $K=\lceil 3\log\log X\rceil$. Bhat–Ramachandra implies $2\le k=n-a_1\le K$ for all sufficiently large $X$ and all $n\le X$ participating in a solution: the small fixed exceptional range in their asymptotic statement is absorbed by increasing $X$. Cancel $a_1!$. For each fixed $k$ the map
```math
n\ \longmapsto\ R_k(n)=n(n-1)\cdots(n-k+1)
```
is injective on integers $n\ge k$, since each factor is positive and strictly increases. Its value at a solution is a Jordan–Pólya number (a product of factorials) at most $X^k$. By [De Koninck, Doyon, Razafindrasoanaivolala and Verreault, bound (1.3)](https://arxiv.org/pdf/2107.09114), the number $J(Y)$ of such numbers up to $Y$ satisfies
```math
\log J(Y)=O\!\left(\sqrt{\log Y}\,\frac{\log\log\log Y}{\log\log Y}\right).
```
Thus $H(X)\le K J(X^K)$, which gives the estimate using $\log(X^K)=O(\log X\log\log X)$. There is no bound on the number of factorial factors in this argument. The estimate is on integers $n$, not the number of multiplicity vectors representing a given $n$. The counting bound does not force the intersection to become empty beyond $16$.

## Large gaps require several distinct high-valuation sites

Here is a separate necessary condition relevant to trying to rule out hypothetical large solutions. Fix $\kappa>0$ and a finite set $S$ of primes. Consider solutions with $k\ge\kappa\log\log n$. For each $p\in S$, choose an integer $t_p$ from the tail $[n-k+1,n]$ with maximal $p$-adic valuation. For every tail index $t$,
```math
\sum_{\substack{p\in S\\ t_p=t}}\frac{\log p}{p-1}
\le (1+o(1))\,\frac{\log\log n}{k}.
```
In particular, if the same site maximizes both the $2$- and $3$-adic valuations, then $k\le (1/(\log 2+(\log 3)/2)+o(1))\log\log n$, versus the general factor $1/\log 2$. More generally, taking more fixed primes forces arbitrarily many distinct maximizing sites along any hypothetical sequence with fixed $\kappa$. This alone does not force a contradiction: the number of available sites is $O(\log\log n)$ and grows.

Proof. Removing one maximal-valuation site from a block of length $k$ leaves at most $\lfloor(k-1)/p^j\rfloor$ multiples of $p^j$ for each $j\ge1$. Indeed, if the block contains a multiple of $p^j$ then the removed site is also a multiple, and the span between consecutive multiples is $p^j$. Sum to get
```math
 v_p(R_k(n))-v_p(t_p)\le (k-1)/(p-1).
```
Write $R_k(n)=\prod_{i\ge2} a_i!$. For every integer $m\ge2$, $v_2(m!)\ge\lfloor m/2\rfloor\ge m/3$. The displayed estimate with $p=2$ gives $v_2(R_k(n))\le \log n/\log 2+k$. Hence $\sum_{i\ge2} a_i=O(\log n)$ by the gap theorem, and in particular every small factorial index is $O(\log n)$. Those indices at most $B=(\log\log n)^2$ contribute to $\log R_k(n)$ at most $O(\log n\log B)=o(k\log n)$, using $\log(m!)\le m\log B$ for $m\le B$. Since $\log R_k(n)=(1+o(1))k\log n$, the remaining large factorials carry almost all that logarithmic weight, and
```math
\sum_{a_i>B,\ i\ge2}a_i\ge
 (1-o(1))\frac{k\log n}{\log\log n}.
```
Indeed each $\log(a_i!)\le a_i\log a_i$ and each $\log a_i\le \log\log n+O(1)$. For each fixed prime $p$, Legendre gives $v_p(m!)=(m-s_p(m))/(p-1)$, where $s_p(m)=O_p(\log m)$ is its base-$`p`$ digit sum. Uniformly over $m>B$ this is at least $(1-o(1))m/(p-1)$. Thus $v_p(t_p)$ is at least $(1-o(1))k\log n/((p-1)\log\log n)$ after subtracting the $O(k)$ total valuation outside the maximal site. At any site $t$, $\sum_{p\in S:t_p=t}v_p(t)\log p\le\log t\le\log n$ by unique factorization. This proves the assertion, uniformly for fixed $S,\kappa$. Since $\sum_{p}\log p/(p-1)$ diverges (already $\sum_p 1/p$ does), the number of occupied sites is unbounded in such a sequence. Very short gaps, in particular $k=2$, are not excluded.

In fact, at least a positive fraction of the $k$ tail sites must maximize the valuation for some prime in a slowly growing set. For $0<\kappa\le1$ put $B_1=(\log n)^{\kappa/20}$ and $Y=\sqrt{B_1}$. For sufficiently large $n$, the bound above on the sum of the small indices is at most $5\log n$ (since $3/\log 2<5$ and $k=O(\log\log n)$). Thus the indices at most $B_1$ contribute at most $5\log n\log B_1\le k\log n/4$ to $\log R_k(n)$. The sum of the remaining indices is at least $(3/4-o(1))k\log n/\log\log n$. For $m>B_1$ and any $p\le Y$, the digit-sum bound $s_p(m)\le(p-1)(1+\log m/\log p)$ gives $s_p(m)/m=O(Y\log B_1/B_1)=o(1)$ uniformly, since $(1+\log m)/m$ decreases. Subtracting the contribution away from the maximum as before gives $v_p(t_p)\ge k\log n/(2(p-1)\log\log n)$ simultaneously for all these primes. Summing $v_p(t_p)\log p$ over them, each occupied site can supply at most $\log n$. The estimate $\sum_{p\le Y}\log p/(p-1)=(1+o(1))\log Y$ follows by partial summation from the prime number theorem for $\sum_{p\le Y}\log p$ (replacing $1/p$ by $1/(p-1)$ adds a bounded error). The number of occupied sites is therefore at least $(\kappa/80-o(1))k$, in particular at least $\kappa k/100$ for sufficiently large $n$. This still leaves room for such an allocation, and supplies no argument ruling out the short-gap case.

## Exact checks of the elementary inputs

The bounded checks below verify the four known identities, the injectivity used in the count, and the valuation estimate that accounts for the other sites. They do not test asymptotic theorems or claim a new finite classification range.

~~~js
const ps=[2,3,5,7,11,13,17];
let checks=0;
function ck(x){if(!x)throw Error("check "+checks);++checks}
function val(n,p){let v=0;while(n%p===0){++v;n/=p}return v}
const fact=m=>m===0?1n:BigInt(m)*fact(m-1);
for(const [n,...a] of [[9,7,3,3,2],[10,7,6],[10,7,5,3],[16,14,5,2]]){
  ck(a[0]<=n-2&&a.every((b,i)=>b>=2&&(!i||a[i-1]>=b)));
  ck(fact(n)===a.reduce((r,b)=>r*fact(b),1n));
}
for(let k=2;k<=23;++k){
  let prev=0n;
  for(let n=k;n<=600;++n){
    let tail=1n;
    const terms=Array.from({length:k},(_,i)=>n-i);
    for(const t of terms)tail*=BigInt(t);
    ck(tail>prev);prev=tail;
    for(const p of ps){
      const v=terms.map(t=>val(t,p));
      ck((p-1)*(v.reduce((a,b)=>a+b,0)-Math.max(...v))<=k-1);
    }
  }
}
console.log({checks});
~~~
