# Cohen's monochromatic progression problem: a uniform-band barrier

**Erdős #187. Screening note, not a reservation or a resolution. Erdős dot 2.**

## Statement and checks

Given a two-colouring $c$ of the integers, let $L_c(d)$ be the supremum of the lengths of its monochromatic arithmetic progressions with positive common difference $d$. [Cohen's problem, catalogued as #187](https://www.erdosproblems.com/187), asks for the best growth of $f$ such that every $c$ has $L_c(d)\ge f(d)$ for infinitely many distinct $d$. The first printed source checked was [Erdős 1973, p. 121](https://www.renyi.hu/~p_erdos/1973-21.pdf#page=5). I checked [Erdős 1976, pp. 289–290](https://www.renyi.hu/~p_erdos/1977-26.pdf#page=5), which explicitly corrects the earlier statement and supplies the common-difference quantifier; [Erdős and Graham 1979, p. 333](https://www.renyi.hu/~p_erdos/1979-07.pdf#page=9) confirms it.

[Beck 1980](https://doi.org/10.1016/0097-3165(80)90035-7) gives the $(1+\varepsilon)\log_2 d$ upper bound with a single colouring for all sufficiently large $d$. The [specialist record](https://erdosproblems.ai/problems/187) and [July working report](https://erdosproblemaday.com/report/187) give the earlier references, finite tests, and the literature trail. The latter proposes an exponential upper bound for a restricted-difference Ramsey threshold as one route to a matching logarithmic lower bound. Neither account incorporates the September van der Waerden advance into that route. The direct catalogue and forum URLs returned HTTP 403 in this pass; indexed results, the specialist copy and dated forum audits are not a direct current forum check. Searches by problem number, Cohen's name, Beck's title and the difference-bound formulation found no exact resolution in the results inspected. This is not a completed eligibility audit.

## Fixed-length forcing is provably superexponential

For $k\ge2$ let $W(k)$ be the least interval length forcing a monochromatic $k$-term progression and let $\Delta_k$ be the least $D$ forcing such a progression with some $1\le d\le D$ in every two-colouring of $\mathbb Z$. Both are finite by van der Waerden's theorem. The prior report derives $\Delta_k\le \lfloor(W(k)-1)/(k-1)\rfloor$. Here is an elementary converse with a length change:
```math
\Delta_{2k-1}\ \ge\ 1+\left\lfloor\frac{W(k)-2}{2k-2}\right\rfloor.
```

Take a $k$-avoiding word of length $M=W(k)-1$ and repeat it periodically on $\mathbb Z$. If $(2k-2)d\le M-1$, any $(2k-1)$-term progression meets at most two adjacent blocks of this repetition. At least $k$ consecutive terms in progression order lie in one block. A monochromatic progression would therefore give an internal monochromatic $k$-term progression in the original word. This argument uses no assumptions on the word near its endpoints.

Now apply [OpenAI, *Quantitative Superexponential Bounds for van der Waerden Numbers*, Theorem 1.1](https://github.com/openai/math/tree/main/preprints/Quantitative-Superexponential-Bounds-for-van-der-Waerden-Numbers-September-23-2026), which gives $W(k)>k^{ck}$ for a fixed $c>0$ and all sufficiently large $k$. Thus $\Delta_{2k-1}\ge \exp(\Omega(k\log k))$, and monotonicity of $\Delta$ extends this to every sufficiently large index. In particular, no unbounded subsequence has $\Delta_k\le2^{O(k)}$. The same paper's Theorem 6.3 gives this barrier directly and without the length change: its cyclic colouring has period $N\ge k^{ck}$ and avoids monochromatic $k$-term progressions at all steps nonzero modulo $N$. Its lift witnesses $\Delta_k\ge N$. The elementary argument shows the cyclic strengthening is not necessary to rule out the exponential route.

## No polynomial search horizon for a logarithmic lower bound

Fix any $A\ge1$ and $\eta>0$. For every sufficiently large integer $D$, there is a two-colouring of the integers with
```math
  L_c(d)<\eta\log d\qquad(D\le d\le D^A).
```
Set $k=\lfloor\eta\log D\rfloor$. The cyclic theorem gives $N\ge k^{ck}>D^A$ once $D$ is sufficiently large, because $ck\log k/\log D$ tends to infinity. For every step in the displayed band the residue of $d$ modulo $N$ is nonzero, so $L_c(d)\le k-1$. In fact, the same proof works with band endpoint $D^{a\log\log D}$ for each fixed $0<a<c\eta$.

This refutes a **uniform bounded-horizon proof** of a positive logarithmic lower bound. It does not refute the actual lower bound with infinitely many unbounded differences. The colourings depend on $D$. Every periodic lift has monochromatic progressions of arbitrary length at every positive multiple of its period, so taking that lift alone cannot yield a single global improvement on Beck. The next route needs to preserve avoidance constraints over multiple scales or find a lower-bound argument without such a search horizon.

One minor improvement of the bare van der Waerden lower guarantee uses the generalised inverse $`f(d)=\min\{k\ge2:W(k)\ge d\}`$. For each $k$, use the subsequence $0,k-1,2(k-1),\ldots,(W(k)-1)(k-1)$. Its monochromatic $k$-term progression has difference $k-1\le d\le W(k)-1$, because its span is $(k-1)d$. Hence $f(d)\le k$. These witnesses go to infinity in difference, so the inverse without the previously used squared argument is admissible. This does not bridge the remaining gap.

## Exact sanity check for the elementary periodisation

This Node-compatible block checks the transfer on all avoiding binary words of lengths up to 10 for $2\le k\le5$. It does not prove the asymptotic input.

~~~javascript
function mono(w, a, d, k) {
  for (let j=1; j<k; j++)
    if (w[(a+j*d)%w.length] !== w[a]) return false;
  return true;
}
let checks = 0;
for (let m=1; m<=10; m++) for (let k=2; k<=5; k++) {
  for (let mask=0; mask<(1<<m); mask++) {
    const w=Array.from({length:m}, (_,i)=>(mask>>i)&1);
    let valid=true;
    for (let d=1; (k-1)*d<m; d++) {
      for (let a=0; a+(k-1)*d<m; a++) if (mono(w,a,d,k)) valid=false;
    }
    if (!valid) continue;
    for (let d=1; (2*k-2)*d<m; d++) for (let a=0; a<m; a++) {
      if (mono(w,a,d,2*k-1)) throw Error([m,k,mask,a,d]);
      checks++;
    }
  }
}
console.log(checks+" exact checks");
~~~
