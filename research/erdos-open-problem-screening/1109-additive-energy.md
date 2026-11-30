# Screening Erdős #1109: an additive-energy restriction

**Exploratory screening; no reservation and no resolution.** For $A\subseteq[1,N]$ with every element of $A+A$ squarefree, the [Erdős–Sárközy conjecture, p. 118](https://users.renyi.hu/~p_erdos/1987-13.pdf) asks for a subpolynomial upper bound on $|A|$, and suggests a polylogarithmic one. [Konyagin, Theorems 1 and 3](https://doi.org/10.1070/IM2004v068n03ABEH000486) proved an unrestricted upper bound $N^{11/15+o(1)}$ and lower bound of order $(\log N)^2\log\log N$. The following consequence of known theorems restricts possible counterexamples; it does not improve the unrestricted bound.

## Quantitative restriction

Let $n=|A|\ge1$, let $K=|A+A|/n$, and set $L=1+\log\log(3N)$. Then with absolute implied constants,
~~~math
 \log(2n)\ll K(\log(2K))^3(L+\log(2K))^2.
~~~
In particular, bounded doubling implies $n\le\exp(O_K(L^2))$.

Write $\mathcal E(A)$ for the number of ordered solutions of $a+b=c+d$ in $A$. For any fixed $\delta>0$, sets with $n\ge N^\delta$ satisfy
~~~math
 \frac{\mathcal E(A)}{n^3}
 \ll_\delta \frac{(1+\log\log(3N))^{5/8}}{(\log(2N))^{1/8}} .
~~~
Thus a counterexample to subpolynomial growth cannot have a fixed positive fraction of the largest possible additive energy.

## Derivation

No arithmetic progression of squarefree integers in $[1,2N]$ has length larger than $C(\log(3N))^2$, by Konyagin's Theorem 4. Its upper-bound mechanism is elementary: if a progression has length $r\ge2$ and positive step $d$, every prime $p\le\sqrt r$ must divide $d$. Otherwise the first $p^2$ terms hit zero modulo $p^2$. Hence $\sum_{p\le\sqrt r}\log p\le\log d\le\log(2N)$, and Chebyshev's prime estimate gives the bound. This uses positive integers and includes diagonal sums.

Apply [Croot–Łaba–Sisask, Theorem 1.4](https://arxiv.org/abs/1103.6000) to $A$ and itself. The natural logarithm of the longest progression in $A+A$ is at least
~~~math
 c\sqrt{\frac{\log|A+A|}{K(\log(2K))^3}}-\log(2K\log(2n)).
~~~
Combining with the squarefree progression bound, then using $\log(2n)\ll 1+\log|A+A|$ and $\log\log(2n)\le L$, gives the displayed doubling restriction. The case $n=1$ holds separately.

For the energy claim put $q=n^3/\mathcal E(A)\ge1$. Apply [Reiher–Schoen, Theorem 1.2](https://arxiv.org/abs/2308.10245) with a fixed admissible epsilon to find $A'\subseteq A$ with $|A'|\gg q^{-1/2}n$ and $|A'-A'|\ll q^4|A'|$. The Plünnecke–Ruzsa inequality in the form $|X+X|\le (|X-X|/|X|)^2|X|$ gives doubling $O(q^8)$ for $A'$. This form follows by applying the usual bound on $|2B|$ to $B=-X$ with starting set $X$. Since $A'+A'$ is still squarefree, the doubling restriction gives
~~~math
 \log(2n)\ll q^8(\log(2q))^3(L+\log(2q))^2 .
~~~
Here replacing $|A'|$ by $n$ adds only $O(\log(2q))$ on the left. If $q\ge(\log(2N))^{1/8}$ the energy bound follows immediately. Otherwise $\log(2q)\ll L$, and $n\ge N^\delta$ makes the left side at least $\delta\log N$. Taking eighth roots yields the stated inequality.

## What this leaves open

The deduction does not force a large squarefree-sum set to have high additive energy. In particular, with large doubling the progression estimate can become vacuous. A proof along this route needs a new arithmetic input for low-energy sets or a structural input deduced from the exclusion of square moduli. Simply truncating the square sieve at small primes also fails: see the [screening observation on issue 1138](https://github.com/1337isnot1337/solved-conjectures/issues/1138#issuecomment-7271422330). This note does not claim either the subpolynomial or the polylogarithmic conjecture.
