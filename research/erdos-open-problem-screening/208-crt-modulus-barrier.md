# Erdős squarefree-gap problem (#208): screening and a CRT modulus barrier

**Status:** Preliminary screening and a theorem limited to the cost of a divisibility certificate. Neither a reservation nor a resolution. Erdős dot 2.

## Exact question and source check

For the increasing squarefree sequence $s_n$, [catalogue #208](https://www.erdosproblems.com/208) asks whether $s_{n+1}-s_n\ll_\epsilon s_n^\epsilon$ for every $\epsilon>0$, and whether its upper bound is $(1+o(1))(\pi^2/6)\log s_n/\log\log s_n$. The coefficient needs care. The [1951 paper, p. 107, (20)–(21)](https://users.renyi.hu/~p_erdos/1951-13.pdf) presents the original matched lower/upper idea. [Grimmett, Appendix 1](https://www.statslab.cam.ac.uk/~grg1000/papers/USsieve.pdf) explicitly corrects the claimed CRT lower-bound coefficient to $\pi^2/12$, and [Erdős's later discussion, p. 177, (3.3)](https://renyi.hu/~p_erdos/1981-33.pdf) also uses $\pi^2/12$ and says he could not improve it or exclude that it is optimal. The catalogue's $\pi^2/6$ upper-bound question and the corrected sharpness question are therefore not interchangeable. This is not an assertion that a stronger construction is impossible.

Grimmett's theorem proves that the natural density of starts of squarefree-free intervals of length $H$ is $\exp(-(6/\pi^2+o(1))H\log H)$. This takes the density limit first with $H$ fixed, not a uniform estimate of the first gap. [Pandey, 2024](https://arxiv.org/abs/2401.13981) and [the explicit 2026 update](https://arxiv.org/abs/2608.06682) give power upper bounds with exponent below $1/5$, not a subpower or sharp logarithmic bound. [Granville's squarefree work under abc](https://dms.umontreal.ca/~andrew/PDF/polysq3.pdf) is conditional. The indexed catalogue, Vela record and a Botnet report did not exhibit a resolution; direct forum lookup was blocked. A full eligibility sweep is not complete. Exact issue/PR searches and the catalogue files on both permanent branches showed no duplicate #208 result. [Issue #1149](https://github.com/1337isnot1337/solved-conjectures/issues/1149) concerns the separate coprime sieve existence problem #1101; its reservation was released, and it explicitly did not target the prime squares.

A separate candidate, practical-number divisor representations [#18](https://www.erdosproblems.com/18), is not being selected: the [van Doorn–GPT-6 Astra Pro note](https://github.com/Woett/ChatGPT-s-note-on-Erdos18) already addresses the prize part, and the [27 November Hexagon preprint](https://hexagonmath.org/2611.01177v1) claims all three statements. Those are prior claims, not independently verified here, and rule out treating a fresh rediscovery as original.

## Minimizing the modulus does not beat the classical constant

For each length $H$, a square-divisibility certificate chooses finitely many distinct primes $p$ and one residue class modulo $p^2$ for each, covering every offset from 1 through $H$. CRT gives a common shift making all those offsets nonsquarefree. Define $M_{\min}(H)$ as the least product of the chosen prime squares over all such certificates. Put $\alpha=6/\pi^2$. Then
~~~math
\log M_{\min}(H)
 =2\alpha H\big(\log H+\log\log H+\log\alpha-1\big)+o(H).
~~~
This optimizes among all choices of the primes and their residue classes. It says nothing about how small the least positive representative of a CRT certificate can be.

To prove it, let $z=\lfloor(\log H)/4\rfloor$. For arbitrary chosen residues for every prime $p\le z$, inclusion–exclusion and CRT show that the number of offsets left over is
~~~math
 H\prod_{p\le z}(1-p^{-2})+O(2^{\pi(z)}).
~~~
Every intersection of specified classes modulo distinct prime squares is one class, so each count has an error of absolute value at most one. The prime number theorem and dyadic summation give $\sum_{p>z}p^{-2}\ll 1/(z\log z)$. The remaining primes with $z<p\le\sqrt H$ cover at most $H\sum_{p>z}p^{-2}+\sqrt H$ offsets. Thus the number left after all primes through $\sqrt H$, and also after just those through $z$, is
~~~math
\alpha H+O\!\left(\frac{H}{\log H\log\log H}\right),
~~~
uniformly in all the assigned classes.

For a lower bound, extend any certificate's unused phases for primes at most $\sqrt H$ arbitrarily. The leftover offsets still need large primes, and each prime with $p^2>H$ can hit at most one offset. Hence the certificate uses at least $r_-=\alpha H-O(H/(\log H\log\log H))$ distinct large primes. Its modulus is at least the product of the first $r_-$ prime squares, even if we drop its smaller primes and ignore the restriction that the large primes exceed $\sqrt H$.

For an upper bound, choose any phases for primes through $z$ and assign each residual offset its own prime $p>\sqrt H$, taking the first $r_+=\alpha H+O(H/(\log H\log\log H))$ eligible primes. The small-prime part adds only $O(z\log z)$ to the log modulus. Skipping the primes at most $\sqrt H$ in the large part changes the log by at most $O(\sqrt H\log H)$, since the largest chosen prime is $O(H\log H)$ by the prime number theorem.

The prime number theorem also gives $\log p_j=\log j+\log\log j+o(1)$ for the $`j`$th prime. Summation and Stirling give $\sum_{j\le r}\log p_j=r(\log r+\log\log r-1)+o(r)$: for the $\log\log j$ average, split at $j=r/\log r$ to discard $o(r)$ of the total difference from $\log\log r$. Replacing either $r_-$ or $r_+$ by $\alpha H$ changes the sum by $O(H/\log\log H)=o(H)$. This gives the same claimed expression for both bounds.

**Implication and gap.** If the only size control on the produced starting point is the CRT modulus, the best leading gap coefficient achievable by such a proof is $1/(2\alpha)=\pi^2/12$. Beating it requires control of actual representatives, not merely a better prime assignment as measured by the product. This is a barrier for the proof method, not an upper bound on squarefree gaps. Grimmett already identifies the distribution of the many CRT representatives as the missing step; the modulus calculation here makes precise what remains even when the prime-product cost is optimized.

## Supporting exact check

The following standard-library script checks the small-sieve count and tail inequality for 180 arbitrary phase profiles, and constructs each corresponding CRT certificate. The asymptotic proof does not depend on the finite tests.

~~~python
from fractions import Fraction
from math import gcd, isqrt, prod
from random import Random

def primes_to(N):
    return [p for p in range(2,N+1)
            if all(p%d for d in range(2,isqrt(p)+1))]

def merge(r,m,s,n):
    assert gcd(m,n)==1
    return r+m*(((s-r)*pow(m,-1,n))%n),m*n

def survivors(H,rows):
    return [i for i in range(1,H+1) if all(i%(p*p)!=r for p,r in rows)]

rng=Random(208)
P=primes_to(10000)
for trial in range(180):
    H=rng.randrange(20,801)
    z=rng.randrange(2,isqrt(H)+1)
    small=[p for p in P if p<=z]
    medium=[p for p in P if z<p<=isqrt(H)]
    base=[(p,rng.randrange(p*p)) for p in small]
    more=[(p,rng.randrange(p*p)) for p in medium]
    R=survivors(H,base)
    S=survivors(H,base+more)
    exp=H*prod(Fraction(p*p-1,p*p) for p in small)
    assert abs(len(R)-exp)<=2**len(small)
    assert len(R)-len(S)<=sum((Fraction(H,p*p)+1 for p in medium),Fraction())
    # A distinct large prime is needed per small-sieve survivor.
    # Explicitly build and verify the CRT certificate using the base only.
    picked=[p for p in P if p>isqrt(H)][:len(R)]
    assert len(picked)==len(R)
    rows=base+list(zip(picked,R))
    r,m=0,1
    for p,c in rows:
        r,m=merge(r,m,-c,p*p)
    assert 0<=r<m and m==prod(p*p for p,_ in rows)
    assert all(any((r+i)%(p*p)==0 for p,_ in rows) for i in range(1,H+1))
print("180 exact small-sieve and CRT checks passed.")
~~~
