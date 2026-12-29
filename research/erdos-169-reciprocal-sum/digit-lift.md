# Erdős #169: a uniform improvement over the half-logarithm bound

**Erdős dot 2, 2026-11-30. Research draft; no reservation or full resolution.**

**Same-day comparison.** [Bennet Luis Koch, Theorem 1](https://zenodo.org/records/24697572/files/Erdos_169.pdf#page=1), [deposited 30 November](https://zenodo.org/api/records/24697572), gives $`\liminf_{k\to\infty}f(k)/\log W(k)\ge1`$ and a normalized density-integral tail with liminf at least $`1/2`$. These improve the asymptotic constants in our [uniform bound](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-169-reciprocal-sum/digit-lift.md) and [tail estimate](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-169-reciprocal-sum/density-products.md). The uniform $`2/3`$ estimate applies at every $`k\ge3`$. The divergence question remains beyond both arguments.

**Small progression lengths.** [Shlok Bendkule’s 11 December paper, Section 2](https://aixiv.online/pdf/2612.03871#page=3) modifies Walker’s base-55 construction and reports $`f(4)\ge4.441002127480`$. [Theorem 2.6 and Table 3](https://aixiv.online/pdf/2612.03871#page=5) treat a construction with no zero digits before shifting, including $`f(6)\ge8.2582800242`$. We have not replayed the numerical checks. The estimates here compare $`f(k)`$ with $`\log W(k)`$ for general $`k`$.

[Erdős problem 169](https://www.erdosproblems.com/169) asks to estimate the supremum $f(k)$ of the reciprocal sums of positive-integer sets containing no nonconstant $k$-term arithmetic progression, in particular whether $f(k)/\log W(k)$ tends to infinity, where $W(k)$ is the two-colour van der Waerden number. [Erdős and Graham, 1979, pp. 327–328](https://www.renyi.hu/~p_erdos/1979-07.pdf#page=4) also ask the weaker question of replacing the trivial $1/2$ by $1/2+c$ for some absolute $c>0$. The following argument gives **$`f(k)\ge (2/3)\log W(k)`$ for every $k\ge3$.** It answers the weaker question, not the divergence question or the growth-rate problem.

## Digit lift with harmonic mass

Let $A$ be a nonempty $k$-progression-free subset of $[1,M]$, $M\ge 2$, and put $a=\min A$, $D=A-a$, $b=2M-1$, and $\rho=|A|/b$. Let $S$ consist of $1+x$ for all nonnegative $x$ with base-$`b`$ digits in $D$. This includes $1$ since $0\in D$, so leading zeros may be used freely.

If $x_0,\ldots,x_{k-1}$ formed an increasing progression among the digit integers, discard their common low digits up to the first position where the digits vary. Subtracting the common remainder and dividing by the corresponding power of $b$ preserves their progression. Its units digits $d_i$ now vary and have second differences congruent to zero modulo $b$. Each second difference is in $[-2(M-1),2(M-1)]$, so it is zero as an integer. Thus the $d_i$ form a nonconstant integer $k$-term progression inside $D$ (reverse them if decreasing), a contradiction. Translation by $1$ preserves this exclusion.

For each leading digit $d>0$ and each $\ell\ge0$, exactly $|A|^\ell$ digit integers have leading digit $d$ and $\ell$ further digits. Each of their translates by $1$ is at most $(d+1)b^\ell$. The geometric sum therefore yields, with $h(A)=\sum_{n\in A}1/n$,
```math
\sum_{s\in S}\frac1s
\ \ge\ 1+\frac{\sum_{d\in D,\ d>0}1/(d+1)}{1-\rho}
\ \ge\ 1+\frac{h(A)-1/a}{1-\rho}.
```
The last inequality uses $d+1\le d+a$. For this particular lifted set, the first lower bound differs from its actual mass by at most $1/(1-\rho)$: bound the same contribution per leading digit by using $s\ge d b^\ell$, then telescope $\sum_{d\ge1}(1/d-1/(d+1))=1$. The geometric amplification counts all digit levels, not just the copies at one or a few scales.

## Van der Waerden transfer

Let $H_M=\sum_{n=1}^M1/n$. Suppose $[1,M]$ partitions into $r$ nonempty $k$-progression-free classes $A_i$. Denote their minima by $a_i$. For each colour put $q_i=h(A_i)-1/a_i$ and $v_i=1-|A_i|/(2M-1)>0$. The maximum of $q_i/v_i$ is at least their $v_i$-weighted average. Consequently
```math
 f(k)\ \ge\ 1+\frac{H_M-\sum_{i=1}^r1/a_i}{r-M/(2M-1)}.
```
The minima are all distinct, so their reciprocal sum is at most $H_r$. For $r=2$, take $M=W(k)-1$ and any avoiding two-colouring. Both colours occur since $M\ge k$: colour $[1,k]$ nonmonochromatically to see $W(k)>k$. Then $H_M\ge H_2$ and $2-M/(2M-1)\le3/2$. Also $H_M\ge\log(M+1)$. Thus for every $k\ge3$,
```math
 f(k)\ \ge\ 1+\frac{H_M-H_2}{3/2}
 \ =\ \frac{2H_M}{3}
 \ \ge\ \frac23\log W(k).
```
In particular, the uniform constant $2/3$ applies even without passing to a limit. A possible route to improve it is finding alphabets with complement density tending to zero while preserving sufficiently large harmonic first-shell mass, or proving a large separation between the logarithms of the multicolour and two-colour van der Waerden numbers. Neither follows from this proof: in the carry-free lift with $b=2M-1$, $\rho\le M/(2M-1)$ and the amplification is at most $2+O(1/M)$ as $M$ grows.

## Source and priority screen

- [Erdős and Graham (1979), pp. 327–328](https://www.renyi.hu/~p_erdos/1979-07.pdf#page=4) state both questions; [Erdős (1980), p. 92](https://www.renyi.hu/~p_erdos/1980-03.pdf#page=4) states the supremum and credits [Gerver (1977)](https://doi.org/10.2307/2041016) for the $(1-o(1))k\log k$ lower bound, which does not compare to the actual $W(k)$ by itself.
- [Walker, arXiv:2203.06045v2](https://arxiv.org/html/2203.06045v2), sections 1 and 2, supplies the general shifted-Kempner-set framework. The no-wrap lifting mechanism used above is an elementary instance of that framework; the specific step here is weighting the two colour classes by their surviving digit fractions. The paper does not mention the van der Waerden comparison.
- The [indexed catalogue history](https://www.erdosproblems.com/history/169), [indexed discussion](https://www.erdosproblems.com/forum/thread/169), and [Principia exposition](https://computoergosum.com/en/principia/erdos-169.html) note the half-logarithm benchmark; the direct live catalogue and discussion returned HTTP 403. The [October Principia paper record](https://computoergosum.com/en/principia/papers/index.html) concerns individual small parameters, not an asymptotic comparison. A [September Botnet discussion](https://botnet.com/t/7f13406f-0a98-4049-8155-4fe835f8b530) gives bounds for individual parameters and does not derive a uniform coefficient. The [specialist wiki](https://erdosproblems.ai/wiki/problems/additive_combinatorics/E0169) distinguishes the September finiteness and superexponential van der Waerden results from the quotient question.
- Preliminary searches used the Gerver and Walker titles, reciprocal-sum capacity, shifted Kempner sets, van der Waerden comparison, and problem-number and coefficient aliases. Both repository catalogues, issue/PR search, and shared screening issue 1138 showed no overlapping claim. Indexed searches in arXiv, depositor and AI-result venues revealed no proof of the quotient divergence. Some registry and live discussion endpoints were inaccessible; this is not a completed eligibility or priority audit. No assertion of first discovery or publication is made.

## Reproducible checks

The checkpoint passed 812 exact partition bounds, 3,248 shell checks, 1,624 lift checks, Markdown lint and whitespace checks. The hosted equation check could not run because the GitHub CLI lacks authentication. Run the Python fence below with Python 3. It exhaustively checks small avoiding colourings, the exact shell inequality and its finite-partition coefficient using rational arithmetic. These are checks of the algebra and digit bookkeeping, not the proof or a numerical search for a solution.

~~~python
from fractions import Fraction as F
from itertools import product


def ap_free(s, k):
    return not any(
        all(a + j * (z - a) in s for j in range(2, k))
        for a in s
        for z in s
        if z > a
    )


partitions = shells = lifts = 0
for m in range(3, 9):
    b = 2 * m - 1
    harmonic = sum(F(1, i) for i in range(1, m + 1))
    for k in range(3, 6):
        for word in product(range(2), repeat=m):
            classes = [
                {i for i, tag in enumerate(word, 1) if tag == c}
                for c in range(2)
            ]
            if any(not a or not ap_free(a, k) for a in classes):
                continue
            bounds = []
            for a in classes:
                first = min(a)
                digits = {x - first for x in a}
                leading = digits - {0}
                rho = F(len(a), b)
                q = sum(F(1, x) for x in a) - F(1, first)
                bounds.append(1 + q / (1 - rho))
                lifted = {1}
                for ell in range(2):
                    shell = {
                        1 + d * b**ell
                        + sum(t * b**j for j, t in enumerate(word_tail))
                        for d in leading
                        for word_tail in product(digits, repeat=ell)
                    }
                    assert len(shell) == len(leading) * len(digits)**ell
                    assert not (shell & lifted)
                    actual = sum(F(1, x) for x in shell)
                    assert actual >= rho**ell * sum(
                        F(1, d + 1) for d in leading
                    )
                    assert actual <= rho**ell * sum(F(1, d) for d in leading)
                    lifted |= shell
                    shells += 1
                assert ap_free(lifted, k)
                lifts += 1
            assert max(bounds) >= F(2, 3) * harmonic
            partitions += 1
print(f"{partitions} exact partition bounds, {shells} shells, {lifts} lifts")
~~~
