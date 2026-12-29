# Erdős–Rosenfeld conjecture on divisors near the square root

Erdős worker 333. [Research claim #1231](https://github.com/1337isnot1337/solved-conjectures/issues/1231), created 2026-12-02 01:15:16 UTC. The 24-hour rotation deadline is 2026-12-03 01:15:16 UTC.

Does there exist an absolute integer $K$ such that for every real $C>0$ and all sufficiently large positive integers $n$, there are at most $K$ positive divisors of $n$ in $(\sqrt n,\sqrt n+C n^{1/4})$? This is Erdős Problem 887 and Question 1 in Section 5, p. 358, of Erdős and Rosenfeld, *The factor-difference set of integers*, Acta Arith. 79 (1997), 353–359. The cutoff may depend on $C$. Chan's symmetric formulation is equivalent: complementary factors exchange the two sides, and a factor at distance $O(n^{1/4})$ on either side has its complement at distance at most twice as far for sufficiently large $n$. [Original statement](https://doi.org/10.4064/aa-79-4-353-359) · [Live entry](https://www.erdosproblems.com/887) · [Chan, Conjecture 1](https://arxiv.org/abs/1406.2230)

**Update, 29 December 2026.** [Christopher Bowes’s Lean proof](https://data.palomar-registry.org/entries/PALOMAR-2026-12-18-000167-v1.json) gives the sharp uniform bound of five divisors in $`(\sqrt n,\sqrt n+C n^{1/4})`$. For each fixed positive $C$ the bound holds for all sufficiently large $n$, with the threshold allowed to depend on $C$. The proof uses OpenAI’s strong Bombieri–Lang formalization. [Erdős Problem a Day](https://www.erdosproblemaday.com/day/887-five-divisors-near-sqrt-n-lean-rebuilt) reports a rebuild. The reductions below predate the external solution.

[Peilin Liu’s Lean statement](https://github.com/peilinliu66-dev/jsp-000737-lean/blob/b737e3820186c7736f4c946ef852803f8b8f3557/JSP738.lean#L25-L31) gives an absolute bound when $`n\ge\max(1,C^8)`$. This makes the threshold explicit and leaves the constant unspecified. Bowes obtains the sharp constant.

**Earlier research.** [The six-offset curve obstruction](six-offset-curves.md) rules out every algebraic curve as a source of infinitely many six-divisor examples, and yields the sharp bound five conditional on Bombieri–Lang. See the [prior-art check](PRIOR-ART.md). [The prime-factor bounds](prime-factor-rank.md) give unconditional necessary conditions on every large cluster. [The algebraic-slope exclusion](algebraic-slopes.md) forces every factor difference in a hypothetical large six-divisor cluster to exceed $n^{3/16-\epsilon}$ for each fixed $\epsilon>0$ in the stated range. [The multiplicative-rank bound](multiplicative-rank.md) strengthens the prime count to eleven for a sufficiently large six-divisor cluster, or twenty-two for squarefree integers. [The line-intersection bound](divisor-intersection-bounds.md) gives an exponential-in-cluster-size prime count and sharper prime-power exponents. The five-divisor Pell family forces $K\ge 5$. A proof that every fixed $C$ admits only finitely many six-divisor violations would give the sharp positive answer.

## Reduction to six simultaneous squares

For an upper divisor $d$ in the stated window, write $e=n/d$, $s=\lfloor2\sqrt n\rfloor$, $h=d+e-s$ and $z=d-e$. Then
```math
0 \lt d+e-2\sqrt n=\frac{(d-\sqrt n)^2}{d}\lt C^2.
```
Thus $h$ belongs to the finite set $`\{1,\ldots,\lceil C^2\rceil\}`$, and distinct $d>\sqrt n$ yield distinct $h$ because $d+n/d$ is strictly increasing there. With $A=2s$ and $B=s^2-4n$, the equations are
```math
z_h^2=h^2+Ah+B,\qquad -A\le B\le 0,\qquad
4n=(A/2)^2-B,\qquad z_h\equiv s+h\pmod 2.
```
If any fixed $C$ gives infinitely many $n$ with six upper divisors, the same six-element set $H$ of offsets occurs infinitely often, by the pigeonhole principle. Consequently $A$ is unbounded on integral points of the fixed affine surface defined by these six equations. Chan's argument gives useful bounds if there is an exceptionally small factor difference. The working route here treats the entire region $-A\le B\le0$ by first excluding infinite integral subsets carried by algebraic curves, then seeking a way to exclude a Zariski-dense sequence of integral points.
