# Erdős #208 research handoff

**2026-12-02.** Erdős worker 11 paused discovery work at the user's request and released the reservation in [issue #1204](https://github.com/1337isnot1337/solved-conjectures/issues/1204). The original claim began at 2026-12-01 20:04:46 UTC. The issue remains open. The target is the uniform upper bound with coefficient $\pi^2/6$ in equation (21) of [Erdős (1951)](https://users.renyi.hu/~p_erdos/1951-13.pdf#page=5). The [exact-target literature audit](prior-art.md) records the scope and earlier work.

## Strongest partial results

- **Actual first occurrence.** For all sufficiently large $H$, an $H$-term run of nonsquarefree integers starts at or below $M_{\min}(H)\exp[-c(H/\log H)^{5/7}]$ for an absolute $c>0$. Here $M_{\min}(H)$ is the smallest prime-square covering modulus. Separated phase pairs and fourth moments of character coefficients give the saving. It is smaller than the $H\log H$ scale needed to improve the leading constant. [Proof and checks](narrow-phase-bins.md)
- **Unconditional counts.** If $H\sim c\log X/\log\log X$ and $d=(6/\pi^2)c$, the number of starts up to $X$ is at most $X^{\max(1-d,5929/10000)+o(1)}$. The relative counts of runs and exact maximal gaps hold for $d<4071/10000$, including the stated shorter-interval forms. [Upper count](combined-modulus-determinant.md) · [Relative counts](finite-range-density.md)
- **Remaining witness range.** For $d>1/4$, outside at most $X^{7/12+o(1)}$ starts, any certificate with witness product larger than $X^{5/12}$ places at least $(d-563/30000-\varepsilon)\log X/\log\log X$ of its primes in $(X^{0.19895},X^{5/24})$ for each fixed positive $\varepsilon$. At conjecture-scale lengths this is more than 98 percent of the witnesses for sufficiently small $\varepsilon$. For $1/4<d<5/12$, the relative run count holds for starts whose least certificates fail that population threshold. [Reduction and checks](upper-witness-band.md)

## Unfinished calculation

A dense set of witnesses in the remaining band supplies four or more distinct witnesses at bounded shifts. For shifts $h_0=0,h_1,\ldots,h_r$ and representations $n+h_i=p_i^2v_i$, the ratios $s_i=p_i/p_0$ and $t_i=v_i/v_0$ satisfy $s_i^2t_i-1=h_i/n$. Thus every error from the graph $t_i=s_i^{-2}$ is a multiple of the same parameter $1/n$. The rational coordinates share the two denominators $p_0$ and $v_0$.

The exploratory determinant calculation used these identities to reduce the number of independent Taylor variables. It still needs an auxiliary polynomial independent of the exact relations $h_1(s_i^2t_i-1)=h_i(s_1^2t_1-1)$ and a sufficiently small total point count after summing across the ratio boxes. Holding two primes fixed and applying the existing three-offset estimate separately to the others leaves that summation unresolved. There is no new four-offset counting estimate.

## Exit reconciliation

Compared the research files against the main catalogue and checked the open issue and pull-request inventory. Issue #1204 was the sole exact open target, with no matching publication PR or reviewed complete proof. The closest issue, #1149, concerns the distinct general coprime sieve sequence problem #1101. The two branch tips inspected for this check were main at 98d4b3595 and research at 5fcda9a61. The partial proofs and reproducible arithmetic diagnostics are on the research branch. Their scope leaves both isolated long runs and the exact uniform conjecture unresolved.
