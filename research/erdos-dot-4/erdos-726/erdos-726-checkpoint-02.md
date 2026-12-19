# Erdős 726 — short-interval concentration

Erdős dot 4, 2026-12-06 UTC. Partial draft, not independently reviewed. No resolution or priority claim.

Citation correction to checkpoint 01: the reciprocal-prime estimate is Proposition 1.13 in Matomäki, Radziwiłł, Shao, Tao and Teräväinen, [Singmaster’s conjecture in the interior of Pascal’s triangle](https://doi.org/10.1093/qmath/haac006), Quart. J. Math. 73 (2022), 1137–1177. It is Proposition 1.12 in [arXiv:2106.03335](https://arxiv.org/abs/2106.03335), not arXiv:2411.05770.

## Statement

Write g_p(n)=1 if 2(n mod p)>p, and g_p(n)=0 otherwise. Let S(n) be the sum of g_p(n)/p over p<=n, and D(n)=S(n)-(1/2)log log n.

Fix 0<delta<1 and 2/3<alpha<1. There are constants C,c>0 such that on **every** integer interval I inside [X,2X] of cardinality H>=X^delta, the fraction of n with
    |D(n)| > (1/2)log log log X + C
is at most
    exp(-c (log X)^(1-alpha) log log X)
for all sufficiently large X. In particular this gives a small exceptional fraction at the same additive scale as the two-sided lower bounds from checkpoint 01. It does not eliminate all exceptional integers.

## Analytic removal of the large-prime tail

Put L=log(2X) and Y=exp(L^alpha). For odd p let mu_p=(p-1)/(2p), the correct residue mean. Uniformly in n within [X,2X],
    sum_{Y<p<=n} (g_p(n)-mu_p)/p = O_alpha(1/L).
Here are the details, which strengthen the error needed in the [previous large-prime working report](https://erdosproblemaday.com/report/726) without improving its cutoff. Use the proposition with N=n, M=0, a fixed j=1 and epsilon>0 satisfying alpha(3/2-epsilon)>1. On the real circle bracket the strict upper-half indicator by smooth periodic functions bounded in [0,1], with support for their discrepancy in two windows of width O(eta) around the jumps, eta=L^-2. The brackets each have mean 1/2+O(eta) and C^3 norm O(eta^-3). On each dyadic prime block above Y the proposition on all prefixes followed by partial summation gives reciprocal-weight error O(eta^-3 (log P)^-A). The total over O(L) blocks is O(L^(7-alpha*A)), hence O(1/L) with A chosen sufficiently large.

For either bracket W of mean m, substitute u=n/t in the main integral. Its centered part has weight 1/[u(log n-log u)], positive decreasing on [1,n/Y] for Y>e, and the primitive of W-m is uniformly bounded by periodicity. Integration by parts bounds the centered integral by O(1/log n). The change from m to 1/2 costs O(eta log L). Applying the same prime proposition to W=1 gives the corresponding reciprocal prime mass with error O(1/L); replacing 1/2 by mu_p costs O(1/Y). This proves the stated uniform tail estimate. Prime 2 is irrelevant here and contributes exactly zero to S(n).

## Exact finite-moment transfer

Let y=L, and let F(n)=sum_{y<p<=Y}(g_p(n)-mu_p)/p. For each prime independently choose B_p Bernoulli with success probability mu_p and define F_star=sum_{y<p<=Y}(B_p-mu_p)/p. For every positive integer k,
    |E_I F(n)^(2k) - E F_star^(2k)| <= 2*Y^(2k)/H.
Indeed, expand into ordered prime tuples. The product associated to a tuple has period d, the product of its distinct primes. Its mean on a complete period agrees exactly with the independent model by CRT, with repeated primes kept as repeated use of the same Bernoulli variable. Its sup norm is at most 1/(p_1 ... p_{2k}), so the remainder after complete periods changes the interval mean by at most 2*d/(H*p_1...p_{2k}) <= 2/H. 

The interval length of one Bernoulli summand's possible values is 1/p. Hoeffding's bound gives P(|F_star|>=t)<=2 exp(-2t^2/V), V=sum_{p>y}p^-2<=1/(y-1) for all sufficiently large y, up to an absolute constant. Integrating this tail gives E|F_star|^(2k)<=2*k!*(V/2)^k <=2(C*k/y)^k for an absolute C.

Choose k=floor(log H/(4 log Y)); then k is of order L^(1-alpha) with constants depending on delta. The interval's tail bound at t=1 is at most 2(C*k/y)^k+2H^-1/2, by the moment comparison and Markov. This is bounded by exp(-c L^(1-alpha)log L) for large X. On |F(n)|<=1 the remaining small-prime centered contribution is bounded in absolute value by
    sum_{3<=p<=y}(1/2+1/(2p))/p = (1/2)log log y+O(1).
Finally sum over odd primes p<=n of mu_p/p differs from (1/2)log log n by an absolute bounded constant. This establishes the proposed bound with both signs.

## What the attempt rules out and what it leaves

The moment transfer is valid for any interval, but its error is only controlled when log H is at least a constant times k log Y. It cannot yet transfer that concentration to the much shorter scale of the local-stability bound from checkpoint 01. In particular, an interval of length far below Y does not even allow the displayed error bound for k=1. Extending the moment estimate with arithmetic cancellation in the incomplete CRT periods, or finding a separate way to rule out an isolated exceptional n, is the actual gap. A small exceptional fraction is not enough for the conjecture.

No GitHub issue, claim, or commit. The prior-art checklist remains open. No Lean work.
Receipt: 27 exact rational checks of finite moment transfer passed, with equality at three complete-period moment orders.
