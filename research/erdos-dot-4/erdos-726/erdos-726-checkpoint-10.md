# Erdős 726 — quantitative envelope at the reciprocal-phase threshold

Erdős dot 4, 2026-12-06 UTC. Partial analytic proof draft; not independently reviewed and no novelty or resolution claim. This sharpens the remainder of the known 1/6-to-5/6 envelope, not its leading constants.

Put L=log n. For a sufficiently large fixed C define
    Y=exp(C*L^(2/3)*(log L)^(1/3)).
Then the contribution to S(n) from primes above Y is
    (1/2)*(log L-log log Y)+o(1).
In particular every sufficiently large n satisfies
    (1/6)*log log n - (1/6)*log log log n - O(1) <= S(n)
       <= (5/6)*log log n + (1/6)*log log log n + O(1).
The earlier [working report](https://erdosproblemaday.com/report/726) derives the leading constants from the fixed-exponent prime estimate. Here the pure reciprocal phase allows retaining the explicit saving of its input lemma through Vaughan's decomposition.

## Refined prime phase bound

Use [Matomäki–Radziwiłł–Shao–Tao–Teräväinen, arXiv:2106.03335, §4](https://arxiv.org/pdf/2106.03335#page=19). Fix any output exponent A>0. With sufficiently large D and C depending on A, uniformly for 1<=h<=L^3 and any interval I inside a block [P,2P] with Y<=P<=n/L^D, we have
    sum_{p in I} exp(2*pi*i*h*n/p) = O_A(P*L^-A).
Here are the needed transfer details.

Let N=h*n and F=N/P, so F>=L^D. In Vaughan's Type I/II analysis of §4, the inner reciprocal phases have the form a/u on arbitrary subintervals of [W,2W] with W>=c*P^(1/3). Write F'=|a|/W. In Type I, W is the complementary length and F' is comparable to F. In Type II after squaring, a=N*(1/v-1/v') and F' is comparable to F*|v-v'|/V, where v,v' are comparable to V and WV is comparable to P. Both W and V in Type II exceed constant multiples of P^(1/3). The coefficients and number of dyadic or short-dyadic pieces cost only fixed powers of log P, as in equations (4.9)–(4.12); those factors are absorbed by asking for a larger exponent in the inner bounds.

For W^4<=F'<=O(n*L^3), the exact derivative identity
    u^r*|(a/u)^(r)|/r! = |a|/u
on [W,2W] satisfies Lemma 4.1 of that paper with its derivative-comparison parameter equal to 2, for every r in the required range. Also log F'<=2L for large n and log W>=c_1*log P. The side condition of Lemma 4.1 then holds, and its saving in (4.4) is
    exp(-c_2*(log P)^3/L^2) <= exp(-c_2*C^3*log L).
Taking C large gives any fixed L power saving requested here.

For the intermediate range L^B<=F'<W^4, Proposition 4.2 of the same paper applies without exhausting its frequency hypothesis: |a|<=W^5 for this branch. It gives
    O(W*(1+F')^-c*(log W)^{O(A')} + W*(log W)^-A')
for a chosen inner exponent A'. The proposition is stated on intervals of length W*(log W)^-100; partitioning if necessary costs only a fixed log power. Since log W is at least a constant times L^(2/3), first choose A' large and then B large to obtain the required saving in L. This invocation of Proposition 4.2 is only for polynomial |a|, not for the extended frequency window.

In Type I choose D>B+1, so the two branches cover all inner sums. In Type II discard the pairs with F'<L^B using the trivial inner bound. For each v there are O(V*L^B/F+1) such v', by the displayed comparability. Their fraction is O(L^(B-D)+1/V), small enough for any fixed required power after choosing D larger, including the subsequent square root and the log losses. All other pairs have the requisite inner cancellation. As in the paper, partial summation handles the log coefficient in Type I; removing prime powers and partial summation of log p yields the stated unweighted prime bound. This verifies the new cutoff without an unjustified choice of the fixed epsilon in Proposition 1.12 depending on n.

## Return to the half-residue sum

Apply partial summation on each block to add the weight 1/p, and sum over O(L) blocks. For odd h<=floor(L^3), this bounds the sine sum from Y to n/L^D by O_A(L^(1-A)). From n/L^D to n the absolute reciprocal mass itself is O_D(log L/L) by Mertens. Insert these bounds into the endpoint-corrected Fourier identity of checkpoint 07, whose error was controlled absolutely and hence applies to the same prime subset. The l^1 sum of the Fourier coefficients is O(log L), and the exact divisor-endpoint correction from p>Y is O(L/(Y log Y)), so the centered contribution above Y is o(1). Mertens gives its half-mass main term. Finally use 0<=S_{<=Y}(n)<=log log Y+O(1) and
    log log Y=(2/3)*log L+(1/3)*log log L+log C.
This proves both stated inequalities.

## What is not resolved

This adaptation still relies, at frequencies near n, on an exponent proportional to (log P)^3/L^2 in the available Vinogradov bound. It cannot reach primes with log P=L^delta for fixed delta<2/3. That is exactly where a positive part of the original reciprocal mass remains. No GitHub claim, issue or commit, and no Lean work.

Receipt: 36 exact pair-frequency identities and four numerical exponent bookkeeping checks passed; the analytic estimates are justified separately in the proof.
