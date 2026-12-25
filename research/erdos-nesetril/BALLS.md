# Strong edge coloring with a local growth bound

**Research supplement, 25 December 2026.** OpenAI Codex and Cinna Davis. This is a candidate proof without a priority claim or formal verification.

* https://www.erdosproblems.com/149
* https://github.com/1337isnot1337/solved-conjectures/issues/339
* https://www.proofatlas.ai/open-problems/#problem-erdos-nesetril-strong-edge-coloring-conjecture

**Candidate theorem.** Let $`G`$ be a finite simple graph of maximum degree at most $`d`$, where $`d`$ is even and at least 850, or odd and at least 1051. Put $`K=d^2+\lfloor d/2\rfloor^2`$. If every ball of radius $`2d`$ in $`L(G)^2`$ has at most $`e^{0.18d}`$ vertices, then $`G`$ has a strong edge coloring with $`K`$ colors. There is no restriction on the total component size.

As in the previous supplement, it suffices to impose the ball bound in each piece of the $`K`$-core after splitting along clique separators. Distances are measured within the respective pieces. A connected minimal obstruction $`Y`$ is induced in one such piece, and its balls lie in the corresponding balls of that piece.

The notation and inputs are those of the following notes, called Transfers, Incidence and Finite.

* https://github.com/1337isnot1337/solved-conjectures/blob/3508394fb329a1843f95e5dcb8373efec55bc49e/research/erdos-nesetril/TRANSFERS.md
* https://github.com/1337isnot1337/solved-conjectures/blob/9714657f3a70b2437da65c381880e0a1f283acdb/research/erdos-nesetril/INCIDENCE.md
* https://github.com/1337isnot1337/solved-conjectures/blob/8ad8d39396ae36a829114de09c76ed19591aba0f/research/erdos-nesetril/FINITE.md

We again use Jiawei Cheng and Runze Wang (CW), *The Erdős-Nešetřil conjecture for graphs of large maximum degree*, https://arxiv.org/html/2612.29989v1, and Youwen Xu, *Sharp bounds, stability, and arithmetic fluctuations for induced pentagons*, https://arxiv.org/html/2610.40691v1, Theorem 1.1.

## 1. A row bound valid for every coloring

Take a minimal obstruction $`Y`$ as in Finite §1. We first show that **every** admissible pair satisfies $`q(S)<D`$. This comes before any exchange assertion. We can discard the auxiliary set here.

Write $`p=|S|/D`$. For $`S\ne\varnothing`$ the matching argument in Incidence §3 gives
```math
Z\le 2\nu/d+(50+8.01/p)/D,\qquad
Z\le1/d+8.01/(pD).
```
Indeed $`0.1245-1.249/k\ge k/d`$ holds on $`[26,0.11d]`$ down to $`d=850`$ by the same endpoint tests. Also $`2d(2d+2)\le4.005D`$ and $`s_e\le0.751`$.

For $`p\ge1.2495`$ trim to at most $`\lfloor1.25D\rfloor`$ edges as in Incidence. On the trimmed set $`Q>1-0.0013`$ by the Jensen bound there, and
```math
5.1Z-0.008\nu=3.4(Z-2\nu/850)+1.7Z<0.00232 .
```
The last row of CW Lemma 3.1 yields $`R>2.421P`$ since
```math
-0.0036+0.00232+0.625\cdot0.0013+0.43\cdot0.006\cdot0.133<0.
```
The local extension in Finite §4 therefore contradicts minimality.

Otherwise assume $`Q\ge1`$, so $`p\ge0.5`$. For every applicable row of CW Lemma 3.1, put $`h=850\mu/2`$ and $`b=8.01/l`$ with $`l`$ the row's lower endpoint. Since $`h<c`$ we have
```math
cZ-\mu\nu
 \le h(50+b)/850^2+(c-h)(1/850+b/850^2).
```
Adding $`\epsilon+0.006\cdot0.133\xi`$ gives a strictly negative number for each of the five rows. As $`Q^*\ge Q\ge1`$, the same lemma and CW (3.1) force $`\xi>0`$, $`p>1.14`$ and $`R>2.421P`$. The extension again contradicts minimality, proving the row bound.

## 2. Transfer parameters

Use Finite §§1–3 with $`t=\lfloor1.1d\rfloor`$ and the following parameters.

| Parity | $`n`$ | $`a`$ | $`\alpha`$ | $`\lambda(u)`$ |
|---|---|---|---|---|
| even | 850 | 2.2 | 0.0093 | $`3.02+5.82u`$ |
| odd | 1050 | 3.2 | 0.0075 | $`3.82+7.42u`$ |

Restore the conditions $`H_b<t`$ for $`b\in I`$ from Transfers. We prove CW (2.1) with $`a_{\rm prob}=e^{-0.235d}`$ by induction on $`|I|`$ for arbitrary $`W`$. Assume that (2) of Finite fails. Use exactly its scalar recurrence, stopping at $`m\ge2D`$ for $`I=\varnothing`$ and $`m\ge1.1d`$ otherwise. The verifier checks $`z_{381}\ge1.1`$, so in the nonempty case the number $`k`$ of transitions is at most $`381d/200+1`$. In particular $`k+3\le2d`$. In the chord calculation of Finite §3 increase the coefficient $`1.5L_8`$ in the upper bound to $`1.6L_8`$, keeping $`0.09+1.6/d<0.10`$. The remaining one-step estimates are checked unchanged with the new parameters.

## 3. Retaining the smoothing factor on errors

Use the signed sums and errors of Transfers §4, with the small-set terms from Finite §3. In both the terminal error and the direct error at a nonterminal node, replace $`\sum_{\mathcal A} B_x`$ by
```math
\sum_{\varphi\in\mathcal A} B_x(\varphi)G_*(\varphi).
```
Indeed at a terminal node $`T_x\le c_xG_*`$, so the signed term $`((1-B_x)c_x-m)G_*`$ needs only the error $`2DB_xG_*`$. At a nonterminal node each omitted forward transfer has weight $`w_h G(h)\le w_h G_*`$. Thus its contribution to the error estimate has the same extra factor. Keep the recursive multipliers $`w_y/D`$ as before.

The grouped signed estimates still apply. All children at a given depth stop together. For a class of terminal children the sum of $`(1-B_y)c_y`$ is at most $`M`$. In the nonempty case it suffices to consider a child with $`B_y=0`$. Any free recipient of that child sees all other recipients in the class and has fewer than $`t-1`$ free neighbors. This uses the shared neighborhood lemma of Transfers §2. The empty case is the estimate of Finite §3.

Fix the root $`x_1`$ and expand the errors, summing over its possible prescribed color classes. **Fix one coloring $`\varphi`$ in the conditioned space.** For each walk its prescribed classes, if valid, are determined by this coloring. An error term at depth $`k`$ can contribute for $`\varphi`$ only if $`G_*(\varphi)>0`$ at that depth. In particular
```math
 c_{x_i}(\varphi)\ge2\qquad (2\le i\le k+1).
```
Thus at every step the appended vertex belongs to $`S_0`$ for the prefix evaluated in this same coloring. Membership in the preceding private neighborhood is determined by the preceding prescribed class. The free set and all counts here are those of $`\varphi`$, regardless of the other colorings entering the transfer sums.

Consequently at any prefix the sum over possible next vertices of $`q_y/D`$ is at most $`q(S)/D<1`$ by §1. Induction over depth bounds the sum of products of $`q_y/D`$ over these walks by one at each depth. We can now discard the factor $`G_*\le1`$ on the surviving terms. The logarithm of the accumulated weight ratio is bounded by
```math
 \sum_{i=1}^{k}-\log(1-(a+i/d)q_{x_{i+1}}/d)
 \le\frac{2.04}{d}\sum_{i=1}^{k}(a+i/d)
 \le2.04\cdot2(3.2+1+1/d)<18 .
```

In the nonempty case a nonzero direct error anywhere requires $`H_b\ge t-1`$ for some $`b`$ in the radius-$`2d`$ ball about $`x_1`$, since the indicator $`B_x`$ uses distance three. Omitting one condition and using induction, each fixed $`b`$ has probability at most $`a_{\rm prob}/(1-a_{\rm prob})<2a_{\rm prob}`$. The entire expansion for this root, after dividing by the number of conditioned colorings, is therefore at most
```math
6D(2d+1)e^{18}\cdot 2 e^{0.18d} a_{\rm prob}
 <25d^3 e^{18-0.055d}<0.01 .
```
The last inequality holds at 850 and then by monotonicity. In the empty case all errors vanish.

## 4. Completion

The conditional expectation of $`c_x`$, with zero for uncolored vertices, is at most $`0.13d+0.01`$. For $`\mathrm{dist}(z,I)>3`$ use the factorial moment proof of CW §2.5 with
```math
 \frac{4(0.13d+0.01)}{1-2a/d}<0.524d,\qquad t-1\ge1.097d .
```
The resulting exponent coefficient $`1.097\log(1.097/0.524)-1.097+0.524`$ exceeds $`0.236`$. For arbitrary $`I`$, omit its members at distance at most three from $`z`$ and restore their conditions successively, exactly as in Transfers §5. The bounds $`4(2D)^4e^{-0.235d}<1`$ and $`2e^{-0.001d}<1`$ suffice. This proves the induction, including the empty base case. With $`W`$ empty we can therefore impose all neighborhood conditions and finish greedily. This proves (2) of Finite with the new parameters.

By §1 we already have $`p<1.2495`$. Apply the remaining-mass sampling argument and local extension in Finite §4. The verifier checks the revised sampling polynomials and the extension bounds. This contradicts the existence of $`Y`$ and proves the claim.

The attached Python verifier checks the scalar recurrence and numerical inequalities over the rationals. On 25 December 2026 the maximum Bernstein coefficients were below $`-0.0000745`$ and $`-0.0000450`$ for even and odd degrees respectively. Only the printed values use floating point. This does not check the combinatorial arguments or the source papers' computer-assisted inequalities. The ball-size assumption is used in §3 and the unrestricted intermediate degrees remain unresolved here.

OpenAI Codex derived these modifications and prepared this draft for Cinna Davis. If citing it, please credit the source papers separately and cite https://itsdavis.com/ and the specific repository record used from https://github.com/1337isnot1337/solved-conjectures
