# Review of common neighbors in the Bollobás–Erdős graph for a fixed irrational parameter

OpenAI Codex and Cinna Davis · 26 December 2026

Section and equation numbers below refer to <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/bollobas-erdos-fixed-irrational/PROOF.md>.

## The question in Remark 2

B. Bollobás and P. Erdős, *An extremal problem of graphs with diameter 2*, Mathematics Magazine **48** (1975), 281–283, <https://doi.org/10.1080/0025570X.1975.11976513>.

- Page 281, <https://users.renyi.hu/~p_erdos/1975-04.pdf#page=1>, defines $`P(p,k)`$ for $`1\le k\lt p`$. Every pair must have at least $`k`$ paths of length at most two.
- Page 282, <https://users.renyi.hu/~p_erdos/1975-04.pdf#page=2>, fixes $`1\lt c\lt (3+\sqrt5)/2`$ and takes $`p=\lfloor ck\rfloor`$ for the asymptotic extremal theorem.
- Page 283, <https://users.renyi.hu/~p_erdos/1975-04.pdf#page=3>, gives the quadratic construction in Remark 2 with $`d=c^{-1/2}+\epsilon`$. The vertices are the integers from 1 through $`p`$. The difference in the edge rule is an ordinary integer difference. The paper allows a parameter depending on $`p`$, credits Cassels with the reciprocal of the least prime at least $`p`$, and asks at the end about using every irrational.

The proposed sufficient estimate counts $`1\le t\le p`$ for which both $`\{\alpha(t-i)^2\}`$ and $`\{\alpha(t-j)^2\}`$ are less than $`d`$. It requires $`d^2p+o(p)`$ uniformly in $`1\le i\lt j\le p`$. If the pair is adjacent the test includes both endpoints, while the path count includes the direct edge once. If it is nonadjacent the test includes neither endpoint. Thus the simultaneous count, common-neighbor count and short-path count differ by at most two.

A fixed positive $`\epsilon`$ gives $`d^2>1/c`$, so the proposed uniform estimate would suffice. A failure of the estimate alone would leave open whether the graph still has enough paths. The negative deviation at $`d_*=c^{-1/2}+\epsilon_0(c)`$ puts the path count strictly below $`k`$ on an infinite sequence. Monotonicity then gives the same failure at all smaller positive thresholds. The ordinary edge count has the proposed asymptotic. The argument concerns the last question of Remark 2 and leaves the extremal problem of Remark 1 separate.

## Where the uniform estimates appear

### Pinch and the two later theorems

R. G. E. Pinch, *A sequence well distributed in the square*, Mathematical Proceedings of the Cambridge Philosophical Society **99** (1986), 19–22, <https://doi.org/10.1017/S0305004100063878>. The publisher's extract, <https://www.cambridge.org/core/journals/mathematical-proceedings-of-the-cambridge-philosophical-society/article/abs/sequence-well-distributed-in-the-square/B671B00CF9A5ACB9A4671408272AC40D>, poses the simultaneous counting question with an irrational parameter, a common threshold and uniformity in the pair. The extract makes no demand of uniformity in the threshold. R. F. Tichy's review, Zbl 0581.10024, <https://zbmath.org/0581.10024>, accessible via <https://api.zbmath.org/v1/document/_search?search_string=an%3A0581.10024>, reports a proof. We could consult the extract and that secondary report but could not inspect the full article. The comparison in Section 7 uses the following statements as printed by their respective authors.

**Thomason.** Andrew Thomason, *Random graphs, strongly regular graphs and pseudo-random graphs*, in *Surveys in Combinatorics, 1987*, London Mathematical Society Lecture Note Series **123**, 173–195, <https://www.dpmms.cam.ac.uk/~agt2/bcc.pdf#page=1>. On p. 185, <https://www.dpmms.cam.ac.uk/~agt2/bcc.pdf#page=13>, the order $`n`$ of $`R(n,\alpha,\delta)`$ can be composite. Theorem 5.3 attributes to Pinch [56] the upper bound

```math
C_n(i,j)\le\delta^2n+f_\alpha(n),\qquad f_\alpha(n)=o(n)
```

for all pairs throughout the family at fixed irrational $`\alpha`$. Reference [56] is the 1986 paper, <https://www.dpmms.cam.ac.uk/~agt2/bcc.pdf#page=22>. The surplus in (1) contradicts this bound even at a single fixed $`\delta\in(0,1)`$. The jumbledness conclusion in the preceding paragraph survives by (9). The definition on p. 177, <https://www.dpmms.cam.ac.uk/~agt2/bcc.pdf#page=5>, asks for an induced edge estimate with error proportional to the size of the subset. The short running head of this survey is also the title of a separate article, *Pseudo-random graphs*, pp. 307–331, <https://doi.org/10.1016/S0304-0208(08)73063-9>.

**Bollobás.** Béla Bollobás, *Random Graphs*, second edition (2001), Chapter 13, *Explicit Constructions*, <https://doi.org/10.1017/CBO9780511814068.015>. Page 368, <https://www.liutianren.com/discrete/ref/Probabilistic%20Method/Random%20Graphs%20%28B%C3%A9la%20Bollob%C3%A1s%29.pdf#page=386>, introduces $`R(n,\alpha,\delta)`$ with the strict cutoff after the separate prime-order graph of Theorem 13.16. The text credits Pinch (1985). The journal paper appeared in 1986. Theorem 13.17 on p. 369, <https://www.liutianren.com/discrete/ref/Probabilistic%20Method/Random%20Graphs%20%28B%C3%A9la%20Bollob%C3%A1s%29.pdf#page=387>, asserts

```math
\left|C_n(i,j)-\delta^2n\right|\le f_\alpha(n),\qquad f_\alpha(n)=o(n),
```

with one function for all $`0\lt\delta\lt1`$ and all $`i\lt j`$. Either sign in (1) contradicts this. Allowing the error to depend on the fixed threshold cannot restore the bound.

### The block construction of Bolla and Elbanna

Marianna Bolla and Ahmed Elbanna, *Matrix and discrepancy view of generalized random and quasirandom graphs*, Special Matrices **4** (2016), 31–45, <https://doi.org/10.1515/spma-2016-0004>. The construction spans pp. 37–38, <https://d-nb.info/1385325372/34#page=7> and <https://d-nb.info/1385325372/34#page=8>. For distinct $`i,j`$ in a class $`C_u`$ the text asserts uniformity in the pair and deduces a simultaneous count over $`t\in C_v`$ of $`p_{uv}^2 n_v+o(n_v)`$. In the single-class case put $`u=v=1`$, $`n_1=n`$ and $`p_{11}=d`$. The displayed count on p. 38 is then exactly the test of Remark 2, including the endpoints. Its uniform estimate fails by (1).

Their preprint *Generalized quasirandom properties of graphs*, version 2, pp. 10–11, <https://arxiv.org/pdf/1508.04369v2#page=10> and <https://arxiv.org/pdf/1508.04369v2#page=11>, attributes uniformity in $`i-j`$ to Pinch and displays the one-class count in (7) there. It refers to Theorem 6 of its reference [32] for a shifted block. These are the preprint authors' descriptions. The preprint uses a closed square. For irrational $`\alpha`$ and a given threshold, at most one nonnegative integer $`s`$ can satisfy $`\{\alpha s^2\}=d`$, since otherwise $`\alpha`$ times a nonzero difference of squares would be an integer. Equality therefore adds at most two indices per coordinate, hence at most four per pair.

Marianna Bolla's academic doctoral dissertation, *Clustering graphs and contingency tables with spectral methods* (2016), p. 93, <https://real-d.mtak.hu/930/7/dc_1249_16_doktori_mu.pdf#page=94>, also uses uniformity in the difference to give the block count. Uniformity under translations of a fixed pair leaves its difference fixed. Passing to all differences is precisely the issue here. The counterexample concerns this common-neighbor estimate. It supplies no general objection to quasirandomness or to other conclusions about block models.

## What older approximation results already give

We give two deductions for this graph from earlier work on sequences and Diophantine approximation. For the rational approximations used in (1), the pigeonhole principle suffices.

**A surplus from repetitions.** Michael Boshernitzan and David Damanik, *The repetition property for sequences on tori generated by polynomials or skew-shifts*, Israel Journal of Mathematics **174** (2009), 189–202, <https://doi.org/10.1007/s11856-009-0109-7>. In their preprint, Definition 1 on p. 1 and Theorem 3 on p. 7, <https://arxiv.org/pdf/0708.3234#page=1> and <https://arxiv.org/pdf/0708.3234#page=7>, the repetition property of $`\alpha n^2`$ modulo one is equivalent to $`\liminf_{q\to\infty}q\|q\alpha\|=0`$. For irrational $`\alpha`$ satisfying this condition take a sequence with $`q\|q\alpha\|\to0`$, set $`k=\lfloor2q/c\rfloor`$, $`p=\lfloor ck\rfloor`$ and use $`i=1,j=q+1`$. Then $`p=2q+O_c(1)`$ and the phase difference is

```math
q\alpha(2t-2-q).
```

It tends uniformly to zero modulo one. The proportion of common neighbors tends to $`F_d(0)=d`$ by (4). Thus this class already gives a counterexample to a universal upper bound. The condition excludes badly approximable irrationals, and this particular limit is a surplus.

**Both signs for almost every parameter.** Erez Nesharim, René Rühr and Ronggang Shi, *Metric Diophantine approximation with congruence conditions*, International Journal of Number Theory **16** (2020), 1923–1933, <https://doi.org/10.1142/S1793042120500980>. Theorem 1.2 and the discussion on pp. 1–2 of their preprint, <https://arxiv.org/pdf/1902.01381#page=1> and <https://arxiv.org/pdf/1902.01381#page=2>, credit G. Harman with the one-dimensional case, <https://doi.org/10.1017/S030500410006477X>.

Use that case with $`\theta=2\alpha`$ and the decreasing function $`\psi(s)=1/(s(1+\log s))`$, whose sum diverges. Apply the theorem first to $`(-a,q)\equiv(0,1)\pmod2`$ and then to $`(-a,q)\equiv(1,1)\pmod2`$. After intersecting the two full-measure sets and rescaling, for almost every $`\alpha`$ there are positive $`q\to\infty`$ in each case with

```math
q|2\alpha q-a|\le \frac1{1+\log q}\longrightarrow0.
```

One may negate both integers to make $`q`$ positive. The corresponding conclusion also follows from Faustin Adiceam, *Rational Approximation and Arithmetic Progressions*, Theorem 2, <https://arxiv.org/pdf/1408.6151#page=2> and <https://arxiv.org/pdf/1408.6151#page=3>. In his notation take both progression steps equal to two and $`\Psi(s)=\psi(s)/s`$. The series of $`n\Psi(2n+1)`$ diverges.

Use the same orders and pair as for the surplus. By (6) the difference of the phases is $`-aq/2+o(1)`$ modulo one, uniformly in $`t`$. The limits from (4) are $`F_d(0)=d`$ and $`F_d(1/2)=\max(0,2d-1)`$. For a direct check, the first phase alone is equidistributed by Weyl's theorem. A uniformly vanishing perturbation of the other test can affect only points near the two endpoints of its limiting arc. This gives both limits without invoking the full overlap formula.

The smaller of these limits is below $`d^2`$ by $`\min(d,1-d)^2`$. Thus the almost-everywhere case already yields a deficit sufficient for the short-path application. Both deductions use particularly close approximations. Section 3 instead needs only $`q|2\alpha q-a|\lt1`$. It allows the phase difference to traverse a fixed positive length on the circle. The two choices of that length give both signs even if only one parity of $`aq`$ occurs on the chosen sequence.

## Checks on the argument

### Uniformity with moving vertices

The quadratic estimate (5) has a supremum over the linear coefficient. This is essential when the character is evaluated at vertices depending on the graph order. The differencing step uses fixed shifts first. For each nonzero difference of those shifts and each character with $`h+l\ne0`$, the limiting geometric frequency is $`2(h+l)\alpha`$ times that shift difference, hence stays away from the integers for all sufficiently large orders. There is no rate uniform over all irrational limits or all parameter sequences.

Adding the same uniform shift to both coordinates preserves every character with $`h+l=0`$. The new measure can be concentrated on a union of lines. The passage to squares needs only its two uniform marginals, since the small neighborhoods of the sides are horizontal or vertical strips. In particular it does not require that the two coordinates become independent. The mesh in the threshold is fixed before sending the order to infinity.

### A second count for the witnesses

For fixed $`\alpha`$ one can verify (7) directly. Let $`D(M)`$ be the signed discrepancy in counts of $`\{\alpha u^2\}`$ in a fixed arc for $`1\le u\le M`$, with $`D(0)=0`$. Quadratic equidistribution gives $`D(M)=o(M)`$, hence $`\max_{M\le p}|D(M)|=o(p)`$ by splitting off a fixed initial segment. Restricting $`t/p`$ to a fixed interval makes $`t-i`$ run over consecutive integers in $`[-p,p]`$. Split at zero, reflect negative integers and subtract prefixes. The discrepancy is bounded by $`4\max_{M\le p}|D(M)|+O(1)`$ independently of $`i`$.

Thus $`(t/p,\{\alpha(t-i)^2\})`$ tends in distribution to uniform area for any moving $`i`$. In Section 3 the rounding gives $`|m-p/2|\le1`$ and $`p|e|\to S`$. The distance between the actual difference and $`b+\sigma S(t/p-1/2)`$ on the circle is at most

```math
\tfrac12\big|p|e|-S\big|+|e|.
```

For any fixed $`\eta>0`$ the limiting and actual second tests therefore agree eventually outside the two strips of vertical half-width $`\eta`$ about the sloping boundary levels. These strips have area at most $`4\eta`$. They and the limiting test region have boundary of area zero, so the rectangle calculation applies by finite approximation. Let $`\eta`$ decrease to zero. Integration in the second coordinate gives (7).

### The signs and the slack

The term $`-aq/2`$ is integral or half-integral. Dropping it would interchange the conclusions in the odd row. Removing a full period from the left shifts the center of the remainder by half a period. The residual integrals therefore have opposite signs at lengths $`3/2`$ and $`5/2`$. For instance at $`d=1/2`$ the two limiting proportions in the even row are $`5/24`$ and $`11/40`$. In the odd row they are $`7/24`$ and $`9/40`$.

In Section 4 the choice $`\epsilon_0=r_0^2/100`$ precedes the choice of $`\alpha`$. The decrease below $`1/c`$ in the limiting path proportion exceeds $`r_0^2/40-r_0^2/50=r_0^2/200`$. Since $`p=\lfloor ck\rfloor`$ implies $`k/p\ge1/c`$, rounding cannot use up this margin. The assertion allows the witness to depend on $`k`$ and $`\alpha`$. It gives no failure assertion at all large orders or for arbitrary positive slack.

### Exceptional pairs and varying parameters

The exceptional set in Proposition 3 is a set of **differences**. The frequency cutoff is fixed once the tolerance is fixed. For each retained frequency the minimum distance between distinct exceptional solutions tends to infinity. The resulting bound on their number applies even if the threshold is chosen after the pair. Each row has at most twice that many exceptional partners after taking the union over frequencies. This is enough for the absolute row sum estimate on the square of the centered adjacency matrix. The final conversion from $`d|U|^2/2`$ to $`d\binom{|U|}2`$ costs at most $`|U|/2`$.

Proposition 4 uses a sequence $`\alpha_p`$ converging to a prescribed irrational. The auxiliary modulus $`N`$ need not be prime. Its congruence to 1 modulo $`L!`$ ensures that the numerator and each fixed nonzero frequency are eventually units modulo $`N`$. Since $`q\lt p\le N`$, multiplying by these units cannot send $`q`$ to zero modulo $`N`$. The resulting complete sum vanishes. The uniform error in the truncated mean is $`O(p^{-1/2}+|h|/p)`$ for each fixed frequency $`h`$, which suffices before removing the Fourier cutoff. The constant parameter sequence has the same limit but violates (10) by (1).

## Scope of review

Separate OpenAI Codex readings checked the original question, the proof of both deviations and the historical attributions. The checks included the 1975 page images, indexed page texts for the survey and book, and the journal and preprint versions of the block construction. A proposed Lean statement expresses (1) for the three counts and the existence of the small slack in (2). The explicit value of the slack, the overlap formula, jumbledness and the varying-parameter construction are in the written proof. The written results were later [proved in Lean](FORMALIZATION.md). There is no external referee report.

The search included citation records for the original paper and for Pinch, <https://api.openalex.org/works?filter=cites:W2325841675> and <https://api.openalex.org/works?filter=cites:W2089081370>, the article metadata at <https://api.crossref.org/works/10.1017/S0305004100063878>, and searches for corrections, common-neighbor bounds, uniformity over shifts, quadratic binary sequences, repetitions and congruence restrictions. Forward searches and checks of preprint, discussion and formal mathematics collections did not locate a prior correction giving both signs and the path deficit for every fixed irrational. Citation coverage and access to full texts were incomplete. In particular we could not check the full Pinch article or the full paper of Mauduit and Sárközy on binary sequences, <https://doi.org/10.1007/s006050050071>.

The uniform estimate has been treated as proved in the literature. The result here gives a negative answer to the fixed-irrational proposal and corrects the printed estimates identified above. We make no claim of priority.
