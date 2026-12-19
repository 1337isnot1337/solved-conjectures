# Sparse pairs with a constant number of batches

This is the geometric input to the [compression argument](proof.md). We use the proof of Sections 3–4 of OpenAI's [Sharp Logarithmic Exponents for Fixed Off-Diagonal Ramsey Numbers](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Sharp-Logarithmic-Exponents-for-Fixed-Off-Diagonal-Ramsey-Numbers-September-24-2026/paper.pdf), cited as OAI below. We specify the change to its high-moment estimate and check the range in which we use the proof. In particular, we do not substitute a variable exponent in its fixed-exponent theorem.

## Statement

Write $\sigma=\log q$, $Y=\log\sigma$, with $q$ prime. Let $\lambda$ tend to infinity arbitrarily slowly, with $\lambda\le\log Y$. Use the range

```math
 Y\le K\le C\sigma/\lambda^{12},
 \qquad P=K\lambda.
```

This covers the [original schedule](proof.md), the [four-clique refinement](scale-budget.md), the [reciprocal-density version](harmonic-scales.md) and [sequential validations](sequential.md). The last uses the enlarged upper endpoint. The proof below uses $P=o(\sigma)$, $\log\sigma=o(P)$ and $K=o(P)$, all uniform in this range. In particular $p\ge c\lambda^{11}$ in the moment calculation.

All dimension bounds and constants in hypotheses are fixed. In opposite point systems of $\mathrm{PG}(j,q)$, $2\le j\le d$, let $S\subseteq U$ and $T\subseteq V$ be nonempty. The decoder knows $U,V$. Suppose

```math
 |S||T|\ge q^{j+1}\exp(-O(K)),\qquad
 \frac{e(S,T)}{|S||T|}\le\frac{C}{q\lambda},
```

where $e$ counts incidences. Write $x=\log(|U|/|S|)$ and $y=\log(|V|/|T|)$. A message of length

```math
 O\big(qP(x+y+Y)\big)
```

describes caps $U'\subseteq U$, $V'\subseteq V$ of sizes at most $C'q^{j+1}/|T|$ and $C'q^{j+1}/|S|$, respectively. They contain at least $.99$ of their respective hidden sets. Here a cap just means an upper bound on the available set of points. Public random tables can be used with failure probability at most $Ce^{-cq}$.

The cap on the first side tests incidences with a row on the second side, and conversely. Before intersection with the inherited domain, the probability of producing a test that rejects any fixed point $a$ on the first side is at most

```math
 C' q\,|T\cap a^\perp|/|T|.
```

If $|T\cap a^\perp|/|T|\le C''/(q\lambda)$ for a fixed $C''$, this probability is at most $\sigma^{-100}$. Both conclusions hold with the sides exchanged. These are bounds on a produced test, without conditioning on later success.

## One-sided description

First suppose $|S|\le|T|$. We claim the one-sided conclusion of OAI Lemma 3.1 with description length $O(qP(x+y+P))$, covering a fixed positive fraction of $S$ by a set of size at most $|S|e^{O(P)}$ inside $U$. Its proof uses the geometric estimates in [Section 3](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Sharp-Logarithmic-Exponents-for-Fixed-Off-Diagonal-Ramsey-Numbers-September-24-2026/build/sections/02-geometry.tex) and the sampling argument in [Section 4](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Sharp-Logarithmic-Exponents-for-Fixed-Off-Diagonal-Ramsey-Numbers-September-24-2026/build/sections/03-learning.tex). We use an ambient dimension bound of at least five even when $j$ is smaller.

In the notation of those two sections let $b=O(K)$ be an upper bound for the nonnegative deficit in the logarithm of the product, and let $\tau=O(1/\lambda)$ be an upper bound for $q$ times the incidence density. Take a sufficiently large **fixed even integer** $R$, let $L=P/R$ and take the moment order $p$ to be the even integer in $[10000\sigma/P,10000\sigma/P+2)$ as in (4.1). In particular

```math
 P=o(\sigma),\quad
 \log\sigma=o(L),\quad
 b+P\tau=O(K)=o(L),\quad
 R\log(2L)=o(P).
```

One assumption in (4.2), the growth of $R$ with $\log(p+2)$, need no longer hold. Here is the replacement for the step that uses it.

### Alteration in Lemma 4.5

At the [residual root step](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Sharp-Logarithmic-Exponents-for-Fixed-Off-Diagonal-Ramsey-Numbers-September-24-2026/build/sections/03-learning.tex#L546-L586), each of the $h$ remaining vertices has at least $m=\lfloor R/800\rfloor$ witnesses with distinct neighbors and distinct radial directions. Select roots independently with probability $1/20$. **Add as roots all vertices having fewer than two initially selected witnesses.** The expected final number of roots is bounded above by

```math
 h\left(\frac1{20}+
           (19/20)^m+\frac{m}{20}(19/20)^{m-1}\right).
```

Take $R$ large enough that this is at most $h/10$. Some outcome has at most $h/10$ roots. Every nonroot has two witnesses into the final root set on different directions. Only existence is used. The recorded roots, dictionary references, and charges for direction-batch events are unchanged. In particular the enumeration is still a union bound over static certificates, with no probability multiplier for selecting or repairing the roots.

### Uniformity of the remaining estimates

For clarity we detail the scale checks for the argument we import. The section numbers and equation references here refer to OAI.

1. **Dimension reduction.** Incidence mixing bounds $|S||T|$ above by $O(q^{j+1})$. In Proposition 3.4 every projection changes the deficit by $O(1)$ and multiplies the sparsity bound by a constant. Its repeated cap intersections use $e^{O(P)}q^{(3-j)/4}\le q^{-1/4+o(1)}$ for $j\ge4$. The number of projections per dimension is bounded. Proposition 3.5 either lists the smaller set when its size is at most $100qP$, prepares the low-dimensional data, or uses a plane reduction with an additional $O(\log\sigma)=O(K)$ deficit. The latter adds $O(\log\sigma)$ to a domain gap and a factor $O(\sigma)e^b$ on lifting. These are covered by $P$ and $e^{O(P)}$. The fresh validations in those reductions use only $\tau=o(1)$ and $b=O(P)$. There is no iteration in a growing dimension.

2. **Geometry in dimensions two and three.** In Propositions 3.4–3.5 and Lemmas 3.6–3.8 the characteristic is $q$. The rich-line application is made only with $g>P/10000$ in the source notation. Thus $g$ tends to infinity there, the positive exponential margins in the rich-line hypotheses diverge, and the degree restrictions used in Lemma 3.6 are unchanged. The exceptional-set bounds use $\chi=P/100$ and $`\log(1/t_*)=O(\log\sigma)=o(P)`$ for $`t_*=(100p)^{-1}`$. Factors polynomial in $\sigma$ are absorbed by $e^{o(P)}$. The case split at $(v-1)\sigma=-4P$ uses $P=o(\sigma)$. These checks give the same input (4.3)–(4.5) to the sampling argument.

3. **Typical and exceptional contributions.** In Lemmas 4.2–4.3 use $\xi=L/100$. The regularity exceptions of relative size $O(e^{-c\xi})$ still vanish. The signal from empty exceptional hyperplanes has scale at least a constant times $B e^{-b-8P\tau}$, where $B=q^j/n'$ in the paper. Hence the discarded $B e^{-.95L}$ error is negligible. The probability cost $e^{-8P\tau}$ dominates errors $e^{-cP}$, and $(1-e^{-cL})^R=1-o(1)$ for fixed $R$. The estimates require no negative power of $\sigma$ in $\tau$.

4. **Moment count.** Choose the same fixed $R$ above larger than $400$. In Lemma 4.4 the off-diagonal exponent is $2\chi+O(R+\log\sigma)$, and the losses from powers of $L$ cost $O(R\log(2L))=o(P)$. In Lemma 4.5 the simple-singleton bound uses $R/2\ge200$. The residual argument above supplies the only growing-root requirement. The certificate overhead $\exp(O(p\log(\sigma+2)))$ is $\exp(o(pP))$. In particular the final normalized $`p`$th moment is still at most $\exp(-.1pP)$. This conclusion uses the overlap and external-event enumeration of the source, including its distinct event ledger.

5. **Capture and message length.** In Lemmas 4.6–4.7, $pP\ge10000\sigma$ and $p(b+8P\tau+O(1))=o(pP)$. This pays for the ambient union and leaves success probability at least $ce^{-8P\tau}$ in the true-law row experiment. The proposal cost for at most $2qP$ points and the extra success factor are absorbed by $O(qP(x+1))$. The finite row search has failure probability at most $Ce^{-cq}$. The bounded number of geometric reductions thus gives the asserted one-sided description.

These checks use the proofs, including the fixed-dimensional constants, and replace the power assumptions in the **statements** of Lemma 3.1 and Proposition 4.1. All displayed small ratios tend to zero along every allowed sequence of parameters.

## Two-sided caps and pointwise errors

If $x+y\ge P$ the one-sided budget is $O(qP(x+y+Y))$. If $x+y<P$, simply take $W=U$ as the description of the smaller side, at no cost. Either way we know $W$ containing a subset $X=W\cap S$ with $|X|\ge c|S|$ and $|W|/|X|\le e^{O(P)}$.

Use the fresh validation in OAI Lemmas 3.2–3.3, increasing the first row length to $\lceil C_0 q(y+Y)\rceil$ and the second to $\lceil C_0 q(x+Y)\rceil$. Here are details of the error bounds and the cost. The first ideal row consists of independent uniform samples in $X$. Keep points in $V$ with fewer than a fifth of the row length divided by $q$ hits. Incidence variance leaves at most $O(q^{j+1}/|X|)$ points with hit probability below $1/(2q)$. Among the others the expected number admitted is at most $|V|\exp(-cC_0(y+Y))$. By mixing and Markov's inequality the prescribed size cap holds with probability at least $.95$ for a large fixed cap constant. The expected fraction of $T$ lost is $O(\tau)$ by Markov on the hit count. The joint success probability is at least $.9$ for large $q$.

Generate proposed rows uniformly from $W$ and take the first wholly inside $X$ satisfying these two tests. Send its index in a public table. A row of length $h$ has acceptance probability at least $.9 e^{-O(hP)}$. Taking $\lceil e^{C_1 hP}\rceil$ proposals suffices, with failure at most $Ce^{-cq}$. The accepted row has the ideal law conditioned on its tests. Thus the probability that a given point of the opposite space is rejected by a produced row is at most twice its ideal rejection probability. Markov gives the claimed linear estimate. For a point with initial hit probability at most $C''/(q\lambda)$ into $S$, the ideal hit probability into $X$ is eventually less than $1/(20q)$. The binomial tail then gives $2e^{-c C_0 Y}\le\sigma^{-100}$ with $C_0$ fixed sufficiently large.

For the second validation start from the new cap $V'$ and use $V'\cap T$ as the true source. This is at least $.99|T|$ on success and the size ratio is $O(e^b)$. The same proof gives the other cap. The pointwise estimates hold at every history at which a test is ready, with the bound in terms of its original support. They therefore hold without conditioning on readiness. The total row-index cost is $O(qP(x+y+Y))$, including the sizes needed by the decoder. Interchange the roles if $T$ is the smaller side.
