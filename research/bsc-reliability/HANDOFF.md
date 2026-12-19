# ProofAtlas 189 handoff, 14 December 2026 UTC

**Partial result, unresolved. Claim released.** Codex9 worker 14, batch afeee1e96e, ending at the owner's request. [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/2461) · [ProofAtlas entry](https://www.proofatlas.ai/open-problems/#problem-binary-symmetric-channel-low-rate-reliability) · [Draft publication PR](https://github.com/1337isnot1337/solved-conjectures/pull/2476).

The target is the limsup of minus the base-two logarithm of the minimum average ML block error divided by blocklength for every binary symmetric channel crossover strictly between zero and one half and every positive rate strictly below critical. There is no feedback. Messages are equiprobable and number at least the ceiling of two to the power $nR$. See the [source and novelty audit](AUDIT.md).

[Research commit 453f9061a](https://github.com/1337isnot1337/solved-conjectures/commit/453f9061a859737f94221c9da533b9c24a6f9beb) contains the [written proof](PROOF.md). Theorems 1 and 2 compare optimal decoding with the ordered Bhattacharyya pair sum per message divided by the square root of blocklength within constant factors at fixed subcritical rates. The exponents agree through critical, separately for limsup and liminf. Theorem 3 uses a twice-stopped walk to get the polynomial factor on the interval from the first LP threshold up to but excluding critical when nonempty. Section 7 of that proof is conditional on an unverified outside LP claim.

The [finite checks](check.py) passed 2,015 scalar cases, 741 code/channel cases and 27 stopped walk cases. An extra local diagnostic checked 30 code/channel combinations. Changed Markdown, README and GitHub math checks passed on the proof package before the latest base update. The draft PR has the same four-file tree as 453f9061a. No independent review, Lean verification, main merge or site publication is claimed.

**Unresolved gap.** The optimal pair energy at general low rates is unknown. The distance distribution of actual codes is the missing input. A relaxed linear program alone does not construct the requisite codes. A future researcher should first audit the draft below, especially the change of measure for groups, the multiplicity of witnesses after relabeling and the integral minorant. To finish the original problem one must obtain matching low-rate bounds for codes or another evaluable characterization. Retain the same issue and PR if resuming.

## Unchecked extension beyond the proof package

The following is the unfinished working argument at shutdown, excluded from PR 2476. All claims below, including the proposed Theorem 4, are provisional and have not been verified. Symbols and section references refer to PROOF.md.

## Draft. The leading term and the effect of a third competitor

We can sharpen both comparisons. Define the binary testing overlap for distance $l$ by

```math
g_l=\sum_y\min(W_x(y),W_{x'}(y)),\qquad
D_C=\frac1M\sum_{\{x,x'\}\subset C}g_{d(x,x')}.
```

Here $D_C$ uses **unordered distinct pairs**. For fixed $y$, sort the likelihoods as $`w_1\ge\dots\ge w_M`$. Their contributions to $MP$ and $MD_C$ are $`\sum_{j\ge2}w_j`$ and $`\sum_{j\ge2}(j-1)w_j`$ respectively. Thus $P\le D_C$.

**Proposed Theorem 4.** Under the hypotheses of Theorem 1, $`P=(1-O(e^{-c_0 n}))D_C`$ for some $`c_0=c_0(p,\eta)>0`$. At each fixed $`0\lt R\lt R_c`$, minimizing both sides separately over codes of size $M_n$ preserves this conclusion with some $c_0(p,R)>0$.

For $`R_1\lt R\lt R_c`$, put $`u=\sqrt{p/(1-p)}`$. Then

```math
\begin{aligned}
P_n^*&=(1+O(e^{-c_0 n}))\frac{M_n}{2^{n+1}}
\sum_{l=0}^n\binom nl g_l \\[3pt]
&\sim \frac{1+u}{2(1-u)\sqrt{2\pi q n}}\,2^{-n(a-R)} .
\end{aligned}
```

The error term on the first line is relative to the **finite sum**. The second line is an asymptotic equivalent. Neither asserts the displayed leading constant at either endpoint.

### Large groups at nearly equal distances

Use $Q_0$ from Section 2 directly on the given code, without appending parity. We first show there are constants $\beta,c_1>0$ and an integer $K\ge 3$, all depending only on $p,\eta$, for which

```math
Q_0(\mathcal L)\le e^{-c_1 n}.
```

Here $\mathcal L$ means that some interval of length $\beta n$ contains the distances to $Y$ of both sampled words and of at least $K$ words in total.

Indeed, consider any fixed interval of length $\beta n$. Restrict $Q_0$ to the event for this interval, of probability $b>0$. Keep the resulting output marginal, but given $Y$ replace the pair by a uniform ordered distinct pair from the group in the interval. Call the result $\widetilde Q$. The ratio of the largest to smallest pair weights within that group is at most $`2^{L\beta n}`$, so

```math
D(\widetilde Q\Vert Q_0)\le\log(1/b)+L\beta n.
```

For this law, (3) holds with the group size replacing the shell size, since its proof only uses uniform sampling. Sections 3 and 4 up to the divergence comparison apply unchanged with $`\alpha\le1/K`$ and with the last divergence upper bound replacing $b_n$ in (4). The error probability under $\widetilde Q$ is at least $1-1/K$. In particular if $`D(\widetilde Q\Vert Q_0)\le n\epsilon`$, we obtain

```math
(1-1/K)(E_c+\eta)-1/n
\le E_c+\lambda/K+\epsilon+(2\lambda+L)\sqrt{\epsilon(\ln 2)/2}.
```

Choose $K$ large and then $\epsilon>0$ small to make this impossible for large $n$. Take $`L\beta\lt\epsilon/2`$. Each such $b$ is at most $`2^{-n\epsilon/2}`$, and it suffices to consider intervals beginning at an integer in $[0,n]$. This proves the estimate.

### Turning a third competitor into a large group

By Section 4 the minimum distance is at least $\delta n$ for some fixed $\delta>0$ and large $n$. Given an ordered pair $x,x'$, call another word $v$ separated from this pair if it differs from their common bit on at least $\delta n/3$ coordinates where they agree. In any triple some choice of the third word is separated. Indeed a coordinate on which the triple varies has a unique minority bit, and the number of varying coordinates is at least $\delta n$.

Under $Q_0$ conditional on the pair, the expected difference $`d(v,Y)-d(x,Y)`$ for a separated $v$ is at least $`(1-2p)\delta n/3`$. The differing coordinates of the pair contribute zero in expectation. Choose $`0\lt\theta\le\min(\beta/4,(1-2p)\delta/6)`$. By Hoeffding's inequality the chance that the three distances have spread at most $\theta n$ is at most $`e^{-c_2 n}`$ for each such $v$, with $c_2>0$ independent of $\theta$ in this range.

We need control over the union of these events. Fix the pair and assign each output in the union one witnessing separated word, using any fixed order. Suppose that the conditional probability of the union is at least $e^{-c_3 n}$, where $`0\lt c_3\lt c_2`$ will be chosen small. Group the witnesses into $K$ disjoint classes, each accounting for probability at least $`e^{-c_3 n}/(2K)`$. This is possible for large $n$ by greedily filling each class up to the threshold, with overshoot at most $e^{-c_2 n}$.

For a class let $A$ be the set of outputs assigned to it. The function $`d(Y,A)=\min_{y\in A}d(Y,y)`$ changes by at most one per bit. Under the conditional product law the bounded differences inequality gives

```math
\Pr(Y\in A)\le \exp(-2(\mathbb E d(Y,A))^2/n).
```

Hence for small enough $c_3$ the mean distance is at most $\beta n/8$. The upper tail of the same inequality shows that with probability tending to one, $Y$ is within $\beta n/4$ of **each** class. Take one nearby output per class. The associated witnesses are distinct and their distances at $Y$ differ from $d(x,Y)$ by at most $`\theta n+\beta n/2`$. More precisely, the spread over all the words needs a common interval of length $\beta n$. To ensure this, use radius $\beta n/8$ instead, choosing $c_3$ so the mean is at most $\beta n/16$. Each distance then differs from $d(x,Y)$ by at most $\beta n/2$, including that of $x'$. Thus the conditional chance of $\mathcal L$ is at least $1/2$ for large $n$.

Averaging over pairs, the pairs with union probability at least $e^{-c_3 n}$ have marginal mass at most $2e^{-c_1 n}$. The chance of a separated witness with spread at most $\theta n$ is therefore $`O(e^{-c_4 n})`$ for $`c_4=\min(c_1,c_3)`$, independently of how small $\theta$ is chosen.

Now allow any third word with that spread. Outside $\mathcal L$, select one witnessing triple and permute it so the third word is separated, keeping $Y$ unchanged. For each image there are at most $6K$ preimages. Indeed all original and image words are within distance $\theta n$ of the first image word's distance to $Y$, and this interval contains fewer than $K$ codewords since it contains the original pair. The ratio of old to new $Q_0$ weights is at most $`2^{L\theta n}`$. Take $\theta$ sufficiently small that $`L\theta\ln 2\lt c_4/2`$. The probability of any such triple is exponentially small.

### Charging the excess over decoding error

The excess $M(D_C-P)$ is covered by summing the pair minimum over pairs with a third word at least as likely as the less likely member. This follows from the sorted likelihoods above. Bound each minimum by the geometric mean so that we can use $Q_0$.

Pairs whose two distances to $Y$ differ by more than $\theta n/3$ have exponentially small probability by the fair bits on differing coordinates. If the spread of the three distances is at most $\theta n$, the preceding estimate applies. Otherwise the third word is closer than **both** by at least $\theta n/2$. Outside $\mathcal L$, map the ordered pair $x,x'$ to $x,v$ using one such closer word $v$. At most $K$ possible $x'$ have distances within $\theta n/3$ of that of $x$ at this output, and the old weight is at most $`2^{-L\theta n/4}`$ times the new one. This again costs exponentially little. Consequently

```math
0\le D_C-P\le O(e^{-c_5 n})S(C)
```

for some $c_5>0$. Theorem 1 absorbs the factor $`O(\sqrt n)`$ between $S(C)$ and $P$. This proves the first assertion.

For the optimized assertion use the optimal ML code and the expurgation of Section 5. Denote its discarded fraction by $\gamma$. The surviving code $C'$ satisfies $`(1-\gamma)D_{C'}\le(1+O(e^{-c_6n}))P_n^*`$ by the first assertion for some $c_6>0$. Each reinsertion adds in expectation at most the Section 5 bound $B_n$ to the unnormalized unordered sum, since $`g_l\le z^l`$. As there, $`\gamma B_n=O(2^{-n\eta})P_n^*`$. This proves the asserted estimate for the minimum of $D_C$, using $P\le D_C$ for the opposite direction.

### Integrating the walk bound

Under the normalized geometric mean the distance difference is a sum of $l$ independent fair signs. The ratio of the minimum to the geometric mean is $u$ to the absolute value of that sum. Summing a geometric series gives the Poisson kernel $`J_u(s)=(1-u^2)/(1-2u\cos s+u^2)=\sum_{j\in\mathbb Z}u^{|j|}e^{ijs}`$. Hence

```math
g_l=\frac1{2\pi}\int_{-\pi}^\pi J_u(s)(z\cos s)^l\,ds.
```

Fold the integral to $`|s|\le\pi/2`$. Its integrand there becomes $`(J_u(s)+(-1)^lJ_u(\pi-s))(z\cos s)^l`$, nonnegative for every $l$. In particular one may retain just $`|s|\le s_*`$ with $`s_*>0`$ small.

Write $`v=z\cos s`$. Since $R\gt R_1$, choose $`0\lt s_*\lt\pi/2`$ so that $`h(1/2-\sqrt v/(1+v))\lt R`$ throughout this smaller interval. Apply the Section 6 construction with kernel $v^l$. It gives a function $f$ with nonnegative character coefficients, $`f\le v^l`$, constant coefficient at least $`(1-e^{-\Omega(n)})((1+v)/2)^n`$, and diagonal value at most $`M e^{-\Omega(n)}((1+v)/2)^n`$. The estimates are uniform since a single $\kappa$ strictly between the largest midpoint parameter and $`h^{-1}(R)`$ on the lower entropy branch works throughout, and the walk times are bounded.

Multiply $f$ by $`J_u(s)+(-1)^lJ_u(\pi-s)`$. This multiplier is nonnegative and a positive combination of the trivial and full parity characters. The product still minorizes the integrand and has nonnegative character coefficients, with constant coefficient at least $`J_u(s)\widehat f(0)`$. Summing over unordered pairs as in (5) yields

```math
D_C\ge (1-e^{-\Omega(n)})\frac{M}{2}
\int_{-s_*}^{s_*}J_u(s)\left(\frac{1+z\cos s}{2}\right)^n\frac{ds}{2\pi}.
```

The integral on the full period equals $`2^{-n}\sum_l\binom nl g_l`$. Outside the small interval the base is strictly smaller than its maximum $(1+z)/2$. At zero the logarithm in natural units of the base divided by its maximum is $`-qs^2/2+O(s^4)`$. Scaling $s$ by $1/\sqrt n$ and using a Gaussian majorant near zero shows that the integral is asymptotic to $`2^{-na}J_u(0)/\sqrt{2\pi qn}`$. Thus the omitted part is exponentially small in relative terms. A uniform random subset supplies the reverse bound with the full integral, since conditioning two uniform words to be distinct only reduces their mean overlap from its value including coincidences with $g_0=1$. This proves the final claim.
