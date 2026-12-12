# A variance estimate for sparse pairs inside smaller domains

This is a geometric input to the [four-clique argument](scale-budget.md). It uses the cell preparation, radial estimates and sampled score of [OpenAI, Sections 3–4](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Sharp-Logarithmic-Exponents-for-Fixed-Off-Diagonal-Ramsey-Numbers-September-24-2026/paper.pdf) (OAI). The point of the estimate is the first factor in the message length. Even when it is much smaller than $\log\log q$, the test can shrink its **known domain** by an exponential factor in the distance from certain size thresholds.

## Statement

Use $\sigma=\log q$, $Y=\log\sigma$, $q$ prime, $\lambda\to\infty$ with $\lambda\le\log Y$. Put $P=h\lambda$ with $h\ge1$ and $P=o(\sigma)$. Throughout, fixed constants in $O(\cdot)$ in the hypotheses can be absorbed into the constants in the conclusion.

Use the setup of [sparse pairs](sparse-pairs.md) with $j=2$ or $3$, hidden sets $S\subset U,T\subset V$, known domains $U,V$, and

```math
 |S||T|\ge q^{j+1}e^{-O(h)},\qquad
 e(S,T)\le \frac{C}{q\lambda}|S||T|,\qquad
 x=\log\frac{|U|}{|S|},\quad y=\log\frac{|V|}{|T|}.
```

Let $n=\min(|S|,|T|)$ and set

```math
 L_2=\log(q^{3/2}/n),\qquad
 L_3=\min\left\{\log(q^2/n),\ \left|\log(n/q^{3/2})\right|\right\}.
```

For a sufficiently large absolute constant $C_0$ assume

```math
 L_j\ge C_0(x+y+P).
 \tag{1}
```

Then the two-sided caps and both pointwise errors of the [sparse-pair lemma](sparse-pairs.md) hold with message length

```math
 O\big(qP(x+y+P+Y)\big).
 \tag{2}
```

In particular, the two output tests retain at least $.99$ of each set, have sizes at most $C' q^{j+1}/|T|$ and $C' q^{j+1}/|S|$ and reject each point sparse into the opposite set at rate $O(1/(q\lambda))$ with probability at most $\sigma^{-100}$. Here and below the rejection estimate concerns the event a test is produced and rejects the point. The probability of failure to produce tests is at most $Ce^{-cq}$. Changing the fixed coefficient in (1) covers all size changes by bounded factors in applying this result.

## Reductions

Take $|S|=n$. It is enough to produce a decoder-known $W\subset U$ with $|W|\le n e^{O(P)}$ and $|W\cap S|\ge c n$. Indeed, the [two fresh validations](sparse-pairs.md#two-sided-caps-and-pointwise-errors) then use rows of lengths $O(q(y+Y))$ and $O(q(x+Y))$ and cost $O(qP(x+y+Y))$. This step uses $h=O(P)$ and $\lambda\to\infty$. No lower bound $P\ge Y$ is used in these validations.

Enumerate $S$ in $U$ when $n\le100qP$ using $O(\sigma+n(x+1))$ bits. Otherwise use [OAI Proposition 3.5 and Lemmas 3.6–3.7](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Sharp-Logarithmic-Exponents-for-Fixed-Off-Diagonal-Ramsey-Numbers-September-24-2026/build/sections/02-geometry.tex) with $g=\log(n/q^{3/2})$. In dimension two and when $j=3,g<0$ use all of $S$. When $j=3,g>0$, (1) gives $g\ge C_0P$. The preparation either keeps at least half of $S$ with no large planar concentration, or keeps at least half partitioned into the ordered cells of a plane list. The threshold in the source is $K_p=n^{4/3}q^{-1}e^{-g/5}$ and the list length is at most $q^{1/2}e^{-2g/15}$. Its description costs $O(q)$ bits. We need only the center–line bound from the proof of Lemma 3.7, for strengths $a>e^{-g/20}$. The ratios $M/n^{1/3}$ and $M^2/K_p$ there tend to infinity as positive powers of $e^g$, and $n/M=O(q^{41/40})$ as required by the rich-line lemma. Here $M$ is its richness threshold. Thus the application with $g\to\infty$ works without a comparison of $P$ to $Y$.

If a plane $\Pi$ contains at least $.02n$ points of $S$, the following argument avoids the logarithmic loss in the projection of the opposing set. Put $S_1=S\cap\Pi$ and retain the at least half of $T$ having incidence fraction $O(1/(q\lambda))$ into $S_1$. Each restricts to a line in $\Pi$. By planar mixing the number of different restrictions is at most $C q^3/n$. Each line has exactly $q$ possible lifts. Writing $q^4 e^{-b}$ for a product lower bound with $0\le b=O(h)$, retain those restrictions carrying at least $c_1 q e^{-b}$ of these lifts. Taking $c_1$ sufficiently small leaves at least $|T|/4$ lifts. Thus the set $T_1$ of retained restrictions satisfies

```math
 |T|/(4q)\le |T_1|\le Cq^3/n.
```

Transmit the plane and the rounded lift threshold. The decoder uses $U\cap\Pi$ and all lines with at least that many lifts in $V$. The two logarithmic gaps are at most $x+O(1)$ and $y+b+O(1)$, and the new product deficit is $O(h)$. This reduction is needed only for $g>0$, where $T_1$ is the smaller set and its distance $L_2$ is at least $g-O(1)$. Apply the dimension-two conclusion, taking the required constant in (1) for dimension three larger than that for dimension two. The returned cap of $S_1$ suffices for $W$. There is only one such reduction.

It remains to prove the one-sided description in dimension two and for the prepared small-cell or residual case in dimension three.
## A sharper sum of overlaps

Write $S'$ for the retained set of size $n'\ge n/2$ and $B=q^j/n'$. As in the source, $O_z$ is the cell in the first listed plane through $z$, empty if no such plane exists. Its fraction $f_z=|O_z|/n'$ is at most $.04$. Put $`X_z=S'\setminus(O_z\cup\{z\})`$. Fix an even integer $R\ge 400$. For two distinct hyperplanes through $z$, write $\theta_{HH'}=q|X_z\cap H\cap H'|/n'$. We use only hyperplanes with $q|X_z\cap H|/n'\le2$.

I claim that outside a set of $O(n)$ ambient points,

```math
 Q_{j-1}+\sum_{H\ne H'}\theta_{HH'}^R
 \le C_R B^2 e^{-L_j/2},\qquad Q_i=1+q+\cdots+q^i .
 \tag{3}
```

The diagonal term alone follows from the definition of $L_j$. In dimension two all off-diagonal overlaps vanish. In dimension three the radial lines through $z$ have strengths $a_\ell=q|X_z\cap\ell|/n'$ with sum at most $q$. Each accounts for at most $Cq^2$ ordered pairs, and only strengths at most two occur in the sum. For $g<0$ the crude bound $C_R q^3$ suffices since $q^3/B^2\le e^{2g}$.

For $g>0$ the part with $a_\ell\le e^{-g/20}$ contributes at most $C q^3 e^{-(R-1)g/20}$. For each dyadic range of larger strengths at most two, OAI's center–line count above gives $O(q^2/a^2)$ pairs $(z,\ell)$ with strength at least the lower endpoint $a$. For the lowest interval use the exact cutoff $e^{-g/20}$ by a right limit. It follows by a geometric series that the sum of the remaining contributions over **all centers** is at most $C_R q^4$. The count where this contribution exceeds $B^2e^{-L_3/2}$ is at most

```math
 C_R q^4 e^{L_3/2}/B^2
 \le C_R n (n/q^2)e^{L_3/2}\le C_R n.
```

This proves (3). The factor gained in (3) will be used on a variance. A bound on the second moment that includes the square of the mean would lose it.

## The centered score

Here are details of the use of [OAI Lemmas 4.2–4.4](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Sharp-Logarithmic-Exponents-for-Fixed-Off-Diagonal-Ramsey-Numbers-September-24-2026/build/sections/03-learning.tex). Put $\ell=P/R$, use $R$ independent Poisson batches of mean $q\ell$ with uniform points in $S'$, and define $\lambda_H=q|H\cap S'|/n'$. Exceptional hyperplanes have $|\lambda_H-1|>.1$ or a cell with normalized mass deviating from its fraction by more than $.02$. Write $Z$ for the exceptional hyperplanes empty in all batches, $z_0=|Z|$, $`z_*(z)`$ for the number through $z$.

The source's regularity estimate removes $O(n)$ centers so every remaining pencil has at most $B e^{\ell/100}$ exceptional members. For its typical hyperplanes write $\lambda'_H=q|X_z\cap H|/n'$ and $\delta_H=\lambda'_H-(1-f_z)$. Then $.75\le\lambda'_H\le 2$, $|\delta_H|\le .18$, and $\sum_H\delta_H^2\le C B e^{\ell/100}$. This uses only the incidence variances and $\ell\to\infty$. By the empty-set argument in Lemma 4.3, with probability at least $ce^{-O(P/\lambda)}$,

```math
 z_0\ge z_{\min}=c q B e^{-O(h+P/\lambda)},\qquad
 \sum_{H\in Z}\lambda_H\le .001 z_0.
 \tag{4}
```

Indeed at least half of $T$ has $\lambda_H=O(1/\lambda)$, and the expected empty fraction there is at least $e^{-O(P/\lambda)}$. On the other hand the sum of $\lambda_H$ over all exceptional hyperplanes is $O(qB)$, so the expected contribution from empty ones with $\lambda_H\ge10^{-4}$ is $O(qB e^{-10^{-4}P})$. These estimates suffice because $h+P/\lambda=o(\ell)$ for fixed $R$.

Take an unsampled center $z$ and condition on its being unsampled and all the sample counts on $O_z$. Put $b_z=e^{-\ell(1-f_z)}$. For each $H$ through $z$, in each batch take

```math
 \mathbf 1_{\{H\cap O_z\ {\rm empty}\}}
 \left(\mathbf 1_{\{H\cap X_z\ {\rm empty}\}}-b_z\right).
```

The score is the sum over the pencil of the products over batches. It can be decoded from the row and plane data. On a regular pencil the exceptional part differs from $`(1-b_z)^R z_*(z)`$ by at most $b_z B e^{\ell/100}=o(z_{\min}/q)$.

Write $`T_z^*`$ for the typical part. After conditioning, the first factors are fixed zero-one multipliers. The parenthesized variable has mean $u_H=e^{-\ell\lambda'_H}-b_z$ and for distinct $H,H'$ its covariance is

```math
 c_{HH'}=e^{-\ell(\lambda'_H+\lambda'_{H'})}
                   (e^{\ell\theta_{HH'}}-1).
```

In particular $|u_H|\le\ell e^{-.75\ell}|\delta_H|$ and $0\le c_{HH'}\le\ell e^{-.75\ell}\theta_{HH'}$. Hence $\sum_H |u_H|^R\le B e^{-.6P}$ for large $q$, bounding the conditional mean in absolute value. For the variance the off-diagonal summands are, up to the zero-one multipliers,

```math
 (u_Hu_{H'}+c_{HH'})^R-(u_Hu_{H'})^R .
```

The constant term cancels. By Hölder, the sum of absolute values at order $a=1,\dots,R$ in the expansion is at most

```math
 \binom Ra
 \left(\sum_H |u_H|^R\right)^{2(1-a/R)}
 \left(\sum_{H\ne H'} c_{HH'}^R\right)^{a/R}
 \le C_R B^2 e^{-L_j/(2R)} .
```

The diagonal terms are bounded by $Q_{j-1}$, so (3) bounds the conditional variance by $C_R B^2 e^{-L_j/(2R)}$. Consequently, outside the static exceptional centers, the probability of being unsampled with $`|T_z^*|\ge z_{\min}/(10q)`$ is at most $e^{-c_R L_j}$, using (1), (4)'s deterministic threshold, and Chebyshev. We have not conditioned on (4).
## Conclusion

Include all sampled points and every other point of $U$ with score below $z_0/(2q)$. The encoder sends $z_0$. The static exclusions above have size $o(n)$, since the last estimate for (3) actually gives $C_R n e^{-L_3/2}$ and regularity costs $O(n e^{-2\ell/100})$. For the random typical-term failures use their expected number within $U$, at most $n\exp(x-c_R L_j)$. By increasing $C_0$ in (1), Markov's inequality gives fewer than $.01 n'$ such failures except with probability $o(e^{-O(P/\lambda)})$, where the comparison is with the lower bound for (4). The Poisson upper tail beyond $2qP$ is smaller still.

On (4), double counting incidences with $Z$ gives $`z_*(z)\le .1z_0/q`$ on at least $.99n'$ points of $S'$. Incidence variance gives $`z_*(z)\ge .8z_0/q`$ outside $O(q^{j+1}/z_0)$ ambient points. Since $R$ is fixed and $b_z\to0$ uniformly, the score test therefore captures a fixed positive fraction of $S$ in a set of size at most $n e^{O(P)}$, with probability at least $c e^{-O(P/\lambda)}$. This is the only point at which we need simultaneous control on the known domain, and (1) pays for its size relative to the support.

As in OAI Lemma 4.7, propose the Poisson batches uniformly from $U$, accepting only successful rows contained in $S'$. For rows of size at most $2qP$ the proposal probability is at least $e^{-2qP(x+\log 2)}$ times the true-law probability. An index of $O(qP(x+1))$ bits in a fresh public table suffices with failure probability $Ce^{-cq}$. Together with the reductions and the final validations this proves (2).

This argument uses no centered moment above order two for the **sum over the pencil**. The number $R$ of independent batches in its summands is a fixed large constant. The test is useful in the interior of a range of set sizes. It provides no such saving for unrestricted domains at the balanced size.
