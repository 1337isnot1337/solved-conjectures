# Alternating masks and the last row

This proves the near-balanced case of [the description claim](masked-rows.md), then the easier unbalanced plane case. Use the notation, regularity and estimates of [the pencil calculation](pencil.md). In particular $n$ denotes the prepared size on the side being estimated, and $B=q^j/n$. Use $\sigma=\log q$, $P\to\infty$, $P=o(\sigma)$, $b+1=o(P)$ and normalized incidence $\tau=o(1)$. Preparation preserves these estimates with at most a constant factor on $\tau$ and an additive constant on $b$.

## 1. One pilot per side

The initial mask in each system is the entire original domain in that system. When estimating one side we use the last mask in the opposite system as a family of hyperplanes. It is always required to contain at least $.9$ of the opposite prepared set. We first screen hyperplanes separately for each orientation, using a single pilot consisting of a $\mathrm{Poisson}(qP)$ number of independent uniform draws on that orientation's prepared support $A_0$. Fix $\eta>0$ sufficiently small depending on $R$. A hyperplane is eligible if it has at most $\eta P/4$ pilot hits. We need the following properties for each orientation.

At least $.99$ of the opposite prepared set is eligible. At most $q^j e^{-.1P}$ typical hyperplanes are eligible.

Among exceptional hyperplanes with $\lambda_H>\eta$, those eligible satisfy

```math
\sum_H\lambda_H(1+4\lambda_H)^R
\le qB e^{-c_1P}.
\tag{1}
```

Keep only eligible typical hyperplanes in the sums below. For $H$ through $z$ write $r_{zH}$ for the sum of $\min(1,a_l)^R$ over rich directions in $H$ through $z$, zero in the plane. Then

```math
\sum_{z\in A_0}\sum_{H\ni z}
    (\delta_H^2+r_{zH})\le nB e^{-c_1P}.
\tag{2}
```

Here and in the proof $c_1$ may be decreased by a fixed factor. The expected excluded fraction in the opposite prepared set is $O(\tau/\eta)=o(1)$ by Markov on the hits. The eligibility probability at $\lambda_H>\eta$ is at most $e^{-\lambda_HP/4}$ by the Poisson tail. For typical hyperplanes we have $\lambda_H\ge.9$. For (1) use $|\mathcal E|=O(qB)$ and the uniform exponential bound even with the polynomial factor. In (2), before restricting to eligible hyperplanes the first sum is $O(nB)$ by (3) of the [geometry calculation](pencil.md#1-geometry). The second is $O(q^3)=O(nB)$ in dimension three by (4) there, since at most $q+1$ planes contain a direction. Thus Markov gives all properties together with probability $1-o(1)$. Fix these pilots for all intermediate rows.

## 2. An intermediate row

Take the intersection of the current opposite mask with the eligible hyperplanes. In this intersection let $W$ consist of those with $\lambda_H\le\eta$ and write $Z=|W|$. By the mask requirement, the pilot and the incidence assumption, $Z\ge c q B e^{-b}$. This follows by discarding at most an $O(\tau/\eta)$ fraction of the opposite prepared set for the $\lambda_H$ condition. We send $Z$, not the set $W$.

Use (5) of [the score definition](pencil.md#2-scores) with the intersection as mask, $\rho=(i+1)^{-2}$ and no own-cell multiplier. Admit sampled points and those with score below $.4Z/q$, always within the original domain. Write $\theta=.05 Z/q$. The following two error estimates separate the effect of the family $\mathcal B$ in (7) of the pencil calculation.

### Extra points

For an upper bound on the number admitted we may first exclude from the estimate all irregular centers, all centers on any rich direction, and centers on fewer than $.8Z/q$ members of $W$. Their numbers are respectively $o(n)$, at most $Cq^{2.02}$ in dimension three (none in the plane), and $O(q^{j+1}/Z)=O(ne^b)$ by variance. Sampled points are all in the support.

At any remaining unsampled center we apply [the other-terms estimate](pencil.md#4-the-other-terms) to the complement of $\mathcal B$. The ordinary means are nonnegative by (6) and the even power. On $W$, $v_H\le\eta$, so each ordinary mean is at least $(1-4\eta)^R\ge.9$. There are no rich groups. The probability that any common weak group direction receives a hit in any batch is at most $Rq^{.002-.01}$ in dimension three. If none is hit, (9) there changes the one-batch means by $O(q^{-.01})$, since $\rho/(1-b_z)\le 4$. Even after multiplication and summation over (8) there, the change is $O(B q^{-.009+o(1)})=o(\theta)$. The concentration error $2Bq^{-.0001}$ is also $o(\theta)$. Thus the admission probability is at most

```math
 q^{-.007}+\Pr\left(\left|\sum_{\mathcal B}Y_H\right|>\theta\right),
 \tag{3}
```

using the conditional law for an unsampled center. The second probability will be small by the mask size.

### Hidden points

On $A_0$ we need an upper estimate for the score. All estimates used here for an unsampled $z$ can be integrated with the indicator that $z$ is unsampled, since the conditioning was just for that center.

For an exceptional $H$ the absolute product has expectation at most $(1+4\lambda_H)^R$, since in one batch a hit has probability at most $\rho v_H$ and the no-hit factor is one. Summing over centers of $A_0$, using $|H\cap A_0|=n\lambda_H/q$, gives at most

```math
 2\eta n Z/q+nB e^{-c_1P}
```

for all such terms together, by (1) and $(1+4\eta)^R\le2$. This is uniform in the mask.

For typical terms outside $\mathcal B$, ordinary means are bounded by $C_R|\delta_H|^R$. If assigned to a group with common direction of strength $a$, the expected absolute value of the conditional mean is at most

```math
 C_R\big(|\delta_H|^R+\min(1,a)^R\big).
 \tag{4}
```

Indeed (9) of the pencil calculation gives an absolute bound $C(|\delta_H|+a)$ without a direction hit. With a hit, its absolute value is at most $1/(1-b_z)$ and the probability is at most $\rho a$. Take expectations in each batch before multiplying. Here $a\le v_H<2$. Thus on regular hidden centers the sum of expected absolute means is $o(nZ/q)$ by (2), since any weak group term from $a^R$ is at most $q^{-.01R}$ before a constant factor. The concentration estimate applies to this typical subfamily on its own.

Markov on these sums, the $o(n)$ irregular centers, and the concentration failure bound imply that the expected fraction lost from $A_0$ is at most $.001$ for large $q$ and small enough $\eta$, plus the average probability of the $\mathcal B$ event in (3). Indeed if the absolute contributions from the exceptional sum and the specified typical means together are at most $.2 Z/q$, concentration and a bulk contribution at most $\theta$ ensure admission. This argument uses the fresh row with the pilot already fixed, so it allows arbitrary earlier masks satisfying the two requirements on size and capture.

## 3. Shrinking the masks

Use the original orientation $s\le t$. Put $n_S,n_T$ for the two prepared sizes and

```math
 L=q^{j+1}/n_S^2,\qquad L'=q^{j+1}/n_T^2 .
```

Then $L\ge c_2$, $LL'\ge c_2$, and $L\le q^{6\epsilon}$ for a fixed $c_2>0$. This accounts for a possible imbalance of the two noise scales $B^2/D$.

Let $`a_i=.01P\,2^i`$ and start at $i=0$. At even $i$ rebuild the first mask with size at most $q^j e^{-a_i}/L$. At odd $i$ rebuild the second with size at most $q^j e^{-a_i}$. Continue through the first odd $i$ with $a_i\ge .0001\sigma$. Thus $a_i<.0004\sigma$ throughout for large $q$ and the number of rows is $O(\log\sigma)$.

For a hyperplane family of size at most $\delta q^j$, the pencil count is at most $2\delta D$ except at $O(q/\delta)$ centers by variance. For the first row use this with $\delta=e^{-.1P}$ for eligible typical hyperplanes. For subsequent rows use the preceding mask density bound as $\delta$. In every row $\delta\ge q^{-.001}$, so these exceptional centers number $o(n)$ and may be added to the deterministic exclusions on both sides. Everywhere else $|\mathcal B|\le 2\delta D$. Hence

```math
 \frac{\theta^2}{M_i^2\delta D}\ge
 c_3\,\frac{e^{-2b}}{M_i^2}
 \begin{cases}
 L e^{.1P},& i=0,
 \\ LL'e^{a_{i-1}},& i\ {\rm odd},
 \\ L e^{a_{i-1}},& i\ge2\ {\rm even}.
 \end{cases}
 \tag{5}
```

Here $\log M_i=O_R(1+\log(i+1))=o(a_i)$ uniformly, and $b=o(a_i)$. By (7) of [the moment calculation](pencil.md#3-the-terms-with-small-deviations-and-weak-overlaps) the second term of (3) is $o(e^{-a_i})$ at odd rows and $o(e^{-a_i}/L)$ at even rows. For example in even rows one may use $c_4 L e^{a_i/3}$ in (5) and raise its reciprocal to $p/2$. All deterministic exclusions and the $q^{-.007}$ error are negligible relative to the prescribed mask size. By Markov and Section 2 each row meets the size bound and retains at least $.9$ of its corresponding prepared set with probability at least $.8$, conditional on previous successful choices. Rebuilding in the original domain avoids accumulating support losses.

## 4. A final row on the first side

Use the last second mask, of size at most $q^{j-.0001}$, **without** the eligibility test. Use fresh batches with $\rho=P/R$ and own-cell multipliers as in (5) of the pencil calculation. Write $n=n_S$. The following argument adapts [OAI Lemma 4.3](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Sharp-Logarithmic-Exponents-for-Fixed-Off-Diagonal-Ramsey-Numbers-September-24-2026/build/sections/03-learning.tex#L242-L301).

Let $`W_*`$ be the exceptional members of the mask with no samples of the final row anywhere on them, and $`Z_*=|W_*|`$. With probability at least $c_5 e^{-C_5 P\tau}$,

```math
 Z_*\ge Z_0=c_6 qB e^{-b-C_5P\tau},
 \qquad
 \sum_{H\in W_*}\lambda_H\le .001 Z_* .
 \tag{6}
```

In fact at least half of the opposite prepared set is still in the mask with $\lambda_H\le C_5\tau$. Each such hyperplane is empty with probability at least $e^{-C_5P\tau}$. The count of successes is bounded by the number of trials, so with probability at least $e^{-C_5P\tau}/2$ it reaches half its expected lower bound. The expected contribution of $\lambda_H\ge10^{-4}$ to the sum in (6) is $O(qB)e^{-.0001P}$ by (2) of the pencil calculation. Markov suffices since $b+P\tau=o(P)$.

For every outcome of (6), at least $.99n$ hidden centers have at most $`.1 Z_*/q`$ incident members of $`W_*`$ by double counting, and all except $`O(q^{j+1}/Z_*)`$ ambient points have at least $`.8 Z_*/q`$ by variance. At any unsampled regular center the exceptional sum differs from the number of incident members of $`W_*`$ by at most $2b_z C B e^\xi=o(Z_0/q)$. Empty members contribute exactly one. An own-cell hit gives zero and any outside hit gives a factor of absolute value at most $2b_z$.

It remains to show that the typical sum has magnitude below $.1 Z_0/q$ on all but $.01n$ further centers, with failure probability $o(e^{-C_5P\tau})$. We give the details because these errors now have to be small in comparison with the **hidden** size even when counting ambient points.

* For $\mathcal B$, use the mask-size variance bound in Section 3 and $\theta=.03Z_0/q=B e^{-o(P)}$ up to constants. Exclude $O(q^{1.0001})=o(n)$ centers. In (7) of the pencil calculation $M_i=1$ and $\theta^2/(2q^{-.0001}D)\ge q^{.00009}$ for large $q$. The tail bound is at most $q^{-20}$.
* For the remaining typical subfamily use the concentration conclusion of Section 4 of [the pencil calculation](pencil.md#4-the-other-terms). The error at each good center is $o(Z_0/q)$ and its failure probability is at most $q^{-20}$. Its ordinary means have sum of absolute values at most $C_R(1+\rho)^R e^{-.75P}B e^\xi$ by (6) there and regularity. These bounds are uniform over the fixed own-cell counts.

For the group means let $a$ denote common direction strength. If $a\le.1$, conditional on fewer than $R/2$ batches hitting that direction, (9) there gives the following bound in absolute value for each product mean:

```math
 C_R(1+\rho)^R e^{-.65P}
(|\delta_H|^{R/2}+a^{R/2}).
 \tag{7}
```

Indeed a batch without such a hit uses the difference of exponentials with $v_H-a\ge.65$, and in a hit batch the absolute mean is at most $2e^{-.96\rho}$. With at least $R/2$ hit batches just use $C_R e^{-.65P}$. The $\delta_H$ terms in (7) are negligible by regularity. The weak groups have $a<q^{-.01}$, so their $a$ terms are negligible too. The probability of even one weak group with at least $R/2$ hit batches is at most $q^{.002}2^R(\rho q^{-.01})^{R/2}\le q^{-20}$.

For rich groups with $a\le.1$, sum the $a$ terms and the many-hit terms **over all centers**. The many-hit probability is at most $2^R(\rho a)^{R/2}$. There are at most $q+1$ members in each group. Thus (4) of the pencil calculation bounds the total expected absolute error from these terms by

```math
 C_R(1+\rho)^R e^{-.65P} q^3 = o(e^{-.5P})nB .
```

For rich groups with $a>.1$ there are $O(q^3)$ terms in total by the same count. For these the expected absolute conditional mean of each term is at most the expected absolute product with own-cell multipliers omitted, at most $(4 e^{-.75\rho})^R$ by typicality. These two rich-group arguments apply in dimension three only. In taking expectations over centers we may multiply each bound by the probability of being unsampled, at most one.

A union bound on the $q^{-20}$ tails and Markov on the two global error sums prove the required assertion, since $Z_0/q\ge B e^{-o(P)}$ up to a constant. In particular we can intersect with (6) without having assumed independence. Send $`Z_*`$ and admit sampled points and points with score below $`.4Z_*/q`$ in the original first domain. By the preceding estimates this covers a fixed fraction of the original first support in size $`O(n+q^{j+1}/Z_*)\le ne^{O(P)}`$, with probability at least $c_7 e^{-C_5P\tau}$ for the final row.

## 5. The unbalanced plane

For $100qP<n=s<q^{3/2-\epsilon}$ use Section 4 directly with the entire opposite domain and no previous rows. The proof of (6) and the exceptional contribution is unchanged. At a regular unsampled center the typical terms are independent because distinct lines meet only at the center. Their absolute values are at most one, and their ordinary means sum in absolute value to $o(Z_0/q)$ as before. Hoeffding gives a tail at threshold $.03Z_0/q$ about the mean at most $2\exp(-q^\epsilon)$, since $B^2/D=q^3/s^2\ge q^{2\epsilon}$. This suffices for the same union bound.

## 6. Encoding

The full successful experiment in the balanced case has probability at least $\exp(-O_d(1+\log\sigma+P\tau))$ in the prepared laws, by multiplying the conditional bounds. The total sample mean on each side, including the pilots, is $O_R(qP)$ by $\sum_i(i+1)^{-2}<\infty$. Truncating to $C_R qP$ samples costs exponentially little by Poisson tails. One may generate all rows in advance and read them in order. Likewise for the unbalanced case.

Use independent public proposals of the whole experiment, with the same Poisson lengths and points uniform in the corresponding **original** domains. Require every sample in its prepared support and the successes above. Conditional on sizes with the truncation, the change of law costs at most a factor $\exp(C_R qP(x+y+1))$. Hence sending a successful proposal index in $O_R(qP(x+y+1))$ bits leaves failure probability at most $e^{-q}$. The public proposals may be truncated by a failure symbol to keep every table finite. Send the prepared plane data, the two sizes and the $O(\log\sigma)$ scalar thresholds (counts $`Z,Z_*`$), all within this budget. The decoder reconstructs every score and intermediate mask in order. This proves the [preliminary description](masked-rows.md#2-reduction-of-parameters-and-validation).
