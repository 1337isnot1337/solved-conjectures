# Describing one side of an interior sparse pair with shorter rows

This lemma is for [the ordered-pair argument](ordered.md). It uses the finite geometry and cell preparation of [OpenAI, Sections 3 and 4](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Sharp-Logarithmic-Exponents-for-Fixed-Off-Diagonal-Ramsey-Numbers-September-24-2026/paper.pdf) (OAI). A second input is the Poisson-smoothed Good–Toulmin estimator of [Orlitsky, Suresh and Wu](https://pmc.ncbi.nlm.nih.gov/articles/PMC5127330/), including the Bessel-function estimate following Theorem 3 of that article. We give the needed analytic calculation. The score uses signed estimates of empty hyperplanes in place of emptiness indicators. We need control of the covariance of two such estimates even when the two hyperplanes meet on a line of many training points.

## 1. Statement

Write $\sigma=\log q$, $Y=\log\sigma$, $q$ prime, $\lambda\to\infty$, $Y\le K$, $P=K\lambda=o(\sigma)$. In the two opposite point systems of $\mathrm{PG}(j,q)$, $j=2,3$, use the notation and hypotheses

```math
 S\subseteq U,\quad T\subseteq V,\quad
 |S||T|\ge q^{j+1}e^{-O(K)},\quad
 \frac{e(S,T)}{|S||T|}\le\frac C{q\lambda},\qquad
 x=\log\frac{|U|}{|S|},\quad y=\log\frac{|V|}{|T|}.
```

The decoder knows the domains $U,V$. Put $n=\min(|S|,|T|)$ and let $D$ be the distance from $\log n$ to the nearest of $\sigma,3\sigma/2$ in dimension two or $\sigma,3\sigma/2,2\sigma$ in dimension three. Assume

```math
 \log n\in[\sigma,(j+1)\sigma/2],\qquad
 D\ge C_0(x+y+P).
 \tag{1}
```

With $C_0$ sufficiently large there is a message of **$`O(qP^2)`$ bits** describing one of the following sets, with the choice included.

* A set $W\subseteq U$ with $|W|\le |S|e^{O(P)}$ and $|W\cap S|\ge c |S|$.
* A set $W\subseteq V$ with $|W|\le |T|e^{O(P)}$ and $|W\cap T|\ge c |T|$.

Here $c>0$ is fixed. Public tables independent of the input may be used, with failure probability at most $Ce^{-cq}$. In dimension two we can always describe the smaller side. The point of (1) is that the length bound is independent of $x+y$, even when $x+y$ is much larger than $P$. No guarantee about individual points is asserted at this stage.

## 2. Extrapolation

Fix an even integer $R\ge400$, put $\ell=P/R$, and take a small fixed $\epsilon>0$ depending on $R$. With $C_2$ sufficiently large and then $C_0$ sufficiently large set

```math
 \rho=C_2 P^2/D\le\ell/2,\qquad
 t=\ell/\rho-1,\qquad r=2\ell .
```

For $L\sim\mathrm{Poisson}(r)$ define

```math
 f(m)=(-t)^m\Pr(L\ge m),\qquad
 F(v)=\mathbb E f(\mathrm{Poisson}(\rho v))\quad(v\ge0).
```

Since $t\ge1$, we have $|f|\le\mathbb E t^L=e^{r(t-1)}\le e^{\epsilon D}$. Differentiating the Poisson series and subtracting consecutive tails gives

```math
 F'(v)+\ell F(v)
 =(\ell-\rho)e^{-\rho v-r}
   \sum_{m\ge0}\frac{(-rt\rho v)^m}{(m!)^2}.
```

For $w\ge0$ the series with numerator $(-w)^m$ is the average of $\exp(2i\sqrt w\cos u)$ on the circle, by multiplying the two exponential series in $e^{iu}$ and $e^{-iu}$. It has absolute value at most one. Using $F(0)=1$ and integrating the differential equation yields

```math
 |F(v)-e^{-\ell v}|\le e^{-2\ell},\qquad
 |F'(v)+\ell e^{-\ell v}|\le2\ell e^{-2\ell}.
 \tag{2}
```

The derivative bound lets us center on a typical hyperplane without paying the uniform bias once per member of a large pencil.

## 3. Geometry and signal

Interchange the systems if needed so $|S|=n$. First work in dimension two or in the prepared cases in dimension three. We use [OAI Proposition 3.5 and Lemmas 3.6–3.7](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Sharp-Logarithmic-Exponents-for-Fixed-Off-Diagonal-Ramsey-Numbers-September-24-2026/build/sections/02-geometry.tex#L323-L434) with the parameters verified in [the full estimate](sparse-pairs.md). Condition (1) gives $n>100qP$. In dimension three the high-side preparation is applied only for $g>P/10000$ in the notation below. A cell containing $.04$ of a set of size at least $n/2$ requires a plane containing $.02n$ points of $S$. In dimension three with $g=\log(n/q^{3/2})>0$ we defer the case of a plane containing at least $.02n$ points of $S$ to Section 6. In the other cases use the following data.

* We have $S'\subseteq S$ of size $n'\ge n/2$. The plane list, if present, partitions $S'$ into cells by first membership. Its planes and the cell sizes cost $O(q)$ bits. At a point $z$, let $O_z$ be the cell of the first listed plane through $z$, empty if none. Write $f_z=|O_z|/n'\le .04$ and $`X_z=S'\setminus(O_z\cup\{z\})`$. There is no list in dimension two.
* For a hyperplane $H$ write $\lambda_H=q|H\cap S'|/n'$. Let $\mathcal E$ be the exceptional hyperplanes of OAI Lemma 4.2, those where $|\lambda_H-1|>.1$ or the corresponding normalized count on some cell differs from the cell fraction by more than $.02$. Put $B=q^j/n'$ and $\xi=\ell/100$. By [OAI Lemma 4.2](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Sharp-Logarithmic-Exponents-for-Fixed-Off-Diagonal-Ramsey-Numbers-September-24-2026/build/sections/03-learning.tex#L180-L240) we have $|\mathcal E|+\sum_{\mathcal E}\lambda_H=O(qB)$. Except at $o(n)$ points $z$, at most $Be^\xi$ exceptional hyperplanes contain $z$. On the others through such $z$, with $v_H=q|H\cap X_z|/n'$, we have $v_H\ge.75$ and $\sum (v_H-(1-f_z))^2\le C B e^\xi$.
* For distinct $H,H'$ through $z$ put $d_{HH'}=\min(1,q|H\cap H'\cap X_z|/n')$. Except at another $o(n)$ points,

```math
 Q_{j-1}+\sum_{H\ne H'} d_{HH'}^R
 \le C_R B^2 e^{-D/2},\qquad Q_i=1+q+\cdots+q^i.
 \tag{3}
```

Here (3) is a sum of overlaps with the strength clipped at one and all hyperplanes included. To check the extension, in dimension two the intersection contains only $z$. In dimension three a radial line of strength $a$ accounts for $O(q^2)$ ordered pairs. When $g<0$, summing $\min(1,a)^R\le a$ gives $O(q^3)$ after including the pair factor, which suffices by $q^3/B^2\le e^{2g}$. When $g>0$, the part with $a\le e^{-g/20}$ is at most $C q^3 e^{-(R-1)g/20}$. The [center–line bound of OAI Lemma 3.7](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Sharp-Logarithmic-Exponents-for-Fixed-Off-Diagonal-Ramsey-Numbers-September-24-2026/build/sections/02-geometry.tex#L650-L727) counts **all** strengths above a threshold. Use threshold one for every strength above one, and dyads down to $e^{-g/20}$ for the others. The bottom interval uses a right limit. Summing over centers gives $O_R(q^4)$, so the exceptions to (3) number at most $C_R q^4 e^{D/2}/B^2\le C_R n e^{-D/2}$. The diagonal bound follows from $n\le q^{(j+1)/2} e^{-D}$.

Take the deterministic weights $`w_H=\mathbf 1_{\{H\in\mathcal E\}}e^{-P\lambda_H}`$, total $Z=\sum_H w_H$, and $Z_z=\sum_{H\ni z}w_H$. At least half of $T$ has $\lambda_H=O(1/\lambda)$ and is exceptional. Thus

```math
 Z\ge c qB e^{-O(K)},\qquad
 \sum_H \lambda_H w_H\le .001 Z .
 \tag{4}
```

Indeed the part with $\lambda_H\ge10^{-4}$ is at most $C qB e^{-10^{-4}P}$. Averaging over $S'$ now gives $Z_z\le .1 Z/q$ on at least $.99n'$ of its points. On the other hand weighted incidence variance, using $\sum w_H^2\le Z$, gives $Z_z\ge .8 Z/q$ except at $O(q^{j+1}/Z)\le n e^{O(K)}$ ambient points.

## 4. The score and its variance

Take $R$ independent batches, each a Poisson number of mean $q\rho$ of independent uniform draws from $S'$. Include sampled points automatically. For one other point $z$ condition **only** on the absence of $z$ throughout the batches. In each batch all other point counts are still independent Poisson variables with their original means. Use the counts $N$ of this batch to form

```math
 A_H=f(N(H\cap O_z)),\qquad
 B_H=f(N(H\cap X_z))-F(1-f_z).
```

The score $M_z$ is the sum over $H\ni z$ of the products of $A_H B_H$ across the $R$ independent batches. The plane list and the counts of the samples suffice to compute it, since every sampled point has its first plane determined. No knowledge of $\mathcal E$ or of $Z_z$ is required.

Write $`\alpha_H=q|H\cap(O_z\setminus\{z\})|/n'`$, $a_H=F(\alpha_H)$, $u_H=F(v_H)-F(1-f_z)$. Then the two means are $a_H=\mathbb E A_H$ and $u_H=\mathbb E B_H$. The two families, indexed by all hyperplanes in the pencil, are independent of one another. We henceforth take $z$ outside the static exceptions of Section 3.

On typical hyperplanes, (2) gives $|u_H|\le C\ell e^{-.75\ell}|v_H-(1-f_z)|$. On the exceptional ones the bound $|u_H|\le 3$ suffices. Thus

```math
 \sum_H |u_H|^R\le C_R B e^\xi,\qquad
 \sum_{H\notin\mathcal E}|a_H u_H|^R\le B e^{-.6P}.
 \tag{5}
```

On an exceptional member, $(a_H u_H)^R$ differs from $e^{-P\lambda_H}$ by at most $C_R(e^{-.96\ell}+Pq/n')$, by (2), $1-f_z\ge.96$ and $0\le\lambda_H-(v_H+\alpha_H)\le q/n'$. By (1), $q/n'\le 2e^{-D}$. Combining this estimate with (5) and the bound on the exceptional count gives

```math
 |\mathbb E M_z-Z_z|\le C_R B e^{-.8\ell}=o(Z/q).
 \tag{6}
```

We claim that for a fixed $c_R>0$,

```math
 \mathrm{Var}(M_z)\le C_R B^2 e^{-c_R D}.
 \tag{7}
```

The diagonal contribution is at most $C_R Q_{j-1} e^{4R\epsilon D}$, which is sufficient by (3). For distinct hyperplanes write $b_{HH'}=\mathrm{Cov}(B_H,B_{H'})$ and $m_{HH'}=\mathbb E A_H A_{H'}$. We have

```math
 |b_{HH'}|\le C e^{2\epsilon D}(1+\rho)d_{HH'},\qquad
 |m_{HH'}|\le e^{2\epsilon D}.
```

To see the first bound, replace the count shared on $X_z\cap H\cap H'$ in one variable by an independent copy. That variable becomes independent of the other one. A change requires the old count or its copy to be positive, with probability at most $\min(1,2\rho q|X_z\cap H\cap H'|/n')$.

The off-diagonal summand of the variance is

```math
 m_{HH'}^R\big[(u_H u_{H'}+b_{HH'})^R-(u_Hu_{H'})^R\big]
 +\big[m_{HH'}^R-(a_Ha_{H'})^R\big](u_Hu_{H'})^R .
 \tag{8}
```

In the first term the constant power of the covariance has canceled. For each power $h=1,\ldots,R$, Hölder's inequality, (3) and (5) bound the sum of the absolute contributions by

```math
 C_R e^{4R\epsilon D}(1+\rho)^R
 (B e^\xi)^{2(1-h/R)}
 (B^2e^{-D/2})^{h/R}.
```

This is at most $C_R B^2 e^{-D/(4R)}$ taking $\epsilon$ small enough and $C_0$ large enough, since $\log(1+\rho)=o(D)$.

The second term vanishes if there is no cell at $z$. Otherwise let $\pi$ be the first listed plane through $z$. For $H\ne\pi$ a shared sample of the two cell counts requires $H'$ to contain the line $H\cap\pi$. Indeed it must contain $z$ and another point of that line. There are at most $q$ such other planes. For $H=\pi$ sum directly over all $H'$. Thus, using $|u_H|\le3$ and (5), the second terms together are bounded by

```math
 C_R e^{2R\epsilon D}(q+1) B e^\xi .
```

Since in dimension three $q/B=n'/q^2\le e^{-D}$ this also gives (7), for example with $c_R=1/(5R)$ after enlarging constants. This separate count of the contributions from the cell is essential because the cell counts are no longer zero-one multipliers.

## 5. Decoding and cost

Send a number $\widehat Z\in[.9 Z,Z]$ rounded on a fixed geometric grid. Include all sampled points and those other $z\in U$ with score below $\widehat Z/(2q)$. By (4), (6), (7) and Chebyshev's inequality, the probability that a nonexceptional center is unsampled and has $|M_z-Z_z|>.1Z/q$ is at most $e^{-c_R D/2}$, increasing $C_0$ if needed. This follows from the conditional bound, without a union over possible rows. The expected number of these errors in $U$ is $o(n)$ since $|U|=n e^x$. The exceptional centers also number $o(n)$. With probability at least $.9$ there are fewer than $.01n'$ random errors and the total samples number at most $2Rq\rho=o(n')$. Applying the two conclusions after (4) yields the desired cap of $S$.

In a public table propose batches with the same Poisson counts and uniform points in $U$. On the successful rows drawn from $S'$ the change-of-law factor is at least $e^{-2Rq\rho(x+\log 2)}$. Send the index of the first successful proposal contained in $S'$ in a table with index length $O(q+q\rho(x+1))=O(qP^2)$. Failure is at most $Ce^{-cq}$. This includes the list and size data, and one may round $P,D$ to positive integers within a factor of two in specifying the score, with the same scale estimates. One may take $P$ rounded up and $D$ rounded down, decreasing the margin in (1) by a fixed factor. The score test itself can be defined by the real expressions above. Only the finite set it selects is used.

## 6. A plane containing a large fraction

It remains to treat $j=3$, $g>0$ with $|S_1|=|S\cap\Pi|\ge .02n$ for a plane $\Pi$. Take $T_0\subseteq T$ of size at least $|T|/2$ whose members have incidence fraction $O(1/(q\lambda))$ into $S_1$. They restrict to lines in $\Pi$. Each such line $l$ has $r_l\le q$ lifts in $T_0$. Let $V_1$ be the lines having at least one lift in $V$, excluding $\Pi$ itself as a lift. We describe the smaller side in the plane by a sampling argument, to ensure that we capture a fixed fraction **of the lifts**.

Independently put each line in $T_1$ with probability $r_l/q$. Its expected size is $\mu=|T_0|/q$, and
$\log\mu=3\sigma-\log n+O(K)$ by mixing and the product lower bound. In particular $\log\mu$ is between $\sigma+D-O(K)$ and $3\sigma/2-D+O(K)$. We have $|V_1|\le |V|$, which alone would leave too large a domain gap. First remove from $T_0$ all lines with $r_l<c_1 q e^{-b}$, where $|S||T|\ge q^4 e^{-b}$, $0\le b=O(K)$. There are at most $Cq^3/n$ distinct lines by planar mixing. Thus taking $c_1$ small leaves at least $|T|/4$ lifts. Use the resulting $T_0,r_l,\mu$ for the sampling, and require at least $c_1 q e^{-b}$ lifts in $V$ for $V_1$. The estimate for $\log\mu$ is unchanged. Send the plane and the rounded integer lift threshold.

With probability tending to one the resulting size lies in $[\mu/2,2\mu]$. For all such outcomes the pair $T_1,S_1$ with domains $V_1,U\cap\Pi$ satisfies the planar hypotheses with domain gaps at most $y+O(K)$ and $x+O(1)$. The product and incidence bounds follow from the size and the individual line condition. We take the constant in (1) for dimension three sufficiently larger than for dimension two.

Fix the public tables first. Among the at most $\exp(CqP^2)$ describable planar caps, any cap of lift mass less than $c|T_0|/8$ has probability at most $\exp(-c'\mu)$ of containing at least $c\mu/2$ sampled lines, by a Bernoulli tail bound. Here $c$ is the capture fraction for the planar lemma. Since $\mu\gg q P^2$ by (1), a union bound applies. This bound holds for each fixed table, so we may also average it over fresh random tables. Independently sampling the set and tables, the probability of a successful planar description that captures at least $c|T_0|/8$ lifts tends to one. The encoder may use a fresh independent experiment until success, sending its number among $O(q)$ attempts. The failure probability is at most $Ce^{-c'q}$. The decoder takes all lifts in $V$ of the indicated lines. Their number is at most $2q\mu e^{O(P)}\le |T|e^{O(P)}$. This gives the second alternative, completing the proof.
