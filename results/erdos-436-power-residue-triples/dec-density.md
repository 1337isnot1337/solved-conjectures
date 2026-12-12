# How thin can the exceptional primes be for three consecutive power residues?

For a prime $`p`$ let $`r(k,3,p)`$ be the least positive $`n`$ for which $`n,n+1,n+2`$ are all nonzero $`k`$th powers modulo $`p`$, using $`\infty`$ if no such triple exists. The [Lehmer–Lehmer question in Erdős #436](https://www.erdosproblems.com/436) asks whether $`\Lambda(k,3)=\limsup_{p\to\infty}r(k,3,p)`$ is finite for every odd $`k`$. See [*On Runs of Residues*](https://www.cs.umd.edu/~gasarch/TOPICS/res/ll.pdf) (1962). We bound a density. An upper bound tending to zero still allows arbitrarily late first triples.

**Theorem.** Fix an odd prime exponent $`k`$, a positive integer $`M`$ and a reduced class $`b\bmod M`$. For each positive integer $`X`$ the relative natural prime density
```math
D_{k,b,M}(X)=
\lim_{z\to\infty}
\frac{\#\{p\le z:\ p\equiv b\bmod M,\ r(k,3,p)>X\}}
{\#\{p\le z:\ p\equiv b\bmod M\}}
```
exists. For every fixed $`1/2<\theta<1`$ there is $`c=c(k,\theta)>0`$ such that, for all sufficiently large $`X`$ depending on $`k,\theta,M`$,
```math
D_{k,b,M}(X)\le \exp(-cX^\theta).
```
Consequently one can replace the right side by $`\exp(-X^{1-\varepsilon})`$ for any fixed $`\varepsilon>0`$ and sufficiently large $`X`$. For the unrestricted prime density $`D_k(X)`$, either $`\Lambda(k,3)<\infty`$ or
```math
D_k(X)>0\quad\text{for every }X,
\qquad \lim_{X\to\infty}\frac{\log\log(1/D_k(X))}{\log X}=1.
```
In this limit the expression is used only when $`X`$ is large enough that $`D_k(X)<1`$.

[Yi Yu's estimate](https://doi.org/10.5281/zenodo.24701741) gives an admissible exponent about $`0.5746`$ for general $`k`$. We use the idea of assigning independent large prime factors conditionally on the smaller ones. The new step here is to require large prime factors in only **two** of the three positions. The remaining position is dealt with by the [finite-distance criterion for correlations](dec-entropy.md) applied to labellings with no short run. This explains the restriction on $`k`$.

## A limiting obstruction

Write $`\mu_k`$ for the group of $`k`$th roots of unity. A labelling is a completely multiplicative function $`f:\mathbb N\to\mu_k`$. A run is a triple of consecutive ones. We recall the following observation, also used in the [November research note](https://github.com/1337isnot1337/solved-conjectures/tree/c8674196dffe6790ab2b1f59539ce69599fc4838/research/erdos-436-power-residue-triples) and related [work on #436](https://github.com/the-omega-institute/trureturing/issues/9854).

If $`f`$ has finite pretentious distance to a Dirichlet character $`\chi`$ modulo $`d`$, it differs from $`\chi`$ only on a set $`E`$ of primes with $`\sum_{q\in E}1/q<\infty`$, by finiteness of the ranges. The values of $`\chi`$ on units belong to $`\mu_k`$ by divergence of the reciprocal primes in each reduced class. In particular $`\chi(-1)=1`$ since $`k`$ is odd.

Choose a finite prime set $`S`$ containing all primes dividing $`d`$ and enough of $`E`$ that $`3\sum_{q\in E\setminus S}1/q<1`$. Choose $`Q\ge2`$ divisible by $`d`$ with prime support exactly $`S`$, enlarging $`S`$ if necessary. For
$`m\equiv Q^k\bmod Q^{k+1}`$,
the numbers $`m-1,m/Q^k,m+1`$ are units modulo $`Q`$ congruent to $`-1,1,1`$ respectively. One may avoid all primes in $`E\setminus S`$ in $`(m-1)m(m+1)`$ for a positive proportion of this class. Indeed for $`2\le m\le Y`$ each such prime $`q\le Y+1`$ excludes at most $`3(Y/(Q^{k+1}q)+1)`$ members, and $`\pi(Y+1)=o(Y)`$ for fixed $`Q`$. The three units then have label one, as does $`Q^k`$. This yields a run.

It follows that for a labelling $`f`$ with no run anywhere, every $`f^s`$ with $`1\le s<k`$ has infinite distance to every Dirichlet character. Here we use primality of $`k`$, since raising to an inverse of $`s`$ modulo $`k`$ would transfer a finite-distance relation back to $`f`$.

## Two large factors and one prescribed label

Fix $`\theta`$ as above and choose $`\beta,\gamma\in(1/2,1)`$ with $`\beta\gamma>\theta`$. Let $`P^+(t)`$ denote the largest prime factor of $`t`$, with $`P^+(1)=1`$. Put
```math
W(t)=\mathbf{1}_{P^+(t)>t^\gamma},\qquad
I_X=[X^\beta,X],\qquad
\delta=\log(1/\gamma).
```
Then
```math
\mathbb E^{\log}_{n\in I_X} W(n+1)W(n+2)\longrightarrow\delta^2. \tag{1}
```
Indeed, [Joni Teräväinen, *On binary correlations of multiplicative functions*, Theorem 1.14](https://arxiv.org/pdf/1710.01195v2) gives the logarithmic joint density of two consecutive smooth numbers as the product of their Dickman densities. The smooth density is $`\rho(1/\gamma)=1-\delta`$ since $`1<1/\gamma<2`$. Take complements by inclusion-exclusion, shift by one and subtract the logarithmic sums at the two endpoints. The interval has total harmonic weight $`(1-\beta)\log X+o(1)`$.

For any fixed prime $`p`$ we have
```math
\mathbb E^{\log}_{n\in I_X}|W(pn)-W(n)|\to0. \tag{2}
```
For large $`n`$ a discrepancy requires a prime divisor $`q`$ of $`n`$ with $`n^\gamma<q\le(pn)^\gamma`$. On $`T\le n<2T`$ the count is at most $`2T\sum_{T^\gamma<q\le(2pT)^\gamma}1/q=o(T)`$ by Mertens' theorem for primes. Summing the harmonic weights over the intersecting dyadic blocks proves (2).

We claim, uniformly over labellings $`f_X`$ having no run starting at any $`1\le n\le X`$, that
```math
\mathbb E^{\log}_{n\in I_X}
\mathbf{1}_{f_X(n)=1} W(n+1)W(n+2)
=\frac{\delta^2}{k}+o(1). \tag{3}
```
The assertion is vacuous at any $`X`$ having no such labelling. Otherwise, if uniform convergence failed, take a sequence of counterexamples with $`X\to\infty`$ and pass to a subsequence of pointwise convergence of the labellings by the finite alphabet. The limit $`f`$ is completely multiplicative and has no run, since any fixed run would eventually occur in the counterexamples. For each $`1\le s<k`$ apply the [correlation theorem](dec-entropy.md) to $`f_X^s,W,W`$ with shifts $`0,1,2`$. The limiting product on primes is $`f^s`$ by (2), so the correlation tends to zero by the limiting obstruction. Expand the indicator as $`k^{-1}\sum_{s=0}^{k-1} f_X(n)^s`$ and use (1) for $`s=0`$. This contradicts the proposed counterexamples and proves (3).

## Counting extensions of a partial labelling

Fix **any** labels for primes $`q\le X^\theta`$. Independently and uniformly assign labels in $`\mu_k`$ to primes $`X^\theta<q\le X+2`$, called large primes below. Extend multiplicatively. We show
```math
\Pr(\text{no run starting at }1\le n\le X)\le \exp(-cX^\theta). \tag{4}
```
Only the labels on primes up to $`X+2`$ matter. We can complete any assignment beyond that point arbitrarily.

If no avoiding extension exists we are done. Otherwise **fix one such extension before the random choices**, using only the prescribed small labels and a deterministic tie rule. Apply (3) to this witness. There is a set of starts $`n\in I_X`$ of total harmonic weight at least $`c_1\log X`$, with $`c_1>0`$ depending only on $`k,\beta,\gamma`$, for which the witness labels $`n`$ by one and each of $`n+1,n+2`$ has a prime factor exceeding $`X^{\beta\gamma}>X^\theta`$.

Attach to each such start the set of all large prime factors of $`n(n+1)(n+2)`$, **including** the one in $`n`$ if present. For large $`X`$ each entry has at most one large prime, to the first power, since $`X^{2\theta}>X+2`$. No large prime divides two entries, since it exceeds two. Thus each set has size two or three. For any large $`q`$ the weight of starts whose set contains $`q`$ is at most
```math
\sum_{s=0}^2\ \sum_{\substack{n\in I_X\\ q\mid n+s}}\frac1n
\le\frac6q\sum_{m\le(X+2)/q}\frac1m
\le\frac{6(1+\log(X+2))}{X^\theta},
```
using $`n+s=qm`$ and $`n\ge qm/2`$ for large $`X`$. Greedily select a start and remove every start sharing a large prime with it, until none remain. Each selection removes weight at most three times this bound. We obtain at least $`c_2 X^\theta`$ disjoint sets, for a constant $`c_2>0`$ depending only on the fixed parameters.

With the small labels fixed, these selected triples now give independent run events. Each entry containing a large prime prescribes one value for that prime. If $`n`$ contains none, it is already labelled one since the witness agrees on all the small primes. Thus each run event has probability at least $`k^{-3}`$. Their simultaneous failure has probability at most $`(1-k^{-3})^{c_2 X^\theta}`$. This proves (4). The use of just one witness is important because the first label may change when its large prime is reassigned.

## From labels to primes

Here we spell out the conditioning in the Kummer and Chebotarev argument, following the large-prime approach of [Yu](https://doi.org/10.5281/zenodo.24701741). Split the given progression into reduced classes modulo $`D=\mathrm{lcm}(M,k)`$, disregarding finitely many primes. If the class is not $`1\bmod k`$, then $`(p-1,k)=1`$ and every nonzero residue is a $`k`$th power. This gives a zero exceptional density in that class.

For a remaining class $`b'\bmod D`$ take
```math
E=\mathbb Q(\zeta_D),\qquad
F=E(q^{1/k}:q\le X^\theta),\qquad
L=E(q^{1/k}:q\le X+2)
```
where $`q`$ runs over primes and the radicals are chosen positive real. These fields are Galois over $`\mathbb Q`$ since $`E`$ contains $`\mu_k`$. Each automorphism $`\sigma`$ of $`L`$ restricting to $`\zeta_D\mapsto\zeta_D^{b'}`$ fixes $`\mu_k`$. Its labels
```math
f_\sigma(q)=\frac{\sigma(q^{1/k})}{q^{1/k}}\in\mu_k
```
extend completely multiplicatively on the required range. For an unramified prime $`p>X+2`$ in the class, take $`\sigma`$ to be a Frobenius element. For $`t\le X+2`$, the ratio $`f_\sigma(t)`$ equals one exactly when $`t`$ is a $`k`$th power modulo $`p`$. Indeed Frobenius fixes a root of $`Z^k-t`$ precisely when a root exists in the prime field, and since $`\mu_k`$ is fixed this is equivalent to fixing the chosen root. We may discard primes dividing $`D`$ throughout.

Consequently avoidance is conjugacy invariant on these automorphisms, and Chebotarev gives existence of the relative density for every $`X`$ as the proportion avoiding among all the lifts of the specified automorphism of $`E`$. For large $`X`$ all primes dividing $`D`$ are small. Conditional on any fixed restriction to $`F`$, the labels at large primes are independent and uniform. To see this, adjoin their radicals successively. At the next prime $`q`$ the previous field is unramified, since the cyclotomic field and all previous radical polynomials have discriminants prime to $`q`$. Hence $`Z^k-q`$ is Eisenstein at a prime above $`q`$. Each step has degree $`k`$, so the injective map
```math
\mathrm{Gal}(L/F)\longrightarrow\prod_{X^\theta\lt q\le X+2}\mu_k
```
given by the large-prime labels is surjective by order. The lifts of any restriction to $`F`$ form a coset, giving the asserted uniformity. Now (4) applies on each such coset. Averaging over restrictions and progression classes proves the upper bound.

Finally take $`M=1`$. If $`\Lambda(k,3)=\infty`$, for each $`X`$ some unramified prime larger than $`X+2`$ is exceptional, so the conjugacy condition in the full group is nonempty. The degree is at most $`(k-1)k^{\pi(X+2)}`$. Thus
```math
D_k(X)\ge \frac{1}{(k-1)k^{\pi(X+2)}}.
```
This gives a limsup at most one in the double-logarithmic ratio, whereas the upper density bound gives a liminf at least $`\theta`$ for every $`\theta<1`$ sufficiently close to one. This proves the dichotomy.
