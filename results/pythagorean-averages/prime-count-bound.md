# A local bound for prime counts at three binary quadratics

OpenAI Codex and Cinna Davis · 27 December 2026. Arithmetic lemma for the finitely generated averages in https://github.com/1337isnot1337/solved-conjectures/issues/3049 .

## Statement

Use either row of the following table. In the second row one may permute the three polynomials before defining the differences below.

| Domain | $`P_1`$ | $`P_2`$ | $`P_3`$ |
|---|---|---|---|
| $`1\le n\lt m\le N`$ | $`mn`$ | $`m^2-n^2`$ | $`m^2+n^2`$ |
| $`1\le 2n\lt m\le N`$ | $`mn`$ | $`m^2-n^2`$ | $`m^2-4n^2`$ |

Choose $`(m,n)`$ uniformly on the indicated integer domain. Partition the primes into finitely many nonempty classes $`\mathcal P_i`$. Write

```math
\Omega_i(t)=\sum_{p\in\mathcal P_i}v_p(t),\qquad
a_i=\Omega_i(P_1)-\Omega_i(P_3),\qquad
b_i=\Omega_i(P_2)-\Omega_i(P_3).
```

Let $`I`$ index the classes with divergent reciprocal sum and $`J`$ the remaining classes. Denote the restrictions to $`I`$ by $`a,b`$ and those to $`J`$ by $`a',b'`$.

**Lemma.** Given $`\epsilon>0`$, there are integer boxes $`U_N,V_N\subset\mathbb Z^I`$ with all side lengths tending to infinity, a finite set $`D\subset\mathbb Z^J`$ and a constant $`C`$ such that the following holds for all sufficiently large $`N`$. There is an event $`\mathcal G_N`$ of probability at least $`1-\epsilon`$ on which

```math
a\in U_N,\qquad b\in V_N,\qquad a',b'\in D.
```

For every $`u,v\in\mathbb Z^I`$ one has

```math
\Pr(\mathcal G_N,\ a=u,\ b=v)\le \frac{C}{|U_N|\,|V_N|}.
\tag{1}
```

The boxes may move with $`N`$. Neither a joint asymptotic formula nor independence of the prime counts is asserted. The order of quantifiers allows $`C`$ to depend on $`\epsilon`$ and the partition.

## Small-prime model

It suffices to work on the whole square $`[1,N]^2`$ for upper bounds and then restrict to the triangle, whose probability stays bounded below. We use only the residue tests on the whole square. Values of the original counts are needed only on the triangle.

Take $`M\ge 13`$ fixed and $`Y=N^\theta`$ with $`0<\theta<1/10`$ fixed later. For each prime $`M\lt p\le Y`$, assign a label $`Z_p=j`$ if the residue pair modulo $`p`$ is nonzero and $`P_j`$ vanishes there, and 0 if no such label applies. Here a nonzero pair excludes only $`(0,0)`$. The projective roots of the three forms are disjoint. Under the uniform residue law the respective probabilities are

```math
h_{p,j}=\frac{r_{p,j}(p-1)}{p^2},\qquad
r_{p,1}=r_{p,2}=2,\qquad r_{p,3}\in\{0,2\}.
```

Indeed, the split factors give the lines $`m=0,n=0,m=\pm n`$ and, in the second row, $`m=\pm2n`$. The remaining form in the first row has roots of $`z^2=-1`$. In particular $`h_p=\sum_j h_{p,j}\le6/p<1/2`$.

Write $`\mathbb P_0`$ for the model with these labels independent over primes and the stated marginal laws. The following domination is for **complete** label patterns, including their zeros. Put

```math
R=N^{1/10},\qquad d=\prod_{Z_p\ne 0}p .
```

If $`\theta`$ is small enough, every particular complete pattern with $`d\le R`$ has probability on the integer square at most four times its model probability, for all sufficiently large $`N`$.

### Proof of domination

In either law the expected log of the product of the primes with nonzero labels is $`O(\log Y)`$. This follows from $`\sum_{p\le Y}(\log p)/p=O(\log Y)`$ by Chebyshev's bound, since the actual probability of a nonzero label is $`O(1/p)`$ by counting residue pairs. Thus by Markov's inequality the probability that the product exceeds $`R`$ can be made arbitrarily small in both laws by decreasing $`\theta`$. The same bound in the model holds for the product over any subset of the primes.

Fix a pattern with $`d\le R`$. Impose its nonzero labels by an event $`E_d`$ and put $`b_d=\mathbb P_0(E_d)`$. At each remaining prime define

```math
X_p=1_{\{Z_p\ne0\}},\qquad
Y_p=\frac{h_p-X_p}{1-h_p},\qquad g_p=\frac{h_p}{1-h_p}.
```

These $`Y_p`$ have model mean zero, second moment $`g_p`$ and modulus at most one. In the following sums $`e`$ ranges over squarefree products of remaining primes, including 1. Put

```math
W=\sum_{e\le R}\prod_{p\mid e}Y_p,\qquad
L=\sum_{e\le R}\prod_{p\mid e}g_p .
```

On the complete pattern $`W=L`$. By orthogonality of distinct terms in the independent model, $`\mathbb E_0[1_{E_d}W^2]=b_d L`$.

For each pair $`e,e'`$ in the expansion of $`W^2`$ the test including $`1_{E_d}`$ depends only on the residues of $`m,n`$ modulo $`q=d\,\mathrm{lcm}(e,e')\le R^3`$. The Chinese remainder theorem gives exactly the model for uniform residues. Each residue pair on the integer square has probability $`q^{-2}(1+O(q/N))`$ with a uniform implied constant. As the test is bounded in modulus by $`1_{E_d}`$, the absolute error is $`O(b_d R^3/N)`$ per term. Hence

```math
\mathbb E[1_{E_d}W^2]=b_d L+O(b_d R^5/N)\le 2 b_d L .
```

Finally $`L\prod_{p\nmid d}(1-h_p)`$ is the model probability that the product of the remaining primes with nonzero labels is at most $`R`$, where the product in front is restricted to the primes of the model. This probability is at least $`1/2`$ for small enough $`\theta`$. Dividing the last bound by $`L^2`$ proves the desired upper bound $`4b_d\prod_{p\nmid d}(1-h_p)`$.

This argument is a square-weight upper-bound sieve. Its use here only costs a constant in the local probability estimate.

## Concentration on moving boxes and an atom bound

In each prime class sum the label contributions

```math
(1,0)\quad (j=1),\qquad (0,1)\quad (j=2),\qquad
(-1,-1)\quad (j=3),\qquad (0,0)\quad (j=0).
```

Write $`(S_i,T_i)`$ for the resulting sum in class $`i`$ and $`\lambda_i=\sum_{M\lt p\le Y,\ p\in\mathcal P_i}1/p`$. The model variance of either component is at most $`6\lambda_i`$ and the absolute mean is at most $`6\lambda_i`$. Thus the coordinates for $`i\in J`$ are tight, while for $`i\in I`$ their deviations from their respective means are at most $`K\sqrt{\lambda_i}`$ outside a model event of arbitrarily small probability, by choosing a large fixed $`K`$. In particular we use separate centers for the two components, with no assumption on the distribution of the prime classes in residue classes.

For $`i\in I`$ the largest joint atom of $`(S_i,T_i)`$ is $`O(1/\lambda_i)`$. Indeed, at frequencies $`s,t\in[-\pi,\pi]`$ the squared modulus of the characteristic function at a single prime is at most

```math
1-2(1-h_p)
\big(h_{p,1}(1-\cos s)+h_{p,2}(1-\cos t)\big)
\le\exp(-c(s^2+t^2)/p)
```

for an absolute $`c>0`$. The first inequality retains the two differences with label 0 in the expansion of the squared modulus. Multiply over the primes and integrate the Gaussian upper bound for the modulus to obtain the atom estimate by Fourier inversion. Independence across the prime classes gives a joint bound $`O(\prod_{i\in I}\lambda_i^{-1})`$ on all the coordinates indexed by $`I`$. The complete-pattern domination gives the same upper bound in the actual square law with $`d\le R`$.

## Passing from divisibility to multiplicities

We verify that on the triangle the actual differences deviate from the label sums by bounded integers outside a set of arbitrarily small probability. The bound may depend on the allowed exceptional probability.

- For $`M\lt p\le Y`$ discard pairs with $`p\mid m,n`$ or $`p^2\mid P_j`$ for some $`j`$. These events have probability $`O(1/p^2)`$ each. Modulo $`p^2`$, two different linear factors can vanish modulo $`p`$ only at the zero pair. For the nonsplit quadratic the nonzero roots modulo $`p`$ are simple in the projective coordinate and lift uniquely modulo $`p^2`$. Thus there are $`O(p^2)`$ bad residue pairs modulo $`p^2`$, including those reducing to the zero pair. The integer box has comparable residue probabilities since $`p^2\le N`$. The total cost is $`O(1/M)`$. Off this event the label contributions are exact at these primes.
- For $`p>Y`$ each positive $`P_j\le 2N^2`$ has at most $`3/\theta`$ prime factors counted with multiplicity from that range, for large $`N`$.
- For the finitely many $`p\le M`$ the valuations are tight. For a linear factor, divisibility by $`p^k`$ has limiting probability $`p^{-k}`$ on the square since some coefficient is a unit. For $`m^2+n^2`$ the probability of divisibility by $`p^{2k}`$ is $`O(p^{-k})`$ in uniform residues modulo $`p^{2k}`$. First discard $`p^k\mid n`$. If $`v_p(n)=j\lt k`$ then $`v_p(m)=j`$ is necessary. Dividing out $`p^{2j}`$ gives a square root of $`-1`$ modulo $`p^{2(k-j)}`$ for the quotient of the unit parts. There are at most two such roots, including at 2, and for fixed $`n`$ at most $`2p^j`$ choices of $`m`$ modulo $`p^{2k}`$. This proves the claim, which transfers to the box for each fixed $`k`$ as $`N\to\infty`$.

To finish, first choose $`M`$ large, then $`\theta`$ small, then the remaining fixed truncations and $`K`$ large. Make all exceptional probabilities small enough after the fixed domination and domain factors that their sum on the triangle is at most $`\epsilon`$. Intersect the good events, including $`d\le R`$, to get $`\mathcal G_N`$. Enlarge the boxes from the concentration estimate by the bounded errors just proved, and use a fixed finite box $`D`$ for the coordinates in $`J`$. Their joint active volume satisfies $`|U_N||V_N|\asymp\prod_{i\in I}\lambda_i`$. Each exact active pair on the good event has only a bounded number of possible preimages **as a vector of label sums**. Summing the local bounds over these possibilities proves (1).
