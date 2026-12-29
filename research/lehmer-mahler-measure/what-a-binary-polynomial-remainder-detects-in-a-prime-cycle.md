# What a binary polynomial remainder detects in a prime cycle

Let $`B`$ be a uniform binary word of length $`N`$. Its ordinary sum is $`Y=\sum_{i=0}^{N-1}B_i x^i`$ at a nonzero multiplier in a field, including $`\mathbb F_p`$. Write $`s_N`$ for the number of values of $`Y`$. Regard the same word as a polynomial over $`\mathbb F_2`$. A second observation gives its remainder modulo a monic binary irreducible $`Q`$ of degree $`m=N-k`$. There are exactly $`2^k`$ words with each remainder. Appending a bit at the low end transforms the remainder by $`v\mapsto Tv+b\bmod Q`$, so the same test applies throughout the list.

If $`\log_2 s_N=o(N)`$, every remainder class for almost every irreducible of degree $`N-k`$ contains an ordinary sum with many representations whose pairwise differences have the following properties. Their supports differ in roughly half of their positions from zero and from each other when differences are taken from a common representative. Every such support is minimal among the nonzero words with zero remainder. The finite estimates below give both the number of representations and their separation. In the other direction the same random remainder recovers a typical word from its ordinary sum with a sharp threshold determined by the information in that sum. The hash is the classical polynomial fingerprint. [Rabin, *Fingerprinting by random polynomials*](https://www.cs.cmu.edu/~15-749/READINGS/optional/rabin1981.pdf)

## What every remainder class forces

The kernel $`V_Q`$ consists of the binary coefficient strings of $`QU`$ with $`\deg U\lt k`$. All additions of words in this space use characteristic two. A difference of two ordinary sums uses integer signs on their differing positions. In **each** coset of $`V_Q`$, one ordinary sum has at least $`\lceil 2^k/s_N\rceil`$ representatives, by pigeonholing. Relative to any one of these representatives, the others give distinct nonzero support strings in $`V_Q`$. Their signs are consistent across the entire family since the reference word is fixed.

For $`2\le m\lt N`$, choose $`Q`$ uniformly among the monic irreducibles of degree $`m`$. There are at least $`2^{m-1}/m`$ choices. Indeed the elements of exact degree $`m`$ in $`\mathbb F_{2^m}`$ occur in orbits of size $`m`$. At most $`\sum_{j=1}^{\lfloor m/2\rfloor}2^j\le 2^{m-1}`$ elements are in proper subfields for $`m\ge3`$, and $`m=2`$ follows directly. Every nonzero binary polynomial of degree below $`N`$ has at most $`\lfloor(N-1)/m\rfloor`$ distinct factors of degree $`m`$. Thus any fixed family of $`L`$ nonzero strings meets $`V_Q`$ with probability at most $`2NL/2^m`$.

In particular for $`0<a<1/2`$ the probability that some nonzero word of $`V_Q`$ has weight outside $`[(1/2-a)N,(1/2+a)N]`$ is at most
```math
                        4N\,2^k\exp(-2a^2N).
```
This follows from the two binomial tails for a fair word. More precisely, except with probability at most $`4N^3\,2^k e^{-u}`$, every nonzero word of $`V_Q`$ obeys, in every interval $`J`$ of positions,
```math
                 \left|\#\{i\in J:B_i=1\}-|J|/2\right|
                        \le\sqrt{|J|u/2}.
```
Here the bits in the display belong to the tested kernel word. Use the same tail on each interval and sum over the at most $`N^2`$ intervals. In particular every discovered relation has a shortest containing interval of length at least $`N-4u`$, since its leading and trailing zero runs each have length at most $`2u`$.

Take $`k=o(N)`$ with $`k-\log_2 s_N\to\infty`$, and $`u=k\ln2+5\ln N`$. With probability tending to one, all nonzero words of $`V_Q`$ have weight $`N/2+o(N)`$. Each is support-minimal in this kernel. Indeed a nonzero word strictly contained in another would split the latter into two disjoint nonzero words, each heavier than $`N/3`$ while their union is lighter than $`2N/3`$. The witnesses from a common representative above therefore give at least $`\lceil 2^k/s_N\rceil-1`$ signed returns, each with a different support and with the stated local counts. Two different supports differ by another nonzero kernel word, giving the same interval bounds for their Hamming distance. A proper subsupport cannot give a return satisfying this binary remainder check, irrespective of how its signs are chosen. The distinction from minimality at the original multiplier matters. Any set of more than $`\log_2 s_N`$ positions already contains an ordinary signed return by pigeonholing.

A positive rate is also possible. If $`k/N\to\kappa<1-h_2(1/3)`$, where $`h_2(t)=-t\log_2t-(1-t)\log_2(1-t)`$, all nonzero kernel words are strictly between $`N/3`$ and $`2N/3`$ in weight with probability tending to one. The number of strings in the excluded tails is at most $`2^{1+Nh_2(1/3)}`$. Thus for slow growth and any fixed $`0<\kappa<1-h_2(1/3)`$ a single ordinary value in **each** remainder class gives at least $`2^{\kappa N-o(N)}`$ mutually separated representatives. If desired one can require all their Hamming weights to agree by also recording the weight, at the cost of a factor $`N+1`$ in the number of representatives.

## How much of the original word the sum recovers

Write $`\mu_N`$ for the law of $`Y`$ and $`I_N=-\log_2\mu_N(Y)`$. For every $`a>0`$ the probability over $`Q,B`$ that the sum and remainder admit another word satisfies
```math
          \Pr(\text{ambiguous})\le\Pr(I_N\lt k+a)+2N\,2^{-a}.
```
Indeed, conditional on the actual word, at most $`2^N\mu_N(Y)-1`$ nonzero differences can cause ambiguity. The factor-count bound above gives the result on $`I_N\ge k+a`$. Conversely, for **any** fixed polynomial $`Q`$ and any rule receiving both observations, the probability of recovering the actual word is at most
```math
                      \Pr(I_N>k-a)+2^{-a}.
```
There are at most $`2^{k-a}`$ values with $`I_N\le k-a`$, and the decoder can recover at most $`2^m`$ words per value. The converse holds for any auxiliary label taking at most $`2^m`$ values. At all widths the simpler bound $`s_N/2^k`$ follows by counting all output pairs.

For a fixed algebraic source, $`I_N/N`$ tends almost surely to its binary Shannon entropy rate $`h`$ in bits. To see this, on the infinite fair word the information of a concatenation is at most the sum of the informations of its two blocks. Indeed the product of their probabilities contributes to the probability of the given total. The variables are bounded between zero and their block lengths. Kingman's theorem on the ergodic Bernoulli shift identifies the limit with $`\inf_N\mathbb E[I_N]/N`$. The bounds above show that at every fixed rate $`k/N\to r\lt h`$ the ambiguous fraction tends to zero in probability over $`Q`$. At $`r>h`$ even the optimal success probability tends to zero, uniformly in the choice of $`Q`$. [Kingman's subadditive ergodic theorem](https://galton.uchicago.edu/~lalley/Courses/Graz/Kingman.pdf)

For the finite-prime formulation one can avoid taking any fixed-source limit. If $`d_N`$ ordinary positions have all subset sums distinct, then $`I_N\ge d_N`$ pointwise by conditioning on all other positions. Bedert's bound $`s_N\le (4N/d_N)^{2d_N}`$ uses $`d_N`$ maximal. Hence a uniform positive exponent for $`s_N`$ yields a uniform positive rate $`k/N`$ at which the sum and a typical remainder jointly recover a fair word with probability tending to one. Conversely any fixed positive lower bound on the recovery probability at positive rate implies $`s_N\ge c2^k`$. This gives equivalent finite tests for every sufficiently large $`N`$, all primes $`p>N^{N-1}`$, and all marks of order greater than $`2N^2`$. The uniform positive rate for these marks remains open. [Bedert, Corollary 1](https://doi.org/10.1007/s00493-023-00069-w)
