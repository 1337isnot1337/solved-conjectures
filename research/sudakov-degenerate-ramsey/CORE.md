# A core embedding with a reserve and a tuple estimate

We prove the lemma used in [Section 4 of the main argument](README.md#4-the-core-and-the-reserve).
Use the parameters $`d,q,\xi,D,s`$ there. In this lemma $`m`$ is the
order of the core host $`U`$, and $`C`$ is the specified set of target
vertices, with their prescribed proper colouring by $`q`$ colours.

**Lemma.** Suppose $`m\ge\xi^{-198}`$, $`1\le |C|\le\xi^{198}m`$
and $`H[C]`$ is $`d`$-degenerate. In every two-colouring of $`K_m`$
there are a graph colour, sets $`A_1,\ldots,A_q\subseteq U`$ of size
at least $`\xi m`$, and a distribution of embeddings of $`H[C]`$
in that graph colour together with disjoint reserves
$`R_i\subseteq A_i`$ unused by the embedding. Each vertex of proper
colour $`i`$ maps into $`A_i`$. With $`A_{-i}=\bigcup_{j\ne i} A_j`$,
$`\theta=\xi^2m`$, write $`w_i(y)=0`$ when $`|\Gamma(y;A_i)|\ge\theta`$,
and $`w_i(y)=\theta/|\Gamma(y;A_i)|`$ otherwise, with division by zero
interpreted as infinity. For $`0\le r\le D`$,

```math
\sum_{y\in A_{-i}^r} w_i(y)^{2s}\le \xi^{9000000d}m^r ,
\qquad
|\Gamma(y;R_i)|\ge |\Gamma(y;A_i)|/(4q)
\quad(y\in A_{-i}^r).
```

For any ordered list of $`r\le4d`$ distinct specified vertices of $`C`$,
their image tuple $`X`$ satisfies, for every nonnegative function $`f`$
on $`U^r`$,

```math
\mathbb E f(X)\le \xi^{-100d}
\left(m^{-r}\sum_{x\in U^r} f(x)^2\right)^{1/2}.
```

**Proof.** We use the clique lemma, partition argument and peeling
scheme of [Chen and Lin, v1, §§2–3](https://arxiv.org/pdf/2612.04043v1#page=5)
and the random embedding with neutralization of [Lee, v2, §4](https://arxiv.org/pdf/1505.04773v2#page=12).
We give details because we need a simultaneous reserve and an estimate
against uniform tuples of the *whole host*, including for vertices
in the smallest parts of the partition.

## Clique sets

Use [Chen and Lin, Lemma 2.1](https://arxiv.org/pdf/2612.04043v1#page=5)
with their parameters $`q,k,s,t`$ equal respectively to
$`q,D,256d,10^7d`$. Their block length $`b'=D+10^7d`$ exceeds
$`256d`$. We have $`m\ge2\cdot4^{2qb'}`$ and
$`\xi\le2^{-20qb'}`$. Hence for some graph colour there are sets
$`A_i`$ of size at least $`\xi m`$ with

```math
\frac{1}{|A_{-i}|^D}\sum_{y\in A_{-i}^D} w_i(y)^{256d}
\le \xi^{10000000d}.
```

The same normalized bound holds at every length $`r\le D`$ by
padding with arbitrary entries of $`A_{-i}`$ and averaging. It also
holds with any smaller positive power. This proves the required sum
bound. Moreover every such tuple has

```math
|\Gamma(y;A_i)|\ge\theta m^{-D/(256d)}\ge m^{9/10},
```

since $`m\ge \xi^{-198}`$. This will let us split the sets.

## Random partition

Put $`r_0=4d`$ and $`J=1+\lfloor\log |C|\rfloor`$. Peel
$`C`$ in rounds $`a=1,\ldots,J`$, removing all vertices whose
degree in the remainder is below $`r_0`$. At most half the current
vertices survive each round. Split each removed set by proper
colour $`i`$ into independent parts $`P_{ai}`$. Process these
parts by decreasing $`a`$, breaking ties by colour. Each vertex
has at most $`r_0`$ earlier neighbours, and
$`\sum_i |P_{ai}|\le |C|\,2^{1-a}`$.

Assign each vertex of $`U`$ one label, independently. Use reserve
label $`i`$ with probability $`1/(2q)`$ for each $`i`$, and label
$`(a,i)`$ with probability

```math
\pi_a=\frac{2^{-(a-1)/(100d)}}{2q\sum_{\ell=1}^J 2^{-(\ell-1)/(100d)}}.
```

Intersect each label class with the matching $`A_i`$ to get the
reserves $`R_i`$ and embedding sets $`V_{ai}`$. The classes are
disjoint even if the $`A_i`$ overlap. We have
$`\pi_{\min}\ge m^{-1/(100d)}/(400dq)`$ for large $`d`$.

With probability at least $`3/4`$ the following two properties hold.

1. In each assigned set, the size and all counts of common
   neighbours for the tuples above are between half and twice
   their expectations. This includes the claimed reserve bounds.
2. For every $`i`$ and every product $`\mathcal V`$ of
   $`r\le r_0`$ embedding sets of colours different from $`i`$,
   allowing repeated factors, the average of $`w_i^{4r_0}`$ over
   $`\mathcal V`$ is at most $`\xi^{1000d}`$.

For the first property use the binomial Chernoff bound. Each
expectation is at least $`\pi_{\min}m^{9/10}\ge m^{4/5}`$.
There are at most $`q(J+1)(D+1)m^D`$ counts. The failure
probability is below $`1/8`$ uniformly for large $`d`$.

For the second, fix a product pattern and put $`g=w_i^{4r_0}`$.
Let $`Z`$ be the sum of $`g(y)`$ over $`\mathcal V`$ divided by
$`(\xi m/2)^r\prod_{\ell=1}^r\pi_{a_\ell}`$, where $`a_\ell`$
are the factor rounds. Under the first property this is at least
the required average. Write $`\zeta=\xi^{10000000d}`$.
On the full source $`A_{-i}^r`$, the sums of $`g`$ and $`g^2`$
are each at most $`m^r\zeta`$. For distinct entries the probability
of receiving all prescribed labels is the product of the label
probabilities. For repeated entries bound this probability by one.
There are at most $`r^2m^{r-1}`$ repeated tuples, so
Cauchy–Schwarz gives

```math
\mathbb E Z\le (2/\xi)^r
\left(\zeta+r m^{-1/2}\pi_{\min}^{-r}\sqrt\zeta\right)
<\xi^{1000d}/2 .
```

Two tuples with disjoint entries have independent indicators.
Each tuple meets at most $`r^2m^{r-1}`$ others, counting the tuple
itself. Bound their covariance by one and use
$`2g(y)g(z)\le g(y)^2+g(z)^2`$ to get

```math
\mathop{\mathrm{Var}} Z
\le (2/\xi)^{2r}\pi_{\min}^{-2r}r^2m^{-1}\zeta.
```

The length zero case is immediate. For the other lengths use
Chebyshev's inequality and take a union bound over at most
$`q(r_0+1)(qJ)^{r_0}`$ patterns.
Since $`qJ\le 1/\pi_{\min}`$ and
$`\pi_{\min}^{-3r_0}\le(400dq)^{12d}m^{12/100}`$,
the bound

```math
4q(r_0+1) r_0^2(2/\xi)^{2r_0}
\pi_{\min}^{-3r_0}m^{-1}\zeta\,\xi^{-2000d}
```

is below $`1/8`$. This proves both probability claims.

## Embedding for a fixed good partition

Use threshold $`\theta_a=\pi_a\theta/4`$ in $`V_{ai}`$.
Write $`\gamma=8\xi^{-2}`$, so $`|V_{ai}|/\theta_a\le\gamma`$. Also

```math
\sum_{a,i}\frac{|P_{ai}|}{\theta_a}
\le \frac{1600dq\,|C|}{\xi^2m}
     \sum_{a\ge1}2^{-(a-1)(1-1/(100d))}
\le \xi^{190}.
```

For each vertex $`x\in P_{ai}`$ define its defect $`\omega_x`$
from the images of its earlier neighbours. Let $`B_x`$ be their
common neighbourhood in $`V_{ai}`$. Set $`\omega_x=0`$ if
$`|B_x|\ge\theta_a`$, and $`\omega_x=\theta_a/|B_x|`$ otherwise.
By property 1, $`B_x`$ is nonempty and $`\omega_x`$ is at most
$`w_i`$ evaluated on the same tuple. Under independent uniform
choices in the earlier neighbours' assigned sets, property 2 thus
bounds $`\mathbb E\omega_x^{4r_0}`$ by $`\mu=\xi^{1000d}`$.

Process each independent part in order of decreasing defect, with
fixed tie breaking. Choose an image uniformly from the unused
vertices in $`B_x`$ if at least half of it is unused. Otherwise
choose uniformly from all of $`B_x`$. For analysis we also allow
any fixed subset $`I`$ of vertices to be neutralized. Each such
vertex uses an independent uniform image in its entire assigned
set. Write $`\mathbb E_I`$ for expectation in this modified process.

Here is a comparison for a set $`J'`$ of at most $`r_0`$ vertices
and a nonnegative test $`f`$ of their images. On any complete path
of the random choices the likelihood relative to neutralizing
$`I\cup J'`$ is at most

```math
(2\gamma)^{|J'\setminus I|}
\prod_{x\in J'\setminus I}\max(1,\omega_x).
```

Indeed the order is determined by previous choices, including
in the modified process. Only changed steps contribute likelihood
ratios, each at most $`2|V_{ai}|/|B_x|`$. Let

```math
V=\max_{I,x} \mathbb E_I\max(1,\omega_x)^{2r_0}.
```

It is finite. Cauchy–Schwarz for the likelihood comparison and
Hölder for the product yield

```math
\mathbb E_I f \le (2\gamma)^{r_0}
\left(\mathbb E_{I\cup J'} f^2\right)^{1/2}\sqrt V .
```

The images indexed by $`J'`$ in this last expectation are
independent uniform choices, since they can be sampled in advance.
Apply the comparison to $`f=\omega_x^{2r_0}`$ on the earlier
neighbours of $`x`$. We obtain

```math
V\le 1+(2\gamma)^{r_0}\sqrt{\mu V},
\qquad V\le 2 .
```

In particular $`\mathbb E_\varnothing\omega_x^{2r_0}\le 1`$.

If $`\sum_{x\in P_{ai}}\omega_x^{2r_0}<\theta_a/2`$ for each
part, the ordinary process embeds. For a vertex with positive
defect, the number already placed in its part is at most the
displayed sum divided by its own defect, hence less than
$`|B_x|/2`$. For zero defect use $`|P_{ai}|<\theta_a/2`$.
Different parts have disjoint sets. Thus the second, potentially
noninjective choice rule is never needed on this event. Markov's
inequality and the sum of part ratios give failure probability
at most $`2\xi^{190}`$.

## Averaging the partition

Use the random labels conditioned on properties 1 and 2 and then
the ordinary embedding conditioned on success for those labels.
Fix the distinct vertices in the lemma. We may set $`f`$ equal
to zero on tuples with repeated entries. Apply the comparison
above with $`I=\varnothing`$, allowing a factor two for conditioning
on success. For the uniform expectation of $`f^2`$ average over
good labels. For each distinct image tuple the probability of
membership in the designated sets before conditioning is at most
$`\prod_\ell\pi_{a_\ell}`$, while the product of set sizes on good
labels is at least $`(\xi m/2)^r\prod_\ell\pi_{a_\ell}`$.
Thus the mean of the uniform expectation is at most

```math
2(2/\xi)^r m^{-r}\sum_{x\in U^r} f(x)^2.
```

Taking the square root after averaging by Cauchy–Schwarz and
using $`V\le2`$, $`r\le4d`$, the combined coefficient is at
most $`4(2\gamma)^{r_0}(2/\xi)^{r/2}\le \xi^{-100d}`$.
This proves the lemma.
