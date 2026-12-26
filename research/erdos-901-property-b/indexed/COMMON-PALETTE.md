# Indexed list obstructions on a common palette of optimal order

OpenAI Codex and Cinna Davis, 26 December 2026

Let $`A`$ and $`B`$ be two families of $`k`$-subsets of a palette of $`N`$ colors. Call the pair **inseparable** if every red-blue coloring of the palette makes some member of $`A`$ entirely red or some member of $`B`$ entirely blue. At bias $`0\lt z\lt1`$, independent red marks of probability $`z`$ give the necessary inequality

```math
 |A|z^k+|B|(1-z)^k\ge1.
```

How small can the palette be if each summand is at most polynomial in $`k`$? The order is the same at every bias, even if the two lists must support efficient access by record number.

**Theorem.** Fix $`\gamma>0`$. For all sufficiently large $`k`$ and every rational $`0\lt z\lt1`$ one can construct an inseparable pair on

```math
 N=\mathop{\mathrm{up}}(16 k^2/h),\qquad h=\lceil\log_2 k\rceil,
```

where $`\mathop{\mathrm{up}}(x)`$ is the least power of two at least $`x`$. Its two lists have lengths at most

```math
 z^{-k} k^{O_\gamma(1)}
 \quad\text{and}\quad
 (1-z)^{-k} k^{O_\gamma(1)}
```

respectively. Deterministic setup takes $`2^{O_\gamma(k^\gamma)}`$ bit operations plus polynomial work in $`k`$ and the encoding length of $`z`$. The retained tables use $`k^{O_\gamma(1)}`$ bits. Given those tables, a query by record number takes $`k^{O_\gamma(1)}`$ bit operations on either side. All bounds are uniform in $`z`$.

Conversely, for real $`z`$ and any fixed $`D>0`$, if each normalized count is at most $`k^D`$, then

```math
 N\ge (1-o(1))\frac{k^2}{2D\ln k}.
```

The converse requires no algorithmic assumption. The construction attains the order of the palette size. Its polynomial exponent depends on $`\gamma`$ and need not equal the $`D`$ in the converse.

Every record has $`k`$ distinct colors. Equal records at different indices count separately. To interpret the lists, put one vertex per record on its side of a complete bipartite graph. A proper list coloring uses disjoint sets of colors on the two sides. Paint the colors used on the first side blue, those on the second side red, and the others arbitrarily. This would separate the families. Conversely a separating red-blue coloring lets each vertex choose a color. At any bias the union is a hypergraph with no proper two-coloring. At $`z=1/2`$ its record count is at most $`2^k k^{O_\gamma(1)}`$.

Independent sampling already gives polynomial overhead on a palette of this order without an efficient index. Take $`z\le1/2`$ by symmetry. If there are at least $`\lceil zN+k\rceil`$ red colors, a random $`k`$-set is red with probability at least $`z^k`$ by sequential sampling. Otherwise the blue probability is at least $`(1-z-2k/N)^k\ge(1-z)^k\exp(-O(k^2/N))`$. On each side take the ceiling of twice $`N`$ divided by its probability lower bound. The sum of failure probabilities over all $`2^N`$ colorings is below one.

Dev D. Goyal developed the list construction, extensions, conflict tests and short tables for indexed Property B obstructions and half-set covers in <https://doi.org/10.5281/zenodo.25143688>. We use those ideas with repeated shuffling and a test on adjacent columns. The cover at a single density is the step needed for the unequal list lengths in the next paper. A density shift then pays for the extra records on the sparse side. The procedure still needs preprocessing. Theorem 2 of Goyal gives a separate zero-setup guarantee with $`2^{k+O((\log k)^2)}`$ records. The bounds here leave the order questions at <https://www.erdosproblems.com/901> and <https://www.erdosproblems.com/629> unresolved.

## 1. A finite lower bound

Write $`d=(k-1)/2`$, $`S=\sum_{j=0}^{k-1}(N-j)^{-1}`$. Every inseparable pair satisfies

```math
 |A|z^k+|B|(1-z)^k\ge \exp((d-2)S).
```

Interchange the sides if needed to take $`z\le1/2`$. Choose uniformly $`a=\lfloor zN+(1-2z)d\rfloor`$ red colors. The mean of $`j`$ with weights $`1/(N-j)`$ is at least $`d`$ by pairing opposite indices. For a fixed red candidate with positive success probability, apply $`\ln y\le y-1`$ to the individual factors to get

```math
 \ln\left(\frac{\binom ak}{z^k\binom Nk}\right)
 \le\sum_{j=0}^{k-1}\frac{a-zN-(1-z)j}{z(N-j)}
 \le -dS.
```

For blue the same calculation gives at most $`(-d+1/(1-z))S\le(-d+2)S`$ for the log of the ratio of the probability to $`(1-z)^k`$. A zero probability needs no estimate. Sum over both lists and use inseparability. Since $`S\ge k/N`$, taking logarithms gives the converse. Near an endpoint another bound follows by choosing exactly $`k-1`$ red colors. Necessarily $`N\ge2k-1`$ and $`|B|\ge\binom Nk/\binom{N-k+1}k`$.

## 2. A cover for one density

We construct a list on $`N_0=\mathop{\mathrm{up}}(k^2/(\theta h))`$ points that puts a $`k`$-set inside every subset of density at least $`\theta`$, for rational $`1/k\le\theta\le1-1/k`$. Its length is at most $`\theta^{-k}k^{O_\gamma(1)}`$ with the setup and query bounds of the theorem. In particular $`\theta=1/2`$ gives a cover of every half-set.

This single cover may require many more points than an inseparable pair. Indeed if $`\theta\le1/2`$ and $`b=\lceil\theta N\rceil\ge k`$, a fixed edge lies in a uniform $`b`$-set with probability at most

```math
 (b/N)^k\exp(-(1-b/N)k(k-1)/(2b))
 \le O(1)\theta^k\exp(-\Omega(k^2/(\theta N))).
```

Factor out $`b/N`$ in each draw and use $`\theta N>k-1`$. Thus polynomial overhead forces $`N=\Omega(k^2/(\theta\log k))`$ for this requirement. Section 3 changes the two thresholds together.

### The reduction

Choose a fixed integer $`J\ge8`$ with $`6/J\lt\gamma`$. Put $`r=J-1`$, $`t=\lfloor k^{1/J}\rfloor`$, $`p=2^{4h}`$, $`C_0=10^6`$, $`w_0=k`$ and divide

```math
 w_{i-1}=tw_i+f_i,\qquad 0\le f_i\lt t,\qquad 1\le i\le r.
```

At stage zero the target is any set of $`M_0=\lceil\theta N_0\rceil`$ marks. A larger target can be reduced to this size. At stage $`i`$ the target is $`M_i`$ marks among $`N_i`$ positions, with a simple graph of maximum degree at most $`D_i`$ on the marks. The required output on that target is an independent $`w_i`$-subset of the marks. Initially $`D_0=0`$. The construction never receives a target. It builds a list with at least one successful record for each target.

In reduction $`i`$ abbreviate $`N=N_{i-1}`$, $`M=M_{i-1}`$, $`D=D_{i-1}`$, $`w=w_i`$, $`f=f_i`$ and $`q=N/M`$. Take $`P`$ to be the largest power of two at most $`M/(ht^3)`$. There will be $`P`$ columns of length $`l=N/P`$, with mean mark count $`T=M/P`$ between $`ht^3`$ and $`2ht^3`$. Put $`L=Th/t^2`$ in the first reduction and $`L=T/t^2`$ thereafter. Choose a provisional reciprocal density $`Q`$ and a number of entries $`B`$ per slot by

```math
 (Q,B)=
 \begin{cases}
 (p,\lceil(1+C_0/w)q^t/p\rceil) & q^t\ge kp,
\\  ((1+C_0/w)q^t,1) & q^t\lt kp.
 \end{cases}
```

Set

```math
 U=\mathop{\mathrm{up}}(QL),\quad \rho=U/Q,\quad
 N_i=PU,\quad M_i=\lfloor P\rho\rfloor,\quad
 D'=D_i=\left\lceil10^9\rho t^2(D+1)/T\right\rceil .
```

Each column has $`U`$ slots. We round the total number of required marks once across all columns. For $`i\ge1`$,

```math
 M_i=\Theta_J(w_i^2),\qquad D_i=\Theta_J(h),\qquad
 B(N_i/M_i)\le (1+(C_0+3)/w)q^t.
```

Indeed $`L\le\rho\lt2L`$ and $`M_0=\Theta(k^2/h)`$. In the first step $`P\rho`$ lies between $`Mh/t^2`$ and twice that quantity, and later between $`M/t^2`$ and twice that quantity. The floors have relative cost $`1+O_J(1/w^2)`$ because $`w_r\sim t`$. These estimates follow successively, with each input $`M=\Omega_J(t^4)`$ large enough for the split. The ceiling in $`B`$ costs at most $`1/k`$ relatively when it occurs. The degree estimate follows directly. All actual reciprocal densities are $`O(k^5)`$ and the universes have size at most $`k^8`$ for large $`k`$. The ratios $`q`$ have $`O(h)`$-bit numerators and denominators, although $`Q`$ can require $`O_J(th)`$ bits.

### A finite family of shuffles

For each layer there is an enumerable family of $`k^{O_J(1)}`$ permutations such that for any ordered tuple of at most $`2J`$ distinct cells, its image under a uniform member differs by at most $`k^{-100J}`$ in total variation from a uniform ordered tuple without replacement. Indices are counted with multiplicity.

To see this, write the $`N`$ cells as a rectangle of side lengths $`a,b`$ that are powers of two within a factor of two. Shift the first coordinate cyclically by an independent uniform amount per second-coordinate value. Next shift the second coordinate cyclically by a uniform amount per first-coordinate value, and repeat the first operation with fresh choices. In each operation only $`2J`$-wise independent shifts are needed. Evaluate a polynomial of degree below $`2J`$ with uniform coefficients in a binary field of order $`\max(a,b)`$, at the distinct row or column labels, keeping the required number of bits. Use independent polynomials at the successive operations.

After the first shifts, a fixed tuple of $`j`$ distinct cells has distinct first coordinates except with probability at most $`\binom j2/a`$. Pairs sharing the original second coordinate stay separated, and other pairs have independent uniform shifts. If the first coordinates are distinct, the second shifts give independent uniform second coordinates. These are distinct except with probability at most $`\binom j2/b`$. When these second coordinates are distinct the third shifts give independent uniform first coordinates. Conditional on the two separation tests succeeding, the resulting tuple is therefore uniform among tuples with distinct second coordinates. A uniform injective tuple fails this last separation with probability at most $`\binom j2/b`$. Thus one round of three shifts is within $`O_J(N^{-1/2})`$ of the uniform injective law from every starting tuple.

That law is stationary because each operation permutes cells. For two distributions of starting tuples, couple them to agree except with probability their total variation distance. Conditional on disagreement couple their next tuples with disagreement probability at most twice the one-round estimate, by the triangle inequality. Hence each independent round contracts distance to stationarity by $`O_J(N^{-1/2})`$. As $`N\ge k^{3/J}`$ eventually in every layer, $`400J^2`$ rounds suffice. The same estimate holds for inverse permutations. Reversing the shifts and negating them preserves the law, since each round has the same first and last operation and the rounds are independent. The seeds have $`O_J(\log k)`$ bits, and evaluating an image or inverse costs polynomial time.

### Averaged score

Shuffle the positions and examine a column. If it contains $`s`$ marks put $`X=t(s/T-1)`$. Define $`g`$ to be zero for $`|X|>2`$. Otherwise let

```math
g=q^t\frac{\#\{\text{independent marked t-subsets of the column}\}}{\binom l t}.
```

We have $`0\le g\le e^2`$. For every input target the mean $`g`$ over redistributions and columns is at least $`1-o(1/w)`$.

First ignore conflicts. With a fully uniform permutation the count $`S`$ has the hypergeometric law of the number of marks in a sample of $`l`$ from $`N`$ points with $`M`$ marks. Its mean is $`T`$. For this variable, and any such count with mean at most $`T`$, the centered $`2J`$-th moment is $`O_J(T^J)`$. Here is one proof. For real $`u`$ the exponential moment of a sample sum without replacement is the normalized elementary symmetric sum in the exponentials of the population values. Replacing any two nonnegative inputs by their average cannot decrease this sum, by expanding according to the use of those two indices. Iterating on the largest and smallest inputs converges to equal values by the decrease in squared deviations. Thus for a count of mean $`\mu\le T`$ its centered exponential moment is at most $`\exp(\mu(e^u-1-u))`$. Take $`u=\pm1/\sqrt T`$ and add the two bounds. The exponential series gives the asserted even moment bound. Consequently

```math
\mathbb E |X|^{2J}=O_J((t^2/T)^J)=o(1/k).
```

Set $`F(s)=q^t\binom st/\binom l t`$. Under the fully uniform permutation, tilting the law of $`S`$ by $`F`$ amounts to conditioning on $`t`$ specified positions being marked. The normalizing factor is

```math
\mathbb E F(S)=q^t\binom Mt/\binom Nt\ge1-O(t^2/M).
```

Indeed sum the indicators of all marked $`t`$-subsets and use exchangeability of the count. Under the tilted law $`S`$ equals $`t`$ plus a hypergeometric count with $`l-t`$ sampled points and $`M-t`$ remaining marks among $`N-t`$ positions. Its mean differs from $`T`$ by at most $`t`$, so the same argument bounds the tilted $`2J`$-th absolute moment of $`X`$ by $`O_J((t^2/T)^J)`$. It follows that the fully uniform expectation of $`F(S)1_{\{|X|\le2\}}`$ is at least $`1-O(t^2/M)-o(1/k)`$.

The polynomial $`F`$ in $`X`$ equals

```math
\prod_{j=0}^{t-1}\frac{1-j/T}{1-j/l}
 \prod_{j=0}^{t-1}\left(1+\frac X{t(1-j/T)}\right).
```

The coefficients at degree $`b`$ are at most $`2^b/b!`$. The truncation through degree $`2J-1`$ differs from the clipped quantity $`F(S)1_{\{|X|\le2\}}`$ by at most $`C_J|X|^{2J}`$ everywhere. This follows from the exponential series inside the interval and the degree bound outside it. The shuffle law changes each of the first $`2J`$ moments of $`X`$ by $`o(1/k)`$. Expand the powers into products of mark indicators, use the total variation estimate on the distinct cells in each product, and bound the sum of absolute coefficients at degree $`j`$ by $`[t(1+l/T)]^j\le k^{12J}`$ for $`j\le2J`$. Thus the same clipped lower estimate holds under the finite family of shuffles.

On $`|X|\le2`$ a column containing $`e`$ internal conflict edges loses at most $`O(t^2 e/T^2)`$ in $`g`$. This follows by counting the $`t`$-subsets containing each edge, relative to all marked $`t`$-subsets. A random column has expected $`e`$ at most

```math
O(MD(l/N)^2)+O(l^2 k^{-100J})=O(D T^2/M)+o(k^{-10})
```

by the two-cell estimate. Since $`t^2(D+1)/M=O_J(h/w^2)=o(1/w)`$, this proves the mean claim.

### Sampling a row

A row gives an entry to each of the $`PUB`$ entry indices. An entry consists of a base of $`t`$ positions in its own column and a list of extensions of size $`f`$ disjoint from that base. For $`f=0`$ the only extension is empty. Otherwise use $`32h`$ batches of $`\lceil4096q^f\rceil`$ trials each. Write $`H`$ for the total number of extension choices per base.

Here are the sampling details. To draw $`n`$ ranks from $`0`$ through $`b-1`$ with $`j`$-wise independence, evaluate a uniform polynomial of degree less than $`j`$ at distinct points in a binary field of order $`2^v\ge\max(n,k^8 b)`$, with the least such positive $`v`$. Read the values as binary integers modulo $`b`$. Interpolation gives the independence, and each probability is within relative error $`k^{-8}`$ of $`1/b`$. We use ordinary subset ranks by binomial counts. A field presentation can be found in $`2^{O(v)}`$ bit operations by testing monic binary polynomials against all potential factors up to half their degree.

Within one entry use independent random bits for the base rank and for each batch seed. Use pairwise independent ranks in each batch, indexing subsets of the base complement. The whole word has $`O_J(th^2)`$ bits. For all the entries of a row together, take a polynomial of degree below $`h`$ on a field with bit length the larger of the word length and the bit length of $`PUB`$. Use distinct arguments across all columns and keep the initial bits of each value. This gives exactly uniform, $`h`$-wise independent words with $`O_J(th^3)`$ seed bits.

A column outside $`|X|\le2`$ is ignored. In any active column the base must be marked and independent, an event of probability $`q^{-t}g`$ before rank rounding. This lies between $`(1-o(1))(s/l)^t`$ and $`(s/l)^t`$, by drawing sequentially since each previous point rules out at most $`D+1`$ marked positions and $`t^2(D+1)/s=o(1)`$. Conditional on such a base, a uniform extension completes it to an independent marked set with probability at least

```math
 \pi_s=((s-2t(D+1))/l)^f
 \ge q^{-f}/1024,\qquad \pi_s=(1-o(1))(s/l)^f.
```

Indeed $`s\ge T(1-2/t)`$ and $`2t(D+1)/T=o(1/t)`$. For scoring when $`f>0`$ use only the first $`\lceil4/\pi_s\rceil`$ trials of each batch. In that prefix the mean number of successes is at least $`4(1-k^{-8})`$ and the variance is at most the mean. Chebyshev's inequality bounds the chance of failure by $`1/2`$. All batches fail with probability at most $`2^{-32h}`$. The empty extension succeeds automatically. Call an entry successful if its base and some tested extension succeed. Its probability lies between $`(1-2k^{-8})q^{-t}g`$ and $`(1+k^{-8})q^{-t}g`$.

The witness consists of the base and the first successful tested extension. Given success, a particular marked point belongs to this witness with probability at most $`100t/s`$. For the base, ignoring the graph bounds the numerator by $`(1+k^{-8})(s/l)^t t/s`$ and the conditional contribution by $`2t/s`$. For a point outside a fixed successful base, the probability a given trial is marked and uses it is at most $`2(1+k^{-8})(s/l)^f f/s`$, since $`(s-t)/(l-t)\le s/l`$ and $`s-t\ge s/2`$. Summing over the tested prefix gives at most $`24f/s`$ per batch. Reaching batch $`j`$ depends only on previous batches and has probability at most $`2^{-(j-1)}`$. Sum the geometric series and divide by the extension success probability $`1-o(1)`$. This proves the point bound independently of the number of trials.

### Testing adjacent columns

Let $`Z`$ be the number of successful entries in one column, including zero in ignored columns. Since

```math
 \rho(1+C_0/w)q^t\le UB\le\rho(1+(C_0+1)/w)q^t,
```

the mean $`\mu`$ satisfies

```math
 \rho(1+(10^6-1)/w)g\le\mu\le 16\rho
```

for large $`k`$. Declare a column discarded in this row if any of the following holds.

* Two successful entries occupy one slot in this column.
* $`Z>160\rho`$.
* A successful entry in this column conflicts with more than $`D'`$ successful entries anywhere in the array.

Two successes conflict when their full witnesses meet or a target edge joins their full witnesses. Test conflicts against all successes before discarding any column. The score of a discarded column is zero. Other columns mark all successful slots, with score $`Z`$.

The first event is impossible when the slot has just one entry. Otherwise its probability is at most $`\mu^2/(2p\rho)=o(k^{-2})`$ by pairwise independence. The second has probability at most $`(1/9)^h=o(k^{-2})`$ by the $`h`$-th falling factorial moment since $`\rho\gg h`$. For the third, fix the successful entry word and consider the at most $`2t(D+1)`$ points of the closed neighborhood of its witness. For each such point only the column containing that point can supply a witness through it. The expected number of other successes through the point, conditional on the given word, is at most $`16\rho\cdot200t/T`$, using the point bound in that column or zero when it is ignored. The conditional expected conflict count is thus at most

```math
6400\rho t^2(D+1)/T\le D'/1000.
```

The other words are $`(h-1)`$-wise independent conditionally. Since $`D'\ge 10^9 h`$ at the first stage and $`D'\ge10^9(D+1)`$ subsequently, the $`(h-1)`$-st factorial moment bounds the probability of exceeding $`D'`$ by $`(1/500)^{h-1}`$. Sum over the starting entries with their success probabilities, at cost $`\mu`$. This proves the uniform $`o(k^{-2})`$ discard estimate. By pairwise independence $`\mathrm{Var}(Z)\le\mu`$. The mean score lost on discard is at most $`\mu\Pr(\mathrm{discard})+\sqrt{\mu\Pr(\mathrm{discard})}=o(\rho/w)`$.

To choose rows it suffices to test local requests. A request names a center column, lists its marked points and their internal graph and specifies all edges going from them to marked points outside. Include the marked points and internal graphs of each adjacent column with $`|X|\le2`$. For a column outside this interval it suffices to flag it as ignored. The same convention applies to an ignored center, which always scores zero. These data determine the entire center score. A neighboring entry's success uses only its own column, and its conflict with a center witness uses only the recorded edges. No test refers to the discard decision of a neighboring column.

Each active column has at most $`2T`$ marked points. It needs $`O_J(T(D+1)h)`$ bits with global position names and adjacency lists. At most $`2TD`$ other columns are needed. Hence the entire request has at most $`E=O_J(T^2(D+1)^2 h)`$ bits. For instance the ceiling of $`10^5 T^2(D+1)^2 h`$ suffices using at most $`10h`$ bits per index and padding. Enumerate requests in a canonical order, imposing consistent endpoint labels and the degree bound on each active recorded column. Ignored columns need no assignments to their marks and can be left out of the success count. These local tests suffice for the probability estimates even for requests without a global extension. In particular distinct endpoint names belong to unique columns and the center has at most $`D`$ neighbors per marked point.

For each request divide the row score by $`160\rho`$ to obtain $`S\in[0,1]`$. A lower bound on its expectation is

```math
a_Y=((1+(10^6-1)/w)g-1/w)/160.
```

Start each request at weight one. At each step choose a seed minimizing the total updated weight by exhaustive search, using multiplier $`1+\eta(a_Y-S)`$ and $`\eta=1/(1000w)`$. Here $`a_Y`$ may be slightly negative, but $`|a_Y-S|\le2`$. With $`R=\lceil10^7(E+1)w^2\rceil`$ rows the empirical score divided by $`160\rho`$ is at least

```math
a_Y-4\eta-E\ln2/(R\eta)\ge a_Y-1/(160w).
```

Indeed the expected weight sum does not increase, and the lower bound follows from $`\ln(1+x)\ge x-x^2`$ on $`|x|\le1/2`$. Since $`q=N/M`$, a common denominator for $`g`$ at this layer is $`M^t\binom l t`$. To obtain its numerator on an active column, enumerate the $`t`$-subsets of the marked positions, count the independent ones and multiply by $`N^t`$. The other factors in the weight updates use fixed rationals for this layer and integer row scores. All row weights therefore admit a common denominator of polynomial bit length. Only the selected seeds and field descriptions are retained.

### Lifting and indexing the records

Average the guaranteed scores over shuffles and columns. The mean of $`g`$ is at least $`1-o(1/w)`$, so some shuffle and common row give at least $`P\rho`$ successful slots after discards. Keep any $`M_i=\lfloor P\rho\rfloor`$ of them. Each has a unique successful entry. The graph on them defined by conflicts of the full witnesses has maximum degree at most $`D_i`$. Thus an independent $`w`$-set from the next target lifts to an independent $`tw+f`$-set by taking all its bases and the extension of the first selected slot only, in a fixed order. Testing full witnesses allows us to omit the other extensions safely.

At the last level write $`q_*=N_r/M_r`$. A uniformly random $`w_r`$-set is an independent subset of a fixed target with probability at least

```math
 \pi=q_*^{-w_r}\prod_{j=0}^{w_r-1}
 \left(1-\frac{j(D_r+1)}{M_r}\right)
 \ge q_*^{-w_r}\exp(-w_r^2(D_r+1)/M_r)
 =q_*^{-w_r}k^{-O_J(1)} .
```

The first bound follows by sequential choice. The next uses $`w_r(D_r+1)/M_r=o(1)`$ and $`\ln(1-x)\ge-2x`$ on $`[0,1/2]`$. Give each target an encoding of $`E_*=O_J(M_r(D_r+1)h)`$ bits by adjacency lists. Use batches of $`\lceil4/\pi\rceil`$ pairwise independent ranks from the sampler above, using the rational product in $`\pi`$. A batch misses each target with probability at most $`1/2`$ by the same variance argument. Find a seed minimizing the number still uncovered by exhaustive search. After $`E_*+1`$ batches, at most $`2^{E_*}2^{-E_*-1}\lt1`$ remain uncovered.

The terminal list costs $`q_*^{w_r}k^{O_J(1)}`$ records. For each reduction in reverse order enumerate the shuffle, row, inner record, one entry number for each of its $`w`$ slots and an extension index for the first slot. This includes the successful choices even though the decoder does not know the target or the tested prefix. Undo the shuffle. Replace any record having repeated points by a fixed set of the required size. The successful choices are never replaced. Apart from polynomially many shuffle and row choices, each lift uses the bound

```math
 B^w H (N_i/M_i)^w\le O(h)e^{C_0+3} q^{tw+f}.
```

Successive cancellations leave at most $`(N_0/M_0)^k k^{O_J(1)}\le\theta^{-k}k^{O_J(1)}`$ records.

All searches take $`2^{O_J(t^6 h^5)}`$ bit operations. In fact $`E=O_J(t^6h^5)`$, $`E_*=O_J(t^2h^2)`$, and the seed lengths, the logs of the numbers of entries and trials, and the logs of the subset counts needed for a score fit the same bound. Enumerating all targets or requests, all seeds and all trials multiplies only a fixed number of such exponential factors. The field searches fit as well. Each weight update uses polynomially many bits and the sum over exponentially many weights needs only polynomially many more. The choice of $`J`$ gives the claimed setup bound. The initial $`N_0,M_0`$ suffice to discard the rational input.

Only polynomially many chosen seeds, field descriptions and integer parameters are retained. Product indices are decoded by division with remainder, on integers of polynomial bit length. A specified base or extension needs a single word and at most one evaluation in the requested batch. No scan to the first success occurs in decoding. Unranking subsets and evaluating permutations take polynomial time. The depth is fixed and each lift uses at most $`k`$ slots, giving polynomial bit cost per indexed record.

## 3. Fitting both lists on the same palette

Assume $`z\le1/2`$. Now $`N`$ is the palette in the theorem. For a sufficiently large integer $`C`$ depending only on $`\gamma`$, put

```math
 s=z+Ch/k,\qquad x=ks/h,\qquad \ell=\lfloor\log_2 x\rfloor .
```

Thus $`x\ge C`$ and $`s\le0.51`$ for large $`k`$. Tile the palette by disjoint copies of the cover of Section 2 at density $`1-s`$. Its power-of-two size divides $`N`$ with bounded quotient. A blue set of density at least $`1-s`$ reaches this density in some copy. The blue cost increases only polynomially since $`k\ln((1-z)/(1-s))\le Ch/(1-s)`$.

We need to cover all red targets of size $`M=\lceil sN\rceil`$. Take $`m`$ to be the largest power of two at most $`k/(x\ell)`$, write $`r=k/m`$ and put

```math
 c=\mathop{\mathrm{up}}(\max(1,16/(sr))),\qquad u=cs,\qquad L=N/(mc).
```

These choices give

```math
 x\ell\le r\lt2x\ell,\quad
 16/r\le u\le0.51,\quad
 16xr/u\le L\lt32xr/u .
```

Indeed $`x\ell\le sk`$ and if $`c>1`$ then $`u\lt32/r`$. Take $`C\ge1024`$ throughout. Since $`m,c,N`$ are powers of two and $`L\ge1`$, the division is exact.

### Two shared permutations

On a universe of power-of-two order use the affine permutations $`y\mapsto\alpha y+\beta`$ over the corresponding binary field, with $`\alpha\ne0`$. A uniform permutation from this family sends distinct ordered pairs to uniform distinct ordered pairs, by solving the two linear equations. Both universes here have polynomial size.

First permute the palette and project to $`N/c`$ labels in successive fibers of size $`c`$. If $`c>1`$ the expected number of colliding red pairs is

```math
 \binom M2\frac{c-1}{N-1}\le M(M-1)c/N\lt Mu .
```

Each occupied fiber loses at most its number of red pairs. If $`c=1`$ there is no loss. Thus for some first permutation at least $`M'=\lfloor(1-32/r)sN\rfloor`$ labels are occupied. Fix any $`M'`$ of these in the proof.

A second affine permutation on the labels puts them into $`m`$ successive blocks of length $`L`$. Each count $`a_i`$ of the chosen labels has mean $`\mu=M'/m`$ and variance at most $`\mu`$ by pairwise uniformity. Call a block good if $`|a_i-\mu|\le\mu/2`$. On other blocks $`a_i\le6(a_i-\mu)^2/\mu`$, so the expected total count on them is at most $`6m`$. Choose the second permutation with total good count

```math
 W\ge M'-6m\ge(1-40/r)sN,
```

using $`sN/m\ge16xr`$. We enumerate the two global permutations. We never enumerate subsets of occupied labels or separate permutations per block.

### Local sizes

On good blocks round $`ka_i/W`$ up or down to integers $`j_i`$ of sum $`k`$, using floors and adding the remaining units at positive fractional parts. On other blocks take zero. Since $`1\le M'/W\le1/(1-40/r)`$, every positive size lies in $`[r/3,5r/3]`$. For each allowed positive size $`j\le k`$ use density

```math
 \sigma_j=(1-50/r)uj/r .
```

In each good block

```math
 \frac{a_i}{L}\ge\frac{(j_i-1)W}{kL}
 \ge(1-3/r)(1-40/r)uj_i/r\ge\sigma_{j_i}.
```

Also $`j\sigma_j\ge(1-50/r)16/9>1`$ and $`\sigma_j\le0.85\le1-1/j`$. Increase $`C`$ so that every positive size is above the threshold in Section 2. The cover there uses

```math
 B_j=\mathop{\mathrm{up}}\left(\frac{j^2}{\sigma_j\lceil\log_2 j\rceil}\right),
 \qquad \frac{xr}{9u}\le B_j\le\frac{4r^2}{u\ell}\le\frac{8xr}{u},
```

because $`x\le j\lt4x\ell`$ gives $`\ell\le\lceil\log_2 j\rceil\le3\ell`$. Thus $`B_j`$ divides $`L`$ with at most 288 copies. Tiling as on the blue side costs at most $`288\sigma_j^{-j}j^D`$ records for a fixed $`D`$ depending on $`\gamma`$. Size zero has one empty record. A product of successful block records has $`k`$ distinct occupied labels. Enumerate all $`c^k`$ choices of their preimages, undoing the second permutation before lifting and the first one afterwards. One choice gives an entirely red set.

### Counting and access

There are at most $`(2r+1)^m`$ size vectors. Convexity of $`y\ln y`$, continued by zero at zero, gives $`\sum_i j_i\ln(j_i/r)\ge0`$ since the mean size is $`r`$. Hence

```math
 c^k\prod_{j_i>0}\sigma_{j_i}^{-j_i}
 \le s^{-k}(1-50/r)^{-k}\le s^{-k}\exp(100m).
```

Including the permutations, local factors and choices of sizes, the red count is at most $`k^{O(1)}s^{-k}\exp(D'm\ln r)`$ with $`D'`$ depending on $`D`$ alone. Since $`\ln r\le3\ell`$ and $`r\ge x\ell`$,

```math
 D'm\ln r\le3D'h/s,\qquad
 k\ln(s/z)\ge k(s-z)/s=Ch/s .
```

Taking $`C>3D'`$ proves the red count uniformly, even for $`z`$ smaller than any inverse polynomial.

Build one table per allowed positive size, shared among all blocks, and the blue table. Let $`b_j`$ denote the actual length of the tiled list of size $`j`$, with $`b_0=1`$. For $`d`$ blocks and residual sum $`v`$ compute

```math
 T(0,v)=\mathbf{1}_{v=0},\qquad
 T(d,v)=\sum_{j\le v,\ j\ \mathrm{allowed}} b_jT(d-1,v-j).
```

There are polynomially many entries of $`O_\gamma(k\log k)`$ bits, since $`\sigma_j\ge1/j`$, each partial sum is at most $`k`$, and there are at most $`(k+1)^k`$ vectors. Prefix sums select the next size. Division with remainder selects the block record and suffix index. The two permutations and the lift use ordinary product indices. Exact input precision is needed only for the initial discrete choices and the integer thresholds of the covers. There are polynomially many such decisions and the integer data suffice for every later computation. This proves the setup, storage and query bounds.
