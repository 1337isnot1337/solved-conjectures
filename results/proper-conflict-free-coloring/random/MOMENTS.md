# Counting colorings in the configuration model

Give each of $`n`$ labeled vertices four distinguishable half-edges and match all $`4n`$ half-edges uniformly. Check properness on each edge and the singleton condition on the four incident neighbor colors, counting multiplicities. On simplicity these are exactly the desired conditions. Use labeled colors.

For four colors let $`Z`$ count all such colorings and $`Y`$ only those with each color count within $`n^{3/5}`$ of $`n/4`$. We show that for $`l=1,2`$

```math
 \mathbb E Y^l\sim (5/3)^{ln}
 \exp\left(\sum_{j\ge1}\frac{3^j}{2j}
 \big((\mathop{\mathrm{tr}} W^j)^l-1\big)\right), \tag{1}
```

with $`W`$ from [the theorem](README.md). Also $`\mathbb E Z\sim\mathbb E Y`$. The number of three-colorings has expectation at most a polynomial times $`(2/3)^n`$.

## Vertex states and directed edge counts

A vertex state consists of a central symbol and the ordered word of neighbor symbols in half-edge order. For a single coloring, neighbors must differ from the center and the word must be legal, meaning some letter occurs once. For a pair of colorings, take ordered pairs of symbols and require both coordinate conditions. The alphabet is regular in the sense that every symbol allows the same number of different neighbors. Write $`k`$ for its size, $`m`$ for the number of allowed neighbor symbols, $`g`$ for the number of legal words per center, $`A=km`$ for the number of directed edge types and $`E=A/2`$.

| Count | Center symbols | Neighbor choices | Legal words per center | Directed types |
| --- | ---: | ---: | ---: | ---: |
| Three colors | 3 | 2 | 8 | 6 |
| Four colors | 4 | 3 | 60 | 12 |
| Ordered pair of four-colorings | 16 | 9 | 3600 | 144 |

Take independent uniform states at all vertices. For each allowed directed type $`(i,j)`$ let $`D_{ij}`$ count the half-edges with center $`i`$ and declared neighbor $`j`$. A consistent matching exists exactly when $`D=D^\top`$, and then we can match opposite types by independent bijections. Conversely every coloring of a matched configuration uniquely determines the declared words.

Thus the desired expectation is

```math
 \frac{(kg)^n}{(4n-1)!!}
 \sum_{D=D^\top}
 \Pr(D)\prod_{\{i,j\}} D_{ij}!, \tag{2}
```

where the product uses one direction of each allowed unordered type. For the restricted counts impose the indicated color windows on both individual colorings when present. Row sums divided by four count the central symbols, so this is a condition on $`D`$.

## Exponential maximum

Let $`\mu`$ be the empirical law of vertex states, with center law $`\pi`$ and word laws $`\nu_i`$ conditional on the center. Write $`p_i`$ for the law of a random position under $`\nu_i`$. Thus $`\rho=D/(4n)`$ has entries $`\pi_i p_i(j)`$. Use $`H`$ for entropy and $`D(\cdot\Vert\cdot)`$ for divergence. Stirling's formula or multinomial bounds give the exponential rate per vertex for each type in (2),

```math
 H(\mu)-2H(\rho)
 =\log(kg/A^2)-D(\mu\Vert u_{\rm states})+2D(\rho\Vert u_{\rm edges}). \tag{3}
```

More precisely the contribution is bounded above by the exponential of $`n`$ times this expression times a fixed polynomial, including at the boundary. There are polynomially many empirical laws.

Write $`d=D(\pi\Vert u)`$ and $`h=\sum_i\pi_i D(p_i\Vert K_i)`$, where $`K_i`$ is uniform over the allowed neighbors. Then $`D(\rho\Vert u_{\rm edges})=d+h`$. By the [entropy estimates](ENTROPY.md), the loss from the uniform value in (3) is at least

* $`2h-d`$ for singles, where $`h\ge d`$,
* $`(847/250-2)h-d`$ for pairs, where $`h\ge (13/18)d`$ when both individual center margins are uniform.

In the latter case $`(847/250-2)(13/18)>1`$. Equality in the rate requires $`d=h=0`$ and then $`D(\mu\Vert u_{\rm states})=0`$. Thus the uniform law uniquely maximizes the rate for singles and for pairs with uniform individual margins. The pair windows shrink to those margins, so by compactness every fixed neighborhood of the uniform law has an exponential gap outside it for sufficiently large $`n`$. This also holds without a color window for singles.

This proves the bound for three colors since $`kg/A^2=2/3`$. Henceforth we use only the four-color experiments, with $`kg/A^2=(5/3)^l`$.

## Covariance and the cycle matrix

Put $`M=4n/A`$, $`x=(D-M\mathbf1)/\sqrt M`$ and let $`V`$ be the sum-zero subspace of $`\mathbb R^A`$. Let $`P`$ be the transition which keeps the central symbol and, given the symbol at one position, draws the symbol at a different position in the same random state. This is a symmetric matrix. For a single coloring the diagonal and off-diagonal probabilities in each three by three block are $`3/10`$ and $`7/20`$. Indeed the mean number of equal pairs of positions among the six is $`(24\cdot3+36\cdot1)/60=9/5`$, and the remaining two symbols are symmetric. For pairs the transition is the tensor product of the single transitions after reordering coordinates.

The covariance of $`x`$ on $`V`$ is

```math
 \Sigma=I+3P .
```

The four same-position terms per vertex give the identity and the twelve ordered distinct-position terms give $`3P`$. The mean subtraction vanishes on $`V`$. The eigenvalues of a single block of $`P`$ are 1 and $`-1/20`$, so $`\Sigma`$ is positive definite in both experiments.

Let $`T`$ reverse directed types. Then $`TP`$ is $`W`$ for one coloring and $`W\otimes W`$ for a pair. Every eigenvalue of $`W`$ except the simple eigenvalue one has modulus smaller than $`1/3`$. In fact for any sum-zero function $`b`$ on four colors, applying $`W`$ takes $`b(i)`$ to $`b(j)`$, and takes $`b(j)`$ to $`-b(i)/20-7b(j)/20`$. The two copies of the sum-zero space have zero intersection on the distinct directed pairs. The resulting eigenvalues solve

```math
 t^2+(7/20)t+1/20=0
```

and have modulus $`1/\sqrt{20}`$. On the orthogonal complement of these spaces and the constants, row and column sums vanish, so $`W=-T/20`$. This proves the spectral assertion and gives spectral radius below $`1/3`$ for $`TP`$ on $`V`$ in both experiments.

## Positive quadratic form on symmetric counts

Write $`U`$ for the symmetric subspace of $`V`$, of dimension $`E-1`$, and $`\Pi=(I+T)/2`$ for its orthogonal projection on $`V`$. Compression to $`U`$ is denoted by brackets. Put $`B=[\Sigma^{-1}]_U-I_U/2`$. Then

```math
 \det_V\Sigma\ \det_U(2B)=\det_V(I-3TP). \tag{4}
```

Indeed $`I+2\Pi(\Sigma^{-1}-I)`$ is block triangular on $`U\oplus U^\perp`$ in $`V`$ with diagonal blocks $`2B`$ and the identity. Multiplying it on the right by $`\Sigma`$ gives $`I-3TP`$. The same identity with 3 replaced throughout by $`t\in[0,3]`$ shows $`B`$ positive definite by continuity from $`t=0`$. The covariance stays positive, and the spectral estimate keeps the determinant on the right nonzero.

## Lattice calculation

The difference lattice of the single-vertex count vectors in $`V`$ consists exactly of integer vectors of sum zero with every row sum divisible by four. To see this, within a row every difference of two standard coordinate vectors is generated. In the single experiment, for a change from one letter to another in one position, fill the other three positions with the third letter. Both words are legal. In the pair experiment change one coordinate at a time, holding the other legal word fixed. Across rows the differences transfer four units between any two rows, up to within-row differences. Thus the lattice $`\Lambda`$ has covolume $`\sqrt A\,4^{k-1}`$. Here the integer sum-zero lattice on $`A`$ coordinates has covolume $`\sqrt A`$, and all sum-zero residue patterns on the rows occur before imposing divisibility.

In the symmetric subspace the half-edge counts correspond to $`E`$ integer edge counts of sum $`2n`$. Row-sum residues with sum zero modulo four again have full range before the divisibility constraint. Indeed any two symbols have a common allowed neighbor, coordinate by coordinate. Moving one edge unit between the two edges to that neighbor moves one unit between the two row sums. This also shows there is a symmetric lattice translate for every $`n`$, since the sum of row sums is $`4n`$. Each undirected coordinate occurs twice in the Euclidean metric on directed counts, so the symmetric difference lattice has covolume

```math
 v_s=2^{(E-1)/2}\sqrt E\,4^{k-1}.
```

No realizability beyond these congruences is assumed. The local limit estimate below applies to the full translate of the difference lattice in the central region.

## Local estimate and tails

For lattice points with bounded $`x`$, uniformly,

```math
 \Pr(D)=
 \frac{\sqrt A\,4^{k-1}}{(2\pi M)^{(A-1)/2}\sqrt{\det_V\Sigma}}
 \left(e^{-\langle x,\Sigma^{-1}x\rangle/2}+o(1)\right). \tag{5}
```

For clarity, use coordinates in a lattice basis of $`\Lambda`$ after subtracting one possible single-vertex vector per vertex. The characteristic function of the resulting integer vector has modulus one only at zero on the Fourier torus, since the support differences generate the integer lattice. On compact sets away from zero its modulus is bounded below one. At zero the log characteristic function after centering is minus half its covariance form plus a cubic error. Fourier inversion, scaling by $`\sqrt n`$, gives (5) by dominated convergence with a Gaussian bound near zero and exponential decay elsewhere. The basis change back to Euclidean volume gives the covolume in (5) and the total covariance is $`M\Sigma`$.

We detail the tail bound to justify summing the approximation. For $`\|x\|\le\eta\sqrt M`$ with a small fixed $`\eta>0`$, one has

```math
 \Pr(D)\le C M^{-(A-1)/2}
 \exp\left(-\tfrac12\langle x,\Sigma^{-1}x\rangle
 +O(\|x\|^3/\sqrt M)\right). \tag{6}
```

Tilt the single-state probabilities proportionally to $`\exp(\langle\theta,D^{(1)}\rangle)`$, where $`D^{(1)}`$ is its count vector. In $`V`$ the derivative of the mean at zero is the nonsingular covariance $`(4/A)\Sigma`$. Hence a small tilt makes its mean $`D/n`$, with $`\theta=\Sigma^{-1}x/\sqrt M+O(\|x\|^2/M)`$, by the inverse function theorem. Taylor expansion of the log moment generating function gives the exponent in (6) for the likelihood ratio on the specified count. Under the tilt the probability of that count is at most $`C M^{-(A-1)/2}`$, by the same Fourier bound, uniform on a small compact neighborhood of tilts with unchanged support and uniformly positive covariance.

Uniformly in this region for symmetric counts, Stirling's formula gives

```math
 \frac{\prod_{\{i,j\}}D_{ij}!}{(4n-1)!!}
 =\frac{(2\pi M)^{E/2}}{\sqrt2}\, A^{-2n}
 \exp\left(\frac{\|x\|^2}{4}
 +O\left(\frac{1+\|x\|+\|x\|^3}{\sqrt M}\right)\right). \tag{7}
```

The linear term from the factorial exponents cancels by the fixed total. The quadratic term uses only one copy of each undirected coordinate. The denominator is asymptotic to $`\sqrt2(4n/e)^{2n}`$.

By positivity of $`B`$, (6) and (7) bound the summands of (2), divided by $`(kg/A^2)^n`$, by

```math
 C' M^{-(E-1)/2}e^{-c\|x\|^2}
```

for some $`c>0`$ after decreasing $`\eta`$. The rest is exponentially negligible by (3) and compactness. This establishes Gaussian tail control on the scaled lattice. All bounded $`x`$ are inside the color windows for large $`n`$, since row sum deviations are $`O(\sqrt n)`$. For a single coloring the same proof without any windows has the same leading term.

## Gaussian integral

In (2), combine (5) and (7) and sum by Riemann integration in $`U`$, with point density $`M^{(E-1)/2}/v_s`$. The translates do not affect the limit. After removing the exponential rate, the constant is

```math
 \frac{\sqrt A\,4^{k-1}}{\sqrt2\,v_s}
 \frac{1}{\sqrt{\det_V\Sigma\,\det_U B}}
 =
 \frac{1}{\sqrt{\det_V(I-3TP)}}.
```

Here the Gaussian integral contributes $`(2\pi)^{(E-1)/2}/\sqrt{\det_U B}`$ and the simplification uses (4). Taking logs and using the spectral radius bound, the log of the last expression equals

```math
 \frac12\sum_{j\ge1}\frac{3^j}{j}
 \left((\mathop{\mathrm{tr}}W^j)^l-1\right).
```

The subtracted one is the constant eigenvector removed when passing to $`V`$. This proves (1) and the first-moment statements. [Cycle conditioning](CYCLES.md) explains why these constants imply a positive limiting count on simple graphs.
