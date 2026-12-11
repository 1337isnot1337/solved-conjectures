# Restrictions on the first fractional weights

Use the [normalization and notation of the main proof](README.md). Suppose the dice are unfair with uniform sum, and each sum has at most two representations. Denote the first fractional weights by $`x=a_f`$ and $`y=b_f=1-x`$. All results here also hold reading from the upper endpoints, by reversing both label sets about their respective maxima.

## One parameter generates all the weights

The supports have no common positive label other than f. Indeed, at any common positive label t the two representations involving zero exhaust the sum, so $`a_t+b_t=1`$. For distinct such f and t the coefficient at their sum would be

```math
a_f b_t+a_t b_f=1-a_f a_t-b_f b_t\lt1.
```

This is the aligned-intersection observation in [Long, §5](https://github.com/octonion/unfair_dice/blob/30e4820264521cabf5d4cfea66468ea2688d92fb/research/arithmetic/coefficient_fields.md#5-at-most-two-representations-an-unrestricted-second-die).

Pair each later fractional label with zero. The other representation uses two strictly earlier positive labels, since a second common positive label is impossible. Thus every later fractional weight has the form

```math
1-a_i b_j
```

with both indices strictly smaller than the new label. The two earlier weights cannot both be one. Starting with $`x,1-x`$ and the endpoint value one, induction puts every weight in $`R=\mathbb Z[x]`$. In particular $`K=\mathbb Q(x)`$.

## Both x and y are units

Suppose x is a nonunit of R and reduce modulo a maximal ideal containing x. In the residue field every weight is zero or one by the recursion above. For every supported j let $`(p,h)`$ be the partner of $`(f,j)`$ as in the [main proof](README.md). Since

```math
a_p b_h=1-x b_j,
```

both partner weights reduce to one. Restrict the partner map to the nonempty set J of j for which $`b_j`$ reduces to one. It maps J into J but omits $`\max T\in J`$. Thus two different inputs j and k share an image h. Write p and q for the other coordinates. At $`p+k=q+j`$ the two representations give

```math
a_p b_k+a_q b_j=1.
```

In the residue field this says $`1+1=1`$, impossible in every characteristic. This proves that x is a unit in R. Exchange the dice to get the same conclusion for y, since $`\mathbb Z[y]=R`$.

## An interval at the probability embedding

Exchange the dice if necessary to take $`x\lt1/2`$. Equality is impossible for an algebraic integer. This time restrict the partner map to $`J=\{j\in T:b_j\ge y\}`$. Its image lies in J since $`b_h\ge1-x b_j\ge y`$. As before there are two distinct inputs j and k sharing an image h. Substituting the partner products into $`a_p b_k+a_q b_j=1`$ gives

```math
b_h=b_j+b_k-2x b_j b_k.
```

Here $`b_j\ne b_k`$. Equality would imply $`a_p=a_q`$ and then $`a_p b_k=1/2`$, again impossible for an algebraic integer. The right side is strictly increasing in each variable on the unit square, so

```math
1\ge b_h>2y-2xy^2=2y(1-y+y^2).
```

The last expression increases strictly in y and exceeds one at $`81/125`$. Consequently both weights belong to the open interval

```math
\left(\frac{44}{125},\frac{81}{125}\right).
```

## A uniform bound at every embedding

Let $`\varphi=(1+\sqrt5)/2`$. For every embedding $`\sigma:K\to\mathbb C`$,

```math
\min\{|\sigma(x)|,|1-\sigma(x)|\}\lt\varphi.
```

To see this, suppose both moduli are at least $`\varphi`$. Every fractional weight c then satisfies

```math
|\sigma(c)|\ge\varphi,\qquad |1-\sigma(c)|\ge\varphi.
```

Induct using the first section. If one earlier weight is one, passing to the new weight just interchanges the two moduli. If both are fractional, the product of their images has modulus at least $`\varphi^2=\varphi+1`$. Its distance from one is at least $`\varphi`$. This proves the induction. Thus every supported weight has image of modulus at least one, contradicting the [embedding test on the forced triple](README.md).

In particular $`|\sigma(x)|\lt 1+\varphi`$ at every embedding. For fixed degree this bounds every coefficient of the monic minimal polynomial by elementary symmetric functions, independently of the sizes of the dice.

## The case of a single pair of nonreal embeddings

If K has exactly one complex pair, some real conjugate of x must lie outside $`[0,1]`$. Otherwise every real conjugate of x is strictly between zero and one, since no embedding sends x to zero or one. The recursion then sends every fractional weight strictly inside the same interval at every real embedding. Nonzero integral norms force the complex modulus of every supported weight to be at least one, again contradicting the embedding test. In degree four this observation determines the two endpoint signs of the minimal polynomial after a possible exchange of the dice. See the [quartic reduction](quartic.md).
