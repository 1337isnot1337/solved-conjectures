# A second weight class forces a contradiction

Continue the [count in the strict case](count.md), where $`a+b\lt1`$, $`C=1-a`$ and $`M=1-ab`$. In particular the low labels on the second die are exactly G, and $`|G|=|V|`$.

## The first fractional pair

Every row indexed by F hits every unit label on the second die. The first fractional row d misses $`\max T`$, so $`d\notin F`$. Its weight $`x>a`$ gives $`y=1-x\lt C`$. Hence

```math
y=b,\qquad x=1-b.
```

For each $`j\in G`$ the partner of $`(d,j)`$ has product

```math
H=1-b+b^2>M^2.
```

Indeed $`H-M^2=b(2a+b-1-a^2b)\ge b(3a-1-a^3)>0`$. The images of G in this row are distinct, since two colliding inputs would have different weights. There are $`|V|`$ such images, and $`\max T\in V`$ is missed. Thus at least one image is fractional. At this image the first partner label must have weight one and the second weight H.

We have $`H\ge3/4>C`$. If $`H\lt C/M`$, this partner is in $`U\times N`$ and pairs with a first label of weight $`x\ne a`$. This contradicts (8). Therefore

```math
H\ge C/M,\qquad a\ge\frac b{1+b^2}, \tag{9}
```

since $`MH-C=(1-b)(a(1+b^2)-b)`$.

We also have $`|Q|\lt |G|`$. For each pair $`(p,h)\in U\times Q`$, the partner $`(i,j)\in F\times G`$ gives $`p-j=i-h`$. The pair $`(p,j)`$ determines $`(i,h)`$ by uniqueness of differences between F and Q. Thus this maps $`U\times Q`$ injectively into $`U\times G`$. It misses $`(\max S,d)`$ because row d on the second die misses $`\max S`$.

## The weight forced at a unit image

For each pair $`(p,h)\in P\times V`$ take its partner $`(i,j)\in F\times G`$. As above $`(p,j)`$ determines $`(i,h)`$ since $`p-j=i-h`$. This time the map from $`P\times V`$ to $`P\times G`$ is bijective, by (7).

The image h in row i already has the low input j. It must also have a high input k by the equality case of the count. The collision at h gives

```math
1=b+b_k-2ab b_k,\qquad b_k=K:=\frac{1-b}{1-2ab}.
```

For fixed $`p\in P`$ the $`|G|`$ choices of j give distinct k. Indeed $`(p,k)`$ has a unique partner at the cross sum and its second coordinate is j. Thus $`|B_K|\ge|G|>|Q|`$. Since $`a\lt1/2`$ we have $`K\lt1`$, and equality with M is excluded by this cardinality bound. It follows that

```math
K\lt M,\qquad 1-3a+2a^2b>0. \tag{10}
```

In fact $`M(1-2ab)-(1-b)=b(1-3a+2a^2b)`$. Using $`b\lt1-a`$ in (10) gives $`a\lt2/5`$, since $`1-3a+2a^2(1-a)`$ decreases on our interval and is negative at $`2/5`$. Then (9) implies $`b\lt1/2`$, since $`b/(1+b^2)`$ increases up to one.

## A second class

The function $`s\mapsto (1-s)/(1-2as)`$ decreases. Using $`b\lt1/2`$ and then $`2C(1-aC)\lt1`$ from the count, we get

```math
K>\frac1{2C}>1-aC>M^2.
```

Any pair of product $`1-K\lt aC`$ must use a low label on the second die. Its weight there must therefore be b. The required first weight is

```math
t=\frac{1-K}{b}=\frac{1-2a}{1-2ab},\qquad
a\lt t\lt\frac{1-2a}{C}\lt\frac12.
```

For the lower bound use $`K\lt M`$, and for the upper bounds use $`b\lt1/2`$ and $`a>1/3`$. In particular $`A_t`$ is nonempty, since a pair in $`U\times B_K`$ needs a partner. All pairs of product K have a unit label. Consequently

```math
A_t G=U B_K+A_K V.
```

The [rectangle lemma](README.md) forces $`A_K`$ to be nonempty.

## Repeating the count

Take all rows $`i\in A_t`$. Use the **same** division of T into G and J. All images are in J because $`b_h\ge1-t>1/2>b`$ and only G lies outside J. Two high inputs require a unit image since (1) would give

```math
b_h>2C(1-tC)>4aC>1-a^2\ge M.
```

Here $`tC\lt1-2a`$ and $`4a>1+a`$.

In these rows, a low input j with nonunit image h must have a partner $`(p,h)\in U\times B_K`$. **No high input can have this same image in this row.** Otherwise, calling that input k and its partner $`(q,h)`$, we would have

```math
b_k=\frac{1-b-tb}{1-2tb}
\lt \frac{1-3b/2}{1-b}
\le \frac{1-3a/2}{1-a}
\lt \frac1{1+a}\le\frac CM.
```

The first fraction increases strictly with t since $`b\lt1/2`$, and we substituted $`1/2`$. The next fraction decreases with b, and the final strict inequality uses $`a>1/3`$. Thus $`k\in N`$. But $`(p,k)\in U\times N`$ has partner $`(q,j)`$ with $`a_q\ge1-t>a`$. Equation (8) would force $`b_k=(1-b-ab)/(1-2ab)`$, impossible by the same strict increase with t.

Let $`D'`$ count missing high images in $`A_t\times J`$. Again it equals the number of double high images. Let $`W'`$ count low inputs going to V. Low inputs in each row all have the same weight b, so their images are distinct. By the preceding paragraph,

```math
|A_t||G|-W'\le D'\le |A_t||V|-W'.
```

The left side counts missing high images only at nonunit labels, and the right side counts available unit images for double high inputs. Equality follows from $`|G|=|V|`$. In particular no unit image is missing a high input.

Take any pair in $`A_K\times V`$. Its partner lies in $`A_t\times G`$, giving a unit image with a low input and therefore also a high input. At this collision the high input must have weight $`(1-b)/(1-2tb)`$. But

```math
(1-b)-M(1-2tb)
=b(2Mt-C)
=b\,\frac{1-3a+2a^2b}{1-2ab}>0
```

by (10). This weight exceeds M, yet is below one since $`t\lt1/2`$. This contradicts the common fractional maximum and concludes the strict case.

[Main proof](README.md) · [First count](count.md) · [Sources and checks](audit.md)
