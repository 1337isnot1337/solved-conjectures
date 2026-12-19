# Counting images when the minima sum to less than one

Use the [notation and partner facts](README.md). In this part assume

```math
a\le b,\qquad a+b\lt1,\qquad C=1-a>b,\qquad M=1-ab>C.
```

For each $`i\in F`$ consider the map $`\phi_i`$. Call a label j on the second die **high** if $`b_j\ge C`$ and **low** otherwise. Write J and L for the respective sets. In particular $`G\subseteq L`$ and $`V,Q\subseteq J`$. All inputs have high images since

```math
a_p b_h=1-a b_j\ge C.
```

## Missing and repeated images

For $`(i,h)\in F\times J`$ count only the **high** inputs mapping to h in row i. The count is zero, one or two. Since there are $`|F||J|`$ high inputs in all, the number D of zero counts equals the number of double counts.

A double count is possible only at $`h\in V`$. Indeed the expression $`r+s-2ars`$ increases strictly in each input weight on the unit square. Two distinct high input weights would give, by (1),

```math
b_h>2C(1-aC)>1-a^2\ge M.
```

The middle inequality follows by subtracting $`1-a^2`$ to get $`C^2(1-2a)>0`$.

We will prove that every low input whose partner has first weight one accounts for a missing high image. The complication is that its own image h may also have a high input.

## Counting a low input with a unit first partner

Take any collection of pairs $`(i,j)\in F\times L`$ with partner $`(p,h)`$ satisfying $`p\in U`$. In particular $`h\notin V`$. We claim

```math
\#\{\text{pairs in the collection}\}\le D. \tag{4}
```

To keep track of where the missing images occur, put

```math
N=\{k\in T:C\le b_k\lt C/M\}.
```

At an image $`k\in N`$ the first partner weight must be one, since the partner product is at least C. For each $`(i,k)\in F\times N`$ there is at most one input of any kind, by distinctness of the two first partner weights in a collision.

Let R be the set of pairs in $`U\times N`$ whose partners do **not** belong to $`F\times J`$. The number of missing high images in $`F\times N`$ is exactly

```math
(|F|-|U|)|N|+|R|\ge |R|. \tag{5}
```

In fact the high inputs landing there correspond bijectively to the pairs in $`(U\times N)\setminus R`$ by taking partners.

For each chosen low input write $`s=b_j`$. There are three possibilities.

1. If $`h\in N`$, count $`(p,h)\in R`$. Its partner is in $`F\times L`$.
2. If $`h\notin N`$ and there is no high input to h in row i, count the missing image $`(i,h)`$ directly. These images are distinct because two chosen inputs to the same image would both have first partner weight one.
3. In the remaining case let k be the high input to that same image h and let its partner be $`(q,h)`$. Since $`b_h=1-as`$, equation (1) gives

```math
b_k=\frac{1-(1+a)s}{1-2as}
\le\frac{1-a-a^2}{1-2a^2}
\lt\frac1{1+a}\le\frac CM. \tag{6}
```

The fraction decreases with s, and $`s\ge b\ge a`$. For the strict inequality multiply out $`(1+a)(1-a-a^2)=1-2a^2-a^3`$. Hence $`k\in N`$. The pair $`(p,k)`$ has partner $`(q,j)`$ at the cross sum. Since $`a_q\ge C>a`$, we can count $`(p,k)\in R`$ and this cannot coincide with a pair counted in case 1.

The last assignment is injective. Given $`(p,k)`$, recover its unique partner $`(q,j)`$. Now $`p-j=q-k`$ is known. The pair $`(i,h)`$ is the third pair at that difference, hence unique by the difference bound. This recovers the chosen input $`(i,j)`$.

Cases 1 and 3 use distinct elements of R. Case 2 uses missing images outside $`F\times N`$, always at nonunit labels. This proves (4) by (5).

## Why the count is exact

Apply (4) first to the partners of $`U\times Q`$. They are in $`F\times G`$ by (2), so $`D\ge |U||Q|>0`$. Some double count must therefore occur. Its two high input weights are distinct, so

```math
2C(1-aC)\lt1.
```

In particular $`a>44/125`$. Indeed $`2(1-a)(1-a+a^2)`$ is decreasing and exceeds one at $`44/125`$. This bound gives

```math
1-aC-M^2=a(2b-ab^2-C)
\ge a(3a-a^3-1)>0,
```

using $`b\ge a`$ and $`3(44/125)-(44/125)^3>1`$. Thus **every** low input has partner product greater than $`M^2`$. Exactly one partner label is a unit.

Let W be the number of low inputs in all rows F whose image is in V. These use W distinct pairs $`(i,h)\in F\times V`$, since two low inputs at one image would give $`b_h\lt 2C(1-aC)\lt1`$. None of these W images has two high inputs, since there are at most two inputs in total. All remaining low inputs have first partner weight one. Consequently

```math
|F||L|-W\ \le\ D\ \le\ |F||V|-W.
```

But $`|L|\ge |G|\ge |V|`$. Thus both inequalities are equalities, and

```math
L=G,\qquad |G|=|V|. \tag{7}
```

We need two consequences of equality.

- **Every unit image has two inputs in every row F.** The upper bound uses every pair in $`F\times V`$ for a double count or a low input. The lower bound accounts for all missing high images at nonunit labels. Thus a unit image with a low input also has a high input.
- **All pairs in R are accounted for.** By (5) and equality in (4) for the low inputs with first partner weight one, every element of R occurs in case 1 or case 3. In particular, if $`(p,k)\in U\times N`$ has partner $`(q,j)`$ with $`a_q\ne a`$, only case 3 is possible. Since all low weights are now b, this requires

```math
b_k=\frac{1-b-ab}{1-2ab}\lt\frac1{1+a}\lt\frac34. \tag{8}
```

The [second application](second.md) uses both consequences.

[Main proof](README.md) · [The equality case](paths.md)
