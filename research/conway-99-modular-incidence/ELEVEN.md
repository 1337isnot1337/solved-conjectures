# Entry restrictions on short labels in the positive eigenspace

[Issue #1352](https://github.com/1337isnot1337/solved-conjectures/issues/1352) · [Projection notation](PROJECTIONS.md) · [Exact arithmetic](check_eleven.py) · [Overlap and scope](SOURCES.md)

Assume a graph with parameters $`(99,14,1,2)`$. Write $`A`$ for adjacency. A label of charge $`a`$ and cost $`t`$ is an integer column $`b`$ with

```math
Ab=3b+a\mathbf1,\qquad b^\mathsf T b=t.
```

Then $`\sum b_i=9a`$. The result below uses **positive** eigenspace labels. The charges and costs here differ from those in the negative eigenspace.

**Prior count.** The unrestricted shell identity at the end of Section 2, its numerical consequence of 466 additional labels and the projective averaging in Section 4 appear in [c9912's first note in PR #1966](https://github.com/1337isnot1337/solved-conjectures/blob/d09b69c8e2a16bfca1759a0d15a6fa48f986c95a/research/conway-99-positive-glue/README.md). The single polynomial below supplies a direct arithmetic check on that row. Section 3 refines the count by removing the forced translations. The two bounds count overlapping sets and must not be added.

**Theorem.** At least 466 distinct labels occur across the following three rows. In fact the bound holds separately in every extension defined in Section 1, counting only the labels belonging to that extension.

| Charge | Cost | Allowed entries | Number of entries in $`\{-1,2\}`$ |
| --- | --- | --- | --- |
| 1 | 25 | $`-1,0,1,2`$ | 8 |
| 2 | 30 | $`-1,0,1,2`$ | 6 |
| 5 | 51 | $`-1,0,1,2`$ | 3 |

Let $`L_1,L_2,L_5`$ count these three rows in a fixed extension. Let $`N_{a,t}`$ count all its labels of charge $`a`$ and cost $`t`$ with no entry restriction, counting both signs at charge zero. Then

```math
L_1+3L_2+L_5
=1396+36N_{0,14}+2N_{3,29}+5N_{4,36}+N_{0,28}.
```

In particular the table omits all 99 columns of $`4I+A`$. The identity needs no automorphism or hypothesis on the translated minimum in the negative eigenspace. It leaves existence open.

## 1. The extensions and the eleven classes

Use [Davis's positive projection](https://github.com/1337isnot1337/conway-99/blob/483b97d5f3799a25b64244ab7a628b11eacfd485/research/eigenlattices/positive_lattice.md) and [Zhang's complementary lattice, Sections 1–2](https://github.com/mxym/math/blob/3dda7ecbdc9639507fc3509affe1b80912d5db46/research/conway-99/complementary-rank56/README.md). Put $`v_i=Y_+e_i`$ and $`M=\langle v_i-v_j\rangle_{\mathbb Z}`$. The Gram matrix of the marks is $`4I+A-2J/11`$, and their frame operator on the positive eigenspace is seven times the identity. Here and below lengths mean squared lengths. By the cited determinant calculation, $`M`$ is even of rank 54 with determinant $`11\cdot 7^{54-r}`$ and elementary seven-part, where $`r`$ is the Seidel rank at seven. Each $`v_i`$ lies in $`M^*`$ and generates its order-eleven quotient component. Indeed

```math
11v_i=\sum_{j\sim i}(v_i-v_j),\qquad v_i^2=42/11.
```

Adjoin the binary lattice $`K`$ on $`e,f`$ of Gram matrix $`\left(\begin{smallmatrix}2&1\\1&6\end{smallmatrix}\right)`$. Glue by $`(v_i,k)`$ with $`k=(2f-e)/11`$. Its length is four since $`k^2=2/11`$. This even rank-56 lattice has only the seven-part $`V`$ of the discriminant of $`M`$. It is a split quadratic space of dimension $`2m=54-r`$ over $`\mathbb F_7`$. In fact the normalized Gauss sum is one by [Milgram's formula](https://arxiv.org/pdf/1705.04572). A hyperbolic plane contributes one and an anisotropic plane contributes minus one, by summing the character of the product or the finite-field norm. The remaining ranks $`36,38,40,42`$ give $`m=9,8,7,6`$ respectively.

Choose **any** maximal totally isotropic subspace $`H`$ of $`V`$. Extending $`M`$ by $`H`$ gives an even lattice $`U`$ of determinant eleven. Gluing $`U`$ to $`K`$ by the same mark gives an even unimodular lattice $`T`$, since $`H`$ has dimension $`m`$ and pairs trivially with the eleven-part.

A label belongs to the extension if $`y=Y_+ b/7`$ lies in $`U^*`$. Equivalently the seven-class of $`y\in M^*`$ belongs to $`H^\perp=H`$. Every label has

```math
(y,v_i)=b_i-a/11,\qquad y^2=(t-9a^2/11)/7.
```

Conversely every $`y\in U^*`$ arises uniquely in this way with $`-5\le a\le5`$. Its evaluations differ by integers, have denominator dividing eleven and sum to zero. They are a positive eigenfunction, so adding $`a/11`$ to each gives the required label. Tightness recovers $`y`$.

For $`z\in K^*`$ write $`p=(z,e)`$ and $`s=(z,2f-e)`$. These are arbitrary integers of the same parity. Pairing with the glue vector shows that $`(y,z)\in T`$ exactly when $`s\equiv a\bmod 11`$. The length equation at $`n`$ is

```math
22n=(22t-18a^2)/7+11p^2+s^2.
```

## 2. A degree-six identity

Use the polynomial $`F=p^2(s^2-1)(s^2-9)`$ on the full space. On length six most auxiliary coordinates of small absolute value drop out. We compute its sum there from lengths zero, two and four.

For homogeneous harmonic $`P`$ of degree $`d`$, let $`Q_n(P)`$ denote its sum on length $`n`$ of $`T`$. By [weighted theta modularity](https://www.math.rwth-aachen.de/~Gabriele.Nebe/papers/venklat.pdf#page=8) the theta series has weight $`28+d`$ and is cuspidal for $`d>0`$. With $`q`$ indexed by half-length, the coefficients through $`q^3`$ give the following table for $`Q_6=c_0Q_0+c_2Q_2+c_4Q_4`$.

| $d$ | $`c_0`$ | $`c_2`$ | $`c_4`$ |
| --- | ---: | ---: | ---: |
| 0 | 15590400 | 151740 | 192 |
| 2 | 0 | −99180 | −552 |
| 4 | 0 | 50220 | 432 |
| 6 | 0 | −22140 | −312 |

For these weights a triangular basis consists of $`\Delta^j E_4^u E_6^v`$ with $`12j+4u+6v=28+d`$, $`v\in\{0,1\}`$, $`0\le j\le2`$, omitting $`j=0`$ for positive degree. This gives the table directly.

For clarity, the transfer to a homogeneous polynomial $`G`$ of degree $`D=2,4,6`$ uses the unique decomposition into terms $`\|x\|^{2j}P_{D-2j}`$ with the $`P`$ harmonic. Use $`\mathcal D`$ for the Laplacian. On functions of $`p,s`$ it equals $`2\partial_p^2+22\partial_s^2`$. On the term of radial exponent $`j`$, applying it $`i\le j`$ times lowers $`j`$ to $`j-i`$ and multiplies by

```math
B(D,j,i)=\prod_{h=j-i+1}^j 2h(56+2(D-2j)+2h-2).
```

For $`n=0,2,4`$ solve successively in $`j`$ for $`w_{D,n,i}`$ by

```math
\sum_{i=0}^j w_{D,n,i} B(D,j,i)n^{j-i}
=6^j c_n(D-2j),
\qquad 0\le j\le D/2,
```

taking $`0^0=1`$. The sum of $`G`$ at length six equals the sum over $`n=0,2,4`$ of $`\sum_i w_{D,n,i}Q_n(\mathcal D^i G)`$. This follows on each harmonic term by the table and hence by linearity.

Apply this to the three homogeneous parts of $`F`$ and subtract its length-six sum. For each length $`n`$, enumerate $`11p^2+s^2\le22n`$ with the parity above, take the centered charge congruent to $`s`$ and solve the length equation for $`t`$. Keep nonnegative charges, doubling the contribution at positive charge by negation. Drop $`t\lt 9a`$, nonzero neutral costs below twelve and $`(a,t)=(1,11)`$. Section 3 justifies the exclusions. The [arithmetic checker](check_eleven.py) gives these coefficients of $`N_{a,t}`$. All other coefficients vanish.

| $`(a,t)`$ | 0 | 2 | 4 | 6 |
| --- | ---: | ---: | ---: | ---: |
| (0,0) | 4216320 | −1562112 | 0 | −53760 |
| (0,14) | 0 | 115632 | −28080 | 0 |
| (3,29) | 0 | 0 | 4608 | 0 |
| (4,36) | 0 | 0 | 17040 | −9360 |
| (1,25) | 0 | 0 | −1536 | 0 |
| (2,30) | 0 | 0 | −4848 | 240 |
| (0,28) | 0 | 0 | 1608 | −72 |
| (5,51) | 0 | 0 | 0 | −1536 |

Sum each row, divide by 1536 and use $`N_{0,0}=1`$. The resulting identity is

```math
N_{1,25}+3N_{2,30}+N_{5,51}
=1693+57N_{0,14}+3N_{3,29}+5N_{4,36}+N_{0,28}.
```

## 3. Removing forced labels

Always $`t\ge9|a|`$ and $`\sum_i b_i(b_i-1)=t-9a`$. For $`d_i=(4I+A)e_i`$ we have $`d_i^2=30`$, $`b^\mathsf T d_i=7b_i+a`$. Adding $`h d_i`$ adds $`h v_i`$ to $`y`$, preserving membership in every extension. In particular, for $`h=\pm1`$, the triple of charge, cost and entry at $`i`$ changes by

```math
(a,t,x)\longmapsto(a+2h,t+30+2h(7x+a),x+4h).
```

The short exclusions used above are those of the [positive dual dictionary](https://github.com/mxym/math/blob/3dda7ecbdc9639507fc3509affe1b80912d5db46/research/conway-99/complementary-rank56/README.md). For neutral costs up to fourteen an entry of magnitude at least two would, after orienting and subtracting $`d_i`$, give charge minus two with cost at most sixteen. Thus there are equally many positive and negative units. Each sign induces minimum degree three. This takes at least six sites per sign. Four would require a four-clique. On five sites a degree-four vertex would have its neighbors paired, leaving them degree at most two, and a cubic graph on five sites is impossible. For $`(1,11)`$ exactly one entry is $`-1`$ or 2 with all others binary. The first would require neighbor sum $`-2`$. In the second case all fourteen neighbors would have to be nonzero because a zero site has neighbor sum one. Only seven singletons are available.

Now count the omitted labels exactly.

* At $`(2,30)`$ entries below $`-2`$ are impossible by adding $`d_i`$. An entry $`-2`$ would give a charge-four cost-36 field with a 2, whereas all its entries are binary. For a positive entry at least three, subtraction gives a neutral label of cost 14 at three, zero at four and negative above four. Four gives precisely the 99 marks. A three gives a neutral root label with entry $`-1`$ there. There cannot be a second three since the translated label would have magnitude at least two at that other site. Conversely every neutral cost-14 label has seven negative sites. Adding the mark at any one gives a three and reverses the operation. Hence $`N_{2,30}=99+7N_{0,14}+L_2`$.
* At $`(1,25)`$ an entry below $`-2`$ gives charge three with cost below 27 by addition. An entry at least three gives charge minus one with cost eleven or negative by subtraction. Two entries equal to $`-2`$ would leave room for at most two further negative units since the total excess $`t-9a`$ is sixteen. Neither doubled negative could then see its required sum $`-5`$. A single $`-2`$ maps by addition to $`(3,29)`$ with entry 2.
* At $`(5,51)`$ the excess is six. Either all entries are in the displayed range, or exactly one is 3 or $`-2`$ and all others binary. A $`-2`$ would require neighbor sum $`-1`$. A three maps by subtraction to $`(3,29)`$ with entry $`-1`$.

In $`(3,29)`$ the excess is two, giving exactly one 2 or $`-1`$. These two cases reverse the last two translations without choices. Therefore $`N_{1,25}+N_{5,51}=L_1+L_5+N_{3,29}`$. Substitution proves the theorem. The exception counts in its table are half of $`t-9a`$.

## 4. Simultaneous restrictions on every singular point

The count identity also controls which labels can occur together in different extensions. For each of the populations below, lift the restriction to one extension and group the actual labels by their class in $`V`$. All their classes are singular because $`y^2=(11t-9a^2)/77`$ and $`7\mid11t-9a^2`$ for these types. More explicitly, their half-norms have no denominator at seven, and the eleven-component of the discriminant form contributes no seven-denominator.

Define the signed count

```math
f=L_1+3L_2+L_5-36N_{0,14}-2N_{3,29}-5N_{4,36}-N_{0,28}.
```

Use $`f_0`$ for the contribution at zero class and $`f_P`$ for that on the nonzero vectors of each singular projective point $`P`$. Set $`c=1396-f_0`$. Each maximal singular $`H`$ satisfies $`\sum_{P\subset H} f_P=c`$. Consequently

```math
\sum_P f_P=(7^{m-1}+1)c,\qquad
\sum_{Q\not\perp P} f_Q=7^{m-2}(6c+f_P)
```

for **every** singular point $`P`$, whether occupied or empty.

To see this, in split dimension $`2m`$ the number of singular points is $`(7^{m-1}+1)(7^m-1)/6`$. Count nonzero pairs of $m$-vectors with dot product zero and divide by six. Each maximal singular subspace contains $`(7^m-1)/6`$ points. Uniform incidence follows from the isometry of hyperbolic bases. This proves the first formula by averaging. For the second, average just over subspaces through $`P`$. In the split quotient $`P^\perp/P`$ of dimension $`2m-2`$, the probability of including any specified point is $`1/(7^{m-2}+1)`$. Thus

```math
c=f_P+\frac{\sum_{Q\perp P,\ Q\ne P} f_Q}{7^{m-2}+1}.
```

Subtract from the first total to get the stated formula. In particular every nonorthogonal sum is divisible by at least $`7^4`$ across the four remaining ranks.

For the unsigned population $`L=L_1+L_2+L_5`$ on the whole graph and its contribution $`L_0`$ at zero class, the same averaging gives

```math
L\ge L_0+(7^{m-1}+1)\max(0,466-L_0).
```

We have no bound forcing $`L_0\lt466`$. These identities alone neither construct a graph nor eliminate all populations.
