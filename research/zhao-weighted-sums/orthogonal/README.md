# A digit construction and its sharp exponent for Zhao's question

[Original target](../README.md) · [Source comparison and checks](audit.md) · [Issue 1715](https://github.com/1337isnot1337/solved-conjectures/issues/1715)

**Partial theorem for [Zhao's question in Green's comments on Problem 16](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=11).**
There is an absolute $`C`$ such that, for every sufficiently large $`N`$,
one can take at least

```math
N^{\log 2/\log 14}\exp(-C\sqrt{\log N})
```

integers in $`[1,N]`$ with only trivial solutions to

```math
x+2y+3z=x'+2y'+3z'.
```

The new exponent is about $`0.263`$. This improves on the
[prior fourth-moment exponent](../audit.md#prior-bound-from-coding-theory)
$`1/4`$. The target $`1/3`$ remains open. We also prove that the
exponent here cannot be improved while retaining the base-seven
block in the precise model of Section 3, even with arbitrary
supplementary labels and arbitrary thinning of its words.

## 1. More general weights

Take distinct coprime positive integers $`a,b`$ and put $`c=a+b`$.
For the form $`ax+by+cz`$, triviality means equality of the total
coefficient at each input value on both sides. Equivalently the
ordered triples are identical or have the forms $`(u,u,v)`$ and
$`(v,v,u)`$. Indeed the only two different subsets of weights
of equal sum are the first two together and the third alone.

For any fixed integer $`2\le s`$ with $`2(s-1)\lt c`$ put

```math
Q=2c(s-1)+1,\qquad
\beta=\frac{\log s}{\log(Qs)} .
```

We construct an admissible set of size at least
$`N^\beta\exp(-O_{a,b}(\sqrt{\log N}))`$.
For Zhao take $`a=1,b=2,s=2,Q=7`$. In general one can take
$`s=\lceil c/2\rceil`$, giving exponents tending to $`1/3`$ as
$`c`$ grows. The constants and the threshold on $`N`$ may depend
on the weights. This limiting statement alone has no implication
for reaching $`1/3`$ at any fixed weights.

### A progression-free layer

For large $`M`$ there is a set $`T\subseteq[0,M)`$ of integers with

```math
|T|\ge M\exp(-O_c(\sqrt{\log M})),\qquad
u,v,w\in T,\quad au+bv=cw\quad\Longrightarrow\quad u=v=w .
```

For completeness take $`d=\lfloor\sqrt{\log M}\rfloor`$,
$`B=\lfloor M^{1/d}\rfloor`$ and base-$`B`$ digits from zero to
$`L-1`$ where $`L=\lfloor B/c\rfloor`$. Keep the most frequent
squared Euclidean norm of the $`d`$ digits. The count is at least
$`L^d/(1+dL^2)`$, giving the bound since $`L\ge M^{1/d}/(4c)`$
for large $`M`$. Both sides of the relation are carry-free.
In the digit vectors a strict convex combination of two different
points on a sphere has smaller norm. This is Behrend's argument.

## 2. Separating the exchanges

Use $`M=s^m`$, the set $`T`$ above, and a prime $`cM\lt p\lt2cM`$
by Bertrand's postulate, taking $`m`$ large enough that $`M>2c`$.
For $`t\in T`$ write $`t=\sum_{j=0}^{m-1}t_j s^j`$ with ordinary
digits in $`[0,s-1]`$. Set

```math
P(t)=\sum_{j=0}^{m-1}t_j Q^j,\qquad
E(t)=1+P(t)+Q^m(t^2\bmod p),
```

using the least nonnegative remainder. The encodings are distinct
and lie in $`[1,Q^m p]`$.

Suppose two encoded triples have equal weighted sums. Use
$`x,y,z,x',y',z'`$ for their **parameters**. Cancel the common
translation. The first blocks give equal integer sums since the
weighted digit sums are in $`[0,Q-1]`$. Thus for each digit

```math
a d_1+b d_2=c d_3,\qquad
(d_1,d_2,d_3)=(x_j-x'_j,\ y_j-y'_j,\ z'_j-z_j).
```

Since $`a`$ is coprime to $`c`$, we have $`c\mid d_1-d_2`$.
But $`|d_1-d_2|\le 2(s-1)\lt c`$, so all three differences agree.
In the original base $`s`$ we obtain the exact integer equality

```math
x-x'=y-y'=z'-z=D .
```

This step permits coordinate exchanges that can differ from one
digit to another. Subtract the equal first blocks and divide by
$`Q^m`$. Reducing the remaining equality modulo $`p`$ gives

```math
\begin{aligned}
0 &\equiv a(x^2-x'^2)+b(y^2-y'^2)+c(z^2-z'^2)
\\ & = 2D(ax'+by'-cz) \pmod p .
\end{aligned}
```

The quadratic terms in $`D`$ cancel because $`a+b=c`$.
If $`D=0`$ the triples are identical. Otherwise $`0\lt|D|\lt p`$
and the prime is odd. Since
$`|ax'+by'-cz|\le c(M-1)\lt p`$, the second
factor $`ax'+by'-cz`$ vanishes as an integer. Thus
$`x'=y'=z`$ by the layer property and $`x=y=z'`$ by the common
difference. This is the permitted exchange.

Finally take $`m=\lfloor\log(N/(2c))/\log(Qs)\rfloor`$.
Then $`Q^mp\le N`$ and $`M`$ is at least a constant times
$`N^\beta`$, proving the assertion for all large $`N`$.

## 3. The cost of any second label in this model

Keep $`s,Q,m`$ fixed as above. Take **any** subset $`S`$ of the
$`s^m`$ words and any label map $`L:S\to\{0,\ldots,H-1\}`$.
Require that simultaneous equality of the two weighted sums in
$`P`$ and in $`L`$ implies triviality. This includes all encodings
$`1+P+Q^m L`$ and measures the product of the two block sizes
$`Q^m H`$. We claim

```math
|S|\le O_s(1)(Q^m H)^\beta.
\tag{1}
```

Thus even optimizing the subset and the entire second block cannot
give a larger exponent in this model.

Write $`K=|S|`$ and assume $`K\ge2`$. Every nonzero ordered
difference of the pairs $`(P(t),L(t))`$ occurs just once. Indeed
if the differences for $`(u,v)`$ and $`(u',v')`$ agree, then
the triples $`(u,u,v')`$ and $`(u',u',v)`$ have equal weighted
sums in both coordinates. Triviality and a nonzero difference
force $`u=u',v=v'`$.

Choose $`j=\lfloor\log_s(K/2)\rfloor`$ and group the words
according to their first $`j`$ digits. There are at most
$`s^j\le K/2`$ groups. If the sizes are $`n_i`$, Cauchy–Schwarz gives

```math
\sum_i n_i(n_i-1)\ge K^2/s^j-K\ge K .
```

All these ordered differences have at most $`(2s-1)^{m-j}`$
first-block values, by counting differences in the remaining
digits. For the second label there are at most $`2H-1`$ values.
Consequently

```math
K\le 2H(2s-1)^{m-j}.
```

Set $`r=\log_s(2s-1)`$. Since $`s^j>K/(2s)`$, we get
$`H\gg_s K^{1+r}/(2s-1)^m`$. Now $`Q\ge2s-1`$ and $`s^m\ge K`$,
so

```math
Q^mH\gg_s K^{1+r}
 \left(\frac Q{2s-1}\right)^m
 \ge K^{1+\log_s Q}.
```

This proves (1). It gives no improved upper bound for Zhao's
unrestricted question.

## 4. A family in every number of variables

For each fixed $`h\ge3`$ take the weights

```math
1,2,4,\ldots,2^{h-2},\quad c=2^{h-1}-1 .
```

The same argument gives exponent

```math
\frac{1}{1+\log_2(2^h-1)}>\frac1{h+1}
```

with a factor $`\exp(-O_h(\sqrt{\log N}))`$. The counting exponent
for this form is $`1/h`$. Again the only ambiguity allowed by equal
total weights is exchanging all the first $`h-1`$ inputs, when
identical, with the last. This follows from uniqueness of binary
expansion and the total of the first weights being $`c`$.

Take binary digits, $`Q=2c+1`$, and the same prime and encoding as
in Section 2. Use the layer in Section 1 for the positive weighted
average with first weights $`w_i=2^{i-1}`$, $`1\le i\le h-1`$.
The proof is unchanged since the weights sum to $`c`$ and the
sphere is strictly convex. For a first-block collision at one digit,
the sum of the first weighted bits is in $`[0,c]`$ on both sides.
If the last bits agree, binary uniqueness gives identical first
bits. If they differ, the two sums must be zero and $`c`$, so all
first bits change by the same signed unit and the last by its
negative.

Thus $`x_i-x_i'=z'-z=D`$ for all the first inputs and the last
input $`z`$. The final square comparison reduces to

```math
2D\left(\sum_{i=1}^{h-1}w_i x_i'-cz\right)\equiv0\pmod p,
```

giving triviality as before. Section 3 also applies since equal
ordered differences again yield a collision by making the first
inputs identical on each side. Thus the exponent is sharp with
this fixed digit block too.
