# Odd involution lengths can have two peaks

[Source and checks](ODD-AUDIT.md) · [Recomputation](check_odd.py) ·
[Issue #1683](https://github.com/1337isnot1337/solved-conjectures/issues/1683)

S. B. Hart and P. J. Rowley ask in
[Conjecture 6.2(ii), p. 18](https://eprints.bbk.ac.uk/id/eprint/49281/1/1-s2.0-S0022404922001864-main.pdf#page=18)
whether, in a finite Coxeter system $`(W,S)`$, the numbers

```math
o_j(W)=\#\{w\in W:w^2=1,\ \ell_S(w)=2j+1\},\qquad j=0,1,\ldots,
```

are weakly unimodal, meaning that they rise weakly up to a peak and
then fall weakly. Here $`\ell_S`$ is ordinary word length in the simple
reflections. The question includes reducible systems. The answer is **no**.

## A group of order 96

Use the Coxeter diagram with one edge labelled 6 and three isolated
vertices. Thus $`W=I_2(6)\times A_1^3`$ has order $`12\cdot 8=96`$.
Count the identity when forming
$`L_W(t)=\sum_{w^2=1}t^{\ell_S(w)}`$.
The length of a tuple is the sum of its lengths, by projecting words
to the factors and, in the other direction, concatenating shortest words.
The square condition also separates, so the polynomials multiply.

In the dihedral group of order 12 there are two alternating words at
each length 1 through 5 and one longest element at length 6.
The odd words are reflections. The words of lengths 2 and 4 are
rotations of orders 6 and 3, respectively, and the longest element
is the half-turn. Each isolated vertex contributes $`1+t`$. Hence

```math
L_W(t)=(1+2t+2t^3+2t^5+t^6)(1+t)^3,
\qquad (o_0,o_1,o_2,o_3,o_4)=(5,9,8,9,1).
```

The strict fall from 9 to 8 followed by a rise to 9 disproves (ii).
This argument is independent of the class question in (i) and of
every computation below.

## Size and scope of the obstruction

Write $`J_m=I_2(m)`$ for $`m\ge2`$, allowing
$`J_2=A_1^2,\ J_3=A_2,\ J_4=B_2`$.
We prove the following refinements.

1. Every finite Coxeter system is a direct factor of an example.
   Examples exist in every rank at least five.
2. Rank five is the least possible rank. Up to permutation of the
   factors the complete list of failures in that rank is

```math
\begin{gathered}
 F_4\times A_1,\qquad H_4\times A_1,\qquad H_3\times J_2,
 \\ B_3\times J_{2s}\ (s\ge6),\qquad H_3\times J_{2s}\ (s\ge9),
 \\ J_{2r}\times J_{2s}\times A_1\quad(1\le r,\ s\ge r+2).
\end{gathered}
```

3. Among systems of all ranks the unique smallest failure by group
   order, up to isomorphism of Coxeter systems, is $`J_6\times A_1^3`$.

All the examples here are reducible. The argument does not determine
whether the odd counts are unimodal for every irreducible system.

## Adjoining a dihedral factor

Put $`q=t^2`$ and write $`L_U(t)=E_U(q)+tO_U(q)`$, so the coefficients of
$`O_U`$ give the odd profile. For $`U\times V`$ the pair of polynomials is

```math
(E_U E_V+qO_U O_V,\ E_U O_V+O_U E_V).
```

In particular an odd profile of a product involves the even profiles
of the factors. Set $`[s]=1+q+\cdots+q^{s-1}`$. For $`m=2s+\epsilon`$,
$`\epsilon\in\{0,1\}`$, write $`E_m,O_m`$ for the pair for $`J_m`$. Then

```math
 L_{J_m}=1+2t[s]+t^m,\qquad
 E_m=1+(1-\epsilon)q^s,\qquad O_m=2[s]+\epsilon q^s.
```

Indeed, with simple reflections $`a,b`$ the rotation $`ab`$ has order $`m`$.
The two alternating words at each length $`1,\ldots,m-1`$, together with
the identity and the common alternating word of length $`m`$, exhaust
the group. One sees distinctness by writing even words as opposite
powers of $`ab`$ and odd words as powers times $`a`$. The two words first
coincide at length $`m`$. Reversal fixes the odd words and exchanges the
two even words below $`m`$. The longest element is self-inverse.

Given a factor $`U`$, abbreviate its pair by $`E,O`$ and form

```math
 A=2E+(1-q)O,\qquad B=(1-q)O-2E,\qquad C=-(1+q)E.
```

By the product rule,

```math
 (1-q)O_{U\times J_{2s}}=A+q^sB,\qquad
 (1-q)O_{U\times J_{2s+1}}=A+q^sC.
```

The coefficients on the left are first differences with zeros padded
at the ends. Failure of unimodality is equivalent to a negative
difference followed somewhere by a positive one.

Let $`U`$ have rank $`d\ge3`$ and longest element $`w_0`$ of length $`h`$.
Put $`k=\lceil h/2\rceil`$. The coefficient of $`q^k`$ in $`A`$ is

```math
 \begin{cases}
 -1 & \text{if }h\text{ is odd},
 \\ 2-g & \text{if }h\text{ is even},
 \end{cases}
 \qquad
 g=\#\{a\in S_U:w_0a=aw_0\}.
```

In fact $`w_0`$ is unique and self-inverse. Multiplication by it
complements length in $`h`$, so the elements of length $`h-1`$ are
exactly $`w_0a`$, one for each simple reflection. Such an element
squares to 1 precisely when $`a`$ commutes with $`w_0`$. These standard
longest-element facts also follow by counting the positive roots
sent negative, since $`w_0`$ interchanges positive and negative roots
(see [Gobet, Section 2.1.3](https://gobet.perso.math.cnrs.fr/hdr.pdf#page=30)).
Substitution in $`2E+O-qO`$ gives the displayed values.

Since $`\deg A\le k`$ and $`B(0)=d-2\gt 0`$, for every $`s\gt k`$ there is
a fall at $`k`$ and a rise at $`s`$ if $`h`$ is odd or $`g\ge3`$. This gives two constructions.

- Take $`U=A_1^{n-2}`$ for each $`n\ge5`$. All its generators commute
  with the longest element.
- For an arbitrary finite system $`V`$ take $`U=V\times A_1^3`$.
  At least the last three generators commute with the longest element.

These choices prove the first refinement. Only $`V\times A_1`$ is
needed for $`U`$ if $`V`$ has rank at least two and even longest length.

## Rank through five

Use the finite classification as listed in
[Hart–Rowley, Theorem 2.1](https://eprints.bbk.ac.uk/id/eprint/49281/1/1-s2.0-S0022404922001864-main.pdf#page=5).
Pair off any spare $`A_1`$ factors to make $`J_2`$ factors. In rank at
most five a product then has one of three forms.

- One irreducible of rank three or four, times $`A_1`$.
- One rank-three irreducible times $`J_m`$.
- One or two $`J_m`$ factors, possibly times one $`A_1`$.

The empty system poses no problem and $`A_1`$ has profile $`(1)`$.

### Irreducibles and a single extra vertex

Here are the small arrays used below, in increasing order of degree.
The notation $`4^{\times a}`$ means a run of $`a`$ fours. The final zero
at $`A_4`$ is harmless padding. The classical entries follow by
substitution in [Corollary 4.1](https://eprints.bbk.ac.uk/id/eprint/49281/1/1-s2.0-S0022404922001864-main.pdf#page=13)
of Hart–Rowley, retaining both recurrences in type D. The exceptional
entries are also in their [Tables 7 and 8](https://eprints.bbk.ac.uk/id/eprint/49281/1/1-s2.0-S0022404922001864-main.pdf#page=17).
The [orbit calculation](ODD-AUDIT.md) recomputes all of them directly.

| Type | Even counts including the identity | Odd counts |
| --- | --- | --- |
| $`A_3`$ | 1, 1, 1, 1 | 3, 2, 1 |
| $`B_3`$ | 1, 1, 2, 3, 3 | 3, 3, 2, 1, 1 |
| $`H_3`$ | 1, 1, 1, 2, 2, 3, 3, 3 | 3, 3, 3, 2, 2, 1, 1, 1 |
| $`A_4`$ | 1, 3, 4, 4, 3, 1 | 4, 3, 2, 1, 0 |
| $`B_4`$ | 1, 3, 6, 7, 10, 7, 6, 3, 1 | $`4^{\times 8}`$ |
| $`D_4`$ | 1, 3, 3, 6, 3, 3, 1 | $`4^{\times 6}`$ |
| $`F_4`$ | 1, 3, 5, 8, 13, 11, 10, 11, 13, 8, 5, 3, 1 | $`4^{\times 12}`$ |
| $`H_4`$ | first half and middle below, then reflect | $`4^{\times 30}`$ |
| $`A_5`$ | unused | 5, 5, 5, 5, 4, 3, 2, 1 |
| $`B_5`$ | unused | 5, 6, 8, 11, 15, 17, 20, 21, 19, 15, 12, 6, 1 |
| $`D_5`$ | unused | 5, 6, 7, 9, 11, 13, 11, 9, 6, 3 |

For $`H_4`$ the even coefficients in degrees 0 through 15 are

```math
 (1,3,5,7,9,11,14,18,18,18,19,21,23,25,23,22).
```

Degrees 16 through 30 repeat degrees 14 through 0 in that order.

Each odd column is unimodal. Adjoining $`A_1`$ gives $`E+O`$ by
componentwise addition, with missing terms taken as zero.
For $`A_3,B_3,H_3`$ this gives respectively $`(4,3,2,1)`$, five fours
and eight fours. For $`A_4,B_4,D_4`$ the results are

```math
 (5,6,6,5,3,1),\qquad (5,7,10,11,14,11,10,7,1),\qquad
 (5,7,7,10,7,7,1).
```

For $`F_4\times A_1`$, degrees 4 through 8 instead give
$`(17,15,14,15,17)`$. For $`H_4\times A_1`$, degrees 13 through 17
give $`(29,27,26,27,29)`$. Both fail.

### A rank-three irreducible times a dihedral group

Use the first-difference formula above. For $`U=A_3,B_3,H_3`$
the arrays for $`A`$ are, respectively,

```math
 (5,1,1,1),\qquad (5,2,3,5,6,-1),\qquad (5,2,2,3,4,5,6,6,-1).
```

In the same order the arrays for $`B`$ are

```math
 (1,-3,-3,-3),\qquad(1,-2,-5,-7,-6,-1),\qquad
 (1,-2,-2,-5,-4,-7,-6,-6,-1).
```

All entries of $`C`$ are nonpositive. Consequently when $`s\gt \deg A`$
the two summands have disjoint supports. A fall followed by a rise
occurs exactly for an even parameter $`2s`$ with $`U=B_3`$ or $`H_3`$.
This accounts for the cutoffs $`s\ge6`$ and $`s\ge9`$.

For completeness the table gives every overlap. In each row run
$`s`$ from 1 to $`\deg A`$. Add $`B`$ or $`C`$ shifted right by $`s`$
places to $`A`$ and list the pair
(last positive index, first negative index), counting from 0.
The final difference down to zero is included.

| Factor | Shifted array | Index pairs |
| --- | --- | --- |
| $`A_3`$ | $`B`$ | (1,2), (2,3), (3,4) |
| $`A_3`$ | $`C`$ | (0,2), (1,3), (2,4) |
| $`B_3`$ | $`B`$ | (2,4), (4,5), (4,5), (4,5), (4,6) |
| $`B_3`$ | $`C`$ | (4,5), (4,5), (4,5), (4,5), (4,5) |
| $`H_3`$ | $`B`$ | **(5,4)**, (6,7), (7,8), (7,8), (7,8), (7,8), (7,8), (7,9) |
| $`H_3`$ | $`C`$ | (6,8), (7,8), (7,8), (7,8), (7,8), (7,8), (7,8), (7,8) |

For example, $`A+qB`$ for $`H_3`$ starts with $`5,3,0,1,-1,1`$.
Only the bold pair has its first index larger, giving $`H_3\times J_2`$.

### Products made of rank-one and rank-two factors

The polynomial $`O_m`$ is nonincreasing in coefficients, as is
$`E_m+O_m=1+2[s]+q^s`$ for $`m=2s+\epsilon`$.
For two factors write $`m=2r+\epsilon,\ n=2s+\delta`$ with
$`1\le r\le s`$ and $`\epsilon,\delta\in\{0,1\}`$.
The odd profile for $`J_m\times J_n`$ is also nonincreasing.

- For two even parameters it is $`4[r+s]`$.
- For two odd parameters it is $`O_m+O_n`$.
- For one even $`2a`$ and one odd $`2b+1`$ it is
  $`2([a+b]+[b])+q^b+q^{a+b}`$. At each position with an extra
  unit a run of twos has just ended.

Adjoin one more $`A_1`$. The new odd profile has generating polynomial

```math
\begin{aligned}
P &=(E_m+O_m)(E_n+O_n)-(1-q)O_mO_n
 \\ &=4[r+s]+1+4q[r][s]+(1-2\epsilon)q^r+(1-2\delta)q^s
 \\ &\qquad +(1+2\epsilon+2\delta-\epsilon\delta)q^{r+s}
           +\epsilon\delta q^{r+s+1}.
\end{aligned}
```

Indeed, expand the first line using $`(1-q)[r]=1-q^r`$ and
$`[r]+q^r[s]=[r+s]`$. The coefficients in positions $`r`$ through $`s`$
are a constant $`4+4r`$ with just the two endpoint adjustments
$`1-2\epsilon,\ 1-2\delta`$. If $`r=s`$ both adjustments apply at once.

Before position $`r`$ the coefficients are 5 at position 0 and
$`4+4i`$ for $`1\le i\lt r`$. After position $`s`$ they are
$`4+4(r+s-i)`$ for $`s\lt i\lt r+s`$, then
$`1+2\epsilon+2\delta-\epsilon\delta`$ and $`\epsilon\delta`$.
Thus both flanks are monotone toward the middle and lie strictly
below it, even when $`r=1`$. There is a fall followed by a rise
exactly when both adjustments are positive and there is a position
strictly between them. This gives the final family
$`\epsilon=\delta=0,\ s\ge r+2`$ and completes the classification.

## Minimum order

In the final family the order is $`32rs`$, minimized uniquely at
$`(r,s)=(1,3)`$. The other families all exceed 96, using the
orders $`48,120,1152,14400`$ of $`B_3,H_3,F_4,H_4`$ respectively.

For the remaining ranks, every new simple generator added to a
standard parabolic subgroup at least doubles its order. Indeed the
subgroup is proper in the enlarged one. In the geometric representation
each previous generator acts trivially modulo the span of the previous
simple roots, whereas the new reflection negates the nonzero class of
its own root. Thus rank at least seven gives order at least 128.

In rank six any connected component on at least three vertices
contains a connected three-vertex subdiagram. The associated standard
parabolic has type $`A_3,B_3`$ or $`H_3`$ and hence order at least 24.
Adding three more generators gives order at least 192.
Otherwise each $`J_m`$ component costs a factor of $`m/2`$ in the
order relative to two isolated vertices. Starting from $`2^6=64`$,
only $`A_1^6`$ and $`A_1^4\times J_3`$ can have order at most 96.
Their odd counts are $`(6,20,6)`$ and $`(6,17,8,1)`$ respectively.
This proves the minimum-order assertion.
