# The size of a PA proof of numeral squaring with restricted successor joins

Research on <https://github.com/1337isnot1337/solved-conjectures/issues/2492>. The optimization in this note permits arbitrary numbers of lines. It does not decide whether a bounded number suffices in the absence of a size restriction.

## Results

Use [Kleene’s PA](https://www.cs.cornell.edu/courses/cs5860/2014fa/documents/Kleene-Introduction%20to%20Meta%20Mathematics-pg%2082.pdf), with $`\bar a=S^a0`$. Size is the total number of symbols in the sequence of proof lines, with terms written out in full. As usual, count a variable as one symbol. Count justifications through the following restriction.

When substituting at postulates 10, 11 and 13, record the unordered pair of positive lengths whenever two successor strings join. Namely, a string immediately above a replaced variable meets a string at the root of the replacement term. The successor substitution in 13 has replacement length one. For a proof $`\pi`$, let $`s(\pi)`$ be the least cardinality of a set of lengths that includes 1 and meets every recorded pair. Fix the justification of each line as part of the proof. A bound of $`k`$ lines implies $`s(\pi)\le k+1`$ since each use of 10 or 11 supplies at most one new replacement length.

Let $`m`$ be a positive integer and $`n=m^2`$. Consider the equation

```math
\bar m\cdot\bar m=\bar n .
```

**Fixed restriction.** For every fixed positive integer $`s`$, the minimum size of a proof with $`s(\pi)\le s`$ is

```math
\Theta_s\!\left(n^{\,1+1/(2^s-1)}\right).
```

**Linear size.** There are proofs of size $`O(n)`$ with $`s(\pi)\le \log_2\log_2 n+O(1)`$ as $`n`$ tends to infinity through squares. Conversely every family of proofs of size $`O(n)`$ has

```math
s(\pi)\ge (1-o(1))\log_2\log_2 n .
```

In particular this last lower bound, up to a subtraction of 1, applies to the number of lines in every such family. The upper bound on the number of lengths is not an upper bound on the number of lines.

## Lower bounds

Use the [path and determinant estimate](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/kreisel-kleene-pa/path-minors.md) with a chosen set of $`s=s(\pi)`$ lengths. Choose an increment from this set for each pair. Let $`D`$ contain $`1,m,n`$ and the two entries and sum in each pair, with nothing else. Put $`W=\sum_{d\in D}d`$. The [proof transformation](https://github.com/1337isnot1337/solved-conjectures/blob/0babaa0d27c93d90374780451a51c7bb4030d44c/research/kreisel-kleene-pa/labelled-successors.md) excludes any nonnegative integral direction with $`w_1=0`$ and $`w_n>0`$. Otherwise soundness gives $`(m+z w_m)^2=n+z w_n`$ for every natural $`z`$, which is impossible. Also $`W\le 2|\pi|+1+m+n`$ by counting the printed successors. The fixed-restriction lower bound follows from the first alternative in the path estimate.

For the linear-size lower bound we track the dependence on $`s`$. Here are the details to avoid treating a fixed-parameter bound as uniform. Use the notation of the path estimate. On a primitive ray of total height $`V`$ with $`r\le s`$ positive increments and target height $`q>0`$, the selected cycles have $`T\le2r V`$. The estimate of the squared displacements at stage $`j`$ gives at most

```math
(66r+82)T\beta_{j-1},
```

by the entering endpoint bound and $`E\le T\beta_{j-1}/2`$. The factor in the determinant recursion is therefore at most $`300r^3 V\beta_{j-1}/\beta_j^2`$. Thus for $`r\ge1`$

```math
\beta_r^{\,2^{r-1}}\le(300r^3 V)^{2^{r-1}-1},\qquad q^2\le2V\beta_r .
```

This includes $`r=1`$ since its only increment is 1. Consequently $`q\le(600s^3 V/q)^{2^s-1}`$, which holds also for $`r=0`$ since then $`q=1`$. By the weighted-average argument in that note at least half of $`n`$ comes from the rays with $`V/q\le2W/n`$. Each contributing generator has positive first coordinate, so their coefficients sum to at most 1. Hence

```math
n/2\le (1200s^3 W/n)^{2^s-1}.
```

For a family of linear size $`W/n`$ is bounded. If $`s\le\log_2\log_2 n`$, taking two logarithms gives $`\log_2\log_2 n\le s+o(\log_2\log_2 n)`$. If $`s`$ is larger, the conclusion already holds.

## Proofs using only joins that involve 1

Here are the details of the proof library used for the upper bounds. Call a position of a variable bare if it is not immediately below a successor. Set $`1=S0`$ and use the sublanguage with $`0,1,+,\cdot`$. All its variables are bare. Fixed universal theorems in this sublanguage can be instantiated with arbitrary closed terms without additional joins. We need only elementary semiring identities. We give details that ensure the *derivations* of these identities need no joins of two lengths greater than one.

First derive reflexivity from 18 and 16, taking $`a=x+0`$ and $`b=c=x`$ in 16. Symmetry and transitivity follow from 16 and reflexivity. Congruence in the left argument of addition follows by induction on the right argument using 18 for the base and 19 and 17 for the step. The following standard inductions then suffice.

* Prove $`0+y=y`$ and $`Sx+y=S(x+y)`$ by induction on $`y`$, using 18, 19 and successor congruence. For the second step, both sides at $`Sy`$ equal $`S(S(x+y))`$ by 19, the induction hypothesis and 17.
* For commutativity of addition induct on the right argument and use those two equations. Right congruence follows. Associativity follows by induction on the last argument, moving the added successor through each side with 19 and congruence.
* For congruence in the left argument of multiplication induct on the right argument and use 20, 21 and addition congruence. Prove $`0\cdot y=0`$ and $`Sx\cdot y=x\cdot y+y`$ by induction on $`y`$. For the latter step use $`(x\cdot y+y)+Sx=(x\cdot y+x)+Sy`$ by the addition laws. Commutativity of multiplication follows by induction on the right argument. This gives the other congruence law.
* For $`x(y+z)=xy+xz`$ induct on $`z`$. At a successor, 19 and 21 add $`x`$ to the old left side, and associativity of addition gives the same on the right. Associativity of multiplication follows by induction on the last argument using that distributive law. The unit law follows from 21, 20 and $`0+x=x`$.

These derivations use induction with parameters. To keep an equality hypothesis fixed in an induction on another variable, include it as the antecedent in the induction formula. Universal closure uses rule 9 with a fixed true antecedent and detachment. The displayed inductions need only instances of 17–21 and the indicated previously proved laws. In the universally closed laws to be instantiated, every run touching a variable has length at most one. Use fresh bound variables, so earlier substitutions introduce no new occurrences of variables still to be replaced. Instantiating equality, transitivity and congruence laws at bare variables introduces no join. The induction substitution itself can only join a run with length 1. This proves the required restriction without any general assumption of bounded-cost substitution of equals.

All subsequent fixed sublanguage identities obtained by rearranging and distributing a fixed number of terms can now be proved once with the same restriction. Their number of lines and size are absolute constants before instantiation. For constant-size logical combinations use the fixed propositional derivations from postulates 1–8.

## Short arithmetic with binary terms

Write $`B_0=0`$ and use the binary expansion of $`a>0`$ to form $`B_a`$ by starting with zero and applying

```math
D_0(u)=u\cdot(1+1),\qquad D_1(u)=u\cdot(1+1)+1
```

at the successive bits, most significant first. The variable occurs once, so $`B_a`$ has size $`O(1+\log(a+1))`$. There are proofs of

```math
 B_a+B_b=B_{a+b},\qquad B_a\cdot B_b=B_{ab}
```

of size $`O((1+\log(n+1))^3)`$ for $`a,b\le n`$ using only joins involving 1.

For addition, allow an incoming bit $`c`$ in $`B_a+B_b+c=B_{a+b+c}`$. When $`a+b>0`$, split off their last bits $`i,j`$, writing the two inputs as $`D_i(B_{\lfloor a/2\rfloor}),D_j(B_{\lfloor b/2\rfloor})`$. For a zero input use the fixed equality $`0=D_0(0)`$. Put $`i+j+c=2e+f`$ with bits $`e,f`$. Use the fixed identity

```math
 D_i(u)+D_j(v)+c=D_f(u+v+e)
```

and the smaller addition with carry $`e`$. At two zero inputs use the two fixed base equations. Remove a final added zero by 18. Each level uses a constant number of lines of logarithmic size. For multiplication split off the last bit of the second argument. Use $`uD_0(v)=D_0(uv)`$ and $`uD_1(v)=D_0(uv)+u`$, the preceding product and at most one binary addition, allowing intermediate numbers up to $`2(n+1)^2`$. Use $`D_0(0)=0`$ where needed. This takes a logarithmic number of levels, giving the asserted bound. Only fixed contexts are used to replace equals.

## Converting to unary numerals

For positive $`a,b`$ we can prove

```math
\bar a+\bar b=\overline{a+b}
```

with $`O(1)`$ lines, $`O(a+b)`$ symbols and only the additional pairs $`\{1,a\},\{a,b\}`$. Prove $`S^a x=\bar a+x`$ by induction. The base follows from 18. At the step use 17 on the old equality and then 19, observing that $`S^a(Sx)`$ is literally $`S(S^a x)`$. Both 17 and the induction substitution yield at most the first pair. Generalize and substitute $`\bar b`$ to get the second pair. For $`a=0`$ use the fixed left zero law.

Choose integers $`r_i\ge2`$, $`1\le i\le s`$, and define

```math
b_1=1,\qquad b_{i+1}=r_i b_i,\qquad N=b_{s+1}\ge n .
```

The allowed set is $`\{b_1,\ldots,b_s\}`$. Build proofs $`B_c=\bar c`$ for each of the places $`c=b_i`$, and also for $`c=m,n`$. Start with the fixed proofs for 0 and 1. Whenever $`B_a=\bar a`$ and $`B_{b_i}=\bar b_i`$ are available, combine the binary and unary additions and use congruence and transitivity to prove $`B_{a+b_i}=\overline{a+b_i}`$. Only the pair $`\{a,b_i\}`$ can require a length besides 1. For $`a+b_i\le N`$ this costs

```math
O\!\left(a+b_i+(1+\log N)^3\right)
```

symbols. There is no need to repeat the derivations of earlier lines.

To make the successive places, add the current place to itself repeatedly until reaching the next. For either target, start at zero and add the places one copy at a time in increasing order of place, with multiplicities given by mixed-radix expansion. If the target is $`N`$, use $`r_s`$ copies of the last place. At a given place each of these three computations takes at most $`r_i`$ additions and reaches at most $`b_{i+1}`$. This last bound uses the order of the digits. Thus the conversions together with the binary proof $`B_m\cdot B_m=B_n`$ and the final congruence steps cost

```math
O\!\left(
   \sum_{i=1}^s b_i r_i^2+
   (1+\log N)^3\sum_{i=1}^s r_i
\right).
```

The bound includes the last printed equation since $`n\le N\le b_s r_s^2`$.

### Fixed number of lengths

For $`n\ge2`$ choose

```math
r_i=\left\lceil n^{2^{s-i}/(2^s-1)}\right\rceil.
```

Then $`n\le N\le 2^s n`$. The sum of the exponents for the preceding places and twice the exponent for the current radix equals $`2^s/(2^s-1)`$. Hence every $`b_i r_i^2`$ is $`O_s(n^{2^s/(2^s-1)})`$, whereas each $`r_i`$ is $`O_s(n^{2^{s-1}/(2^s-1)})`$. The logarithmic overhead is absorbed, as required.

### Linear total size

Choose radices starting at the most significant end. The first is 16. When $`h\ge1`$ have been chosen, take the next to be $`2^{2^h+1}`$. The product of the first $`h`$ in this order is

```math
P_h=2^{\,2^h+h+1}
```

by induction. Stop at the least $`s`$ with $`P_s\ge n`$. For $`n>16`$, reduce the last radix if necessary to $`\lceil n/P_{s-1}\rceil`$. This is at least 2 and ensures $`n\le N\lt2n`$. Use these radices in reverse order as $`r_1,\ldots,r_s`$.

Now $`b_i r_i^2/N`$ is $`r_i`$ divided by the product of the more significant radices. This is 16 at the leading place, and at most $`2^{-h}`$ at a place with $`h\ge1`$ more significant places. So the first sum in the cost is at most $`17N`$. In particular $`r_i\le\sqrt{17N}`$. Since $`s=\log_2\log_2 n+O(1)`$, the second term of the cost is $`o(n)`$. This proves the linear-size assertion.

Thus a set meeting the joins can be much smaller than the number of addition steps. In these upper bounds one builds many successive sums using the same place. They do not furnish bounded-line proofs of all numeral products.

## Independent written review

Session 27 checked the draft with SHA-256 `d64c7732fcb28f7d5d0ed89f3f314baad4e31e7ed56f4118fe38ada9521d850c` and Kleene’s postulates on 27 December 2026. This section was appended after review.

> I found no mathematical gap in the size bounds as stated.
>
> * The displayed target is a closed equation whose three relevant unary runs are present from the outset. No extra formula-template joins are needed to apply the earlier label transformation. The two summands of a join are charged by the printed combined run, and recording its total as well accounts for the factor two. The resulting polynomial identity for all natural z is impossible for a positive target weight, including the case of zero input weight.
> * The displacement estimate is bounded by (66r+82)T times the preceding length. With the cofactor multiplier at most r and T at most 2rV, the determinant factor has constant at most 296r³ before rounding up. The power bound follows first with r, then with s, since V/q is at least one. The weighted-ray argument and taking two logarithms yield the claimed parameter-dependent lower estimate.
> * Axioms 14–21 are fixed formulas. Universal closure by 9 and detachment followed by 10 supplies their needed instances. In the fixed semiring library one can separate simultaneously substituted variable names from the variables of the inserted terms. The stated inductions use one-successor substitutions, and equality transitivity and congruence can subsequently be instantiated at bare variables. In the unary addition proof the step uses literally the same string of a+1 successors on both sides of the conversion, with (1,a) allowed. The only potential new large pair is (a,b) in the final numeral substitution. The written length of this derivation is linear in a+b.
> * Each binary constructor uses its argument once. The carry recurrence and product-with-last-bit recurrence use bounded contexts per step, with logarithmic intermediate term lengths. They give the stated cubic logarithmic size bound including zero operands. Reusing previous proof lines leaves only the new conversions and fixed-context instances to pay for. Lower-to-higher place order bounds the partial unary numbers by the next place, also for the endpoint N using the last radix many copies.
> * Ceiling the fixed radices preserves the power exponents up to constants depending on s. In the linear-size construction the ratio of the next radix to the product of the h more significant ones is 2^(-h), and reducing the least significant radix only decreases that ratio. The leading contribution 16 and this geometric tail give at most 17N. The remaining logarithmic overhead is sublinear.
>
> This review assumes the earlier proof transformation and my prior check of the path and determinant estimate. I did not formalize the arguments, check priority or review a resolution of the unrestricted Kreisel question. A bound on the number of lengths does not give a bound on the number of lines.
