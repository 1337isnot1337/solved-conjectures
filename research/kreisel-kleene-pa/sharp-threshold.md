# The growth threshold for the universal conclusion

Research on <https://github.com/1337isnot1337/solved-conjectures/issues/2492> in [Kleene’s PA](https://www.cs.cornell.edu/courses/cs5860/2014fa/documents/Kleene-Introduction%20to%20Meta%20Mathematics-pg%2082.pdf). Throughout this note assume that PA is consistent.

The restriction in this result counts lengths of successor strings used in substitutions. It permits an unbounded number of proof lines. The threshold is exact for this restriction. Whether a fixed number of lines suffices in Kreisel’s problem is still open.

## Statement

Use the [recording convention](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/kreisel-kleene-pa/join-product.md) for proofs of $`A(\bar n)`$ with their justifications, including the pairs for the fixed formula $`A`$. Here $`\bar n=S^n0`$. Let $`s(\pi)`$ be the minimum cardinality of a set containing 1 and meeting every recorded pair. Size $`|\pi|`$ counts all symbols in all lines with no sharing within a line and with each variable counting as one symbol.

For fixed $`s\ge1`$ put

```math
G_1(n)=n^2,\qquad
G_s(n)=n(\log n)^{1/(2^{s-1}-1)}\quad(s\ge2).
```

1. If each instance of a fixed formula with one free variable has a proof $`\pi_n`$ with $`s(\pi_n)\le s`$ and $`|\pi_n|=o(G_s(n))`$, then PA proves its universal closure.
2. There is a **single** formula $`A(x)`$ for which PA does not prove the universal closure, but for each fixed $`s`$ the instances have proofs with $`s(\pi_n)\le s`$ and $`|\pi_n|=O_s(G_s(n))`$. For $`s=1`$ one can use $`O(n)`$ lines. For each $`s\ge2`$ the same size bound can be achieved with

```math
O_s\!\left((\log n)^{2^{s-2}/(2^{s-1}-1)}\right)
```

lines.

There is also a threshold at linear size. For each fixed $`\epsilon>0`$, linear-size proofs of all instances with

```math
s(\pi_n)\le (1-\epsilon)\log_2\log_2\log_2 n
```

for all sufficiently large $`n`$ imply the universal closure. The same exceptional formula $`A`$ has linear-size proofs with $`s(\pi_n)\le\log_2\log_2\log_2 n+O(1)`$. If the restriction on lengths is dropped, it has linear-size proofs with just $`O(\log\log n)`$ lines.

## Why smaller proofs give the universal closure

The fixed-parameter assertion is the [path and determinant estimate](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/kreisel-kleene-pa/path-minors.md), since $`W\le2|\pi_n|+O_A(n+1)`$. For the varying parameter take $`s=s(\pi_n)`$. Linear size gives $`W/n\le C`$ for a constant. In the cone decomposition from that estimate, at least half the total target height comes from primitive rays with total height $`V`$ and target $`q>0`$ satisfying $`V/q\le 2C`$. By the [bound with constants](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/kreisel-kleene-pa/numeral-squaring.md) every such ray has

```math
q\le (1200 C s^3)^{2^s-1}.
```

Under the displayed restriction with $`\epsilon>0`$ this is $`(\log n)^{o(1)}`$, by taking logarithms. The coefficients of the rays positive at 1 sum to at most 1. Thus for every large $`n`$ some such ray vanishes at 1. Its target gives a provable progression with step $`o(\log n)`$. The least-common-multiple argument in the path estimate proves the universal closure.

## A sentence equivalent to consistency

Write $`1=S0`$ and express terms with $`0,1,+,\cdot`$. Use a standard $`\Sigma_1`$ provability predicate for PA and write provability of $`0=1`$ as $`\exists y\,D(y)`$ with $`D`$ bounded in this language. Multiple existential witnesses can be bounded by a common $`y`$. Here we use the ordinary arithmetization to which [Gödel’s second incompleteness theorem](https://plato.stanford.edu/entries/goedel-incompleteness/) applies. Order, divisibility and exponentiation below have their usual PA definitions. Only $`D`$ needs bounded quantifiers.

For a sufficiently large fixed positive integer $`L`$ define

```math
A(x)\quad\equiv\quad
x=0\ \lor
\forall y\left(D(y)\to
\exists d\,(1\le d\le 2^{y^L}\ \land\ d\nmid x)\right).
```

Expand exponentiation by a formula for its graph, so the expression is in the stipulated language. Use only bare occurrences of variables, including in the expanded definitions. PA proves that its consistency implies $`\forall x\,A(x)`$. Conversely if $`D(y)`$ holds, the factorial of $`2^{y^L}`$ is positive and divisible by every positive integer up to that bound. PA proves totality of these functions and this divisibility fact by ordinary induction. Thus PA cannot prove $`\forall x\,A(x)`$.

For each $`n\ge1`$ choose $`2\le p=O(\log(n+1))`$ with $`p\nmid n`$. Indeed the least common multiple of 1 through $`u`$ is at least $`2^u/(u+1)`$. Each binomial coefficient in row $`u`$ divides the least common multiple by the factorial valuation formula, and the largest is at least the average. Take $`u`$ a sufficiently large multiple of the bit length of $`n`$. Write

```math
n=pq+r,\qquad 0\lt r\lt p.
```

Only large $`n`$ enter the cost estimates, so we may assume $`q\ge1`$ there. For the finitely many other instances the unit-join construction below also works with $`q=0`$. At zero the first disjunct suffices.

## The part of the proof independent of the long numeral

A unit join means a pair containing 1. We use the [elementary derivations and binary terms](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/kreisel-kleene-pa/numeral-squaring.md) $`B_j`$ from the squaring note. The size of $`B_j`$ is $`O(1+\log(j+1))`$. Here are three details of the line counts.

* Any fixed PA theorem expressed using $`0,1,+,\cdot`$ has a fixed proof with unit joins only. Translate each successor application in a fixed proof as addition of $`1`$ on the right, including each original occurrence of $`S0`$. In the last formula restore $`1`$ from $`0+1`$ by congruence. Postulates 14–21 translate to consequences of the original axioms using $`Sx=x+1`$ and the elementary congruences. For 13 use induction on the translated formula and pass between its instances at $`Sx`$ and $`x+1`$ by congruence in that fixed formula. Such congruence follows by induction on formula construction outside PA, using the term congruences and fresh variables at quantifiers. All variable positions in translated formulas are bare. The original arithmetic postulates and $`Sx=x+1`$ have at most one successor immediately above any variable. The fixed congruence steps substitute at bare positions. Thus all joins in this construction involve 1. In particular the universal closures of fixed translated facts can later be instantiated with arbitrary closed terms at bare positions.
* The proofs of $`B_j=\bar j`$ through $`j=h`$ together take $`O(h+1)`$ lines and $`O((h+1)^2)`$ symbols with unit joins. Increment by one using successor congruence, $`Sx=x+1`$ and the binary addition with carry. Stop that recursion at the first zero bit where the carry ends, using addition by zero on the remaining prefix. Each increment costs a constant times one plus the number of trailing ones, whose sum is $`O(h)`$ over the list.
* For each fixed bounded formula, correct evaluations on numerals through $`h`$ have proofs of size polynomial in $`h+1`$ with unit joins. At fixed depth every term value and every bound encountered is polynomial in $`h+1`$. Evaluate terms using binary addition and multiplication and the preceding conversions. Unequal binary numerals are ordered by their first differing bit, followed by the fixed implication $`u\lt v\Rightarrow 2u+i\lt 2v+j`$ for any two bits $`i,j`$. This takes one fixed derivation per pair of bits after padding with leading zeros. Boolean operations use fixed propositional implications. For bounded quantifiers use the fixed decomposition of the interval below $`z+1`$ into the interval below $`z`$ and the point $`z`$. Substituting successive numerals for $`z`$ and using $`z+1=Sz`$ handles an entire interval at polynomial cost. One may replace equal bounds via congruence in the fixed formula. In each quantifier step the number of cases is polynomial and the nesting depth is fixed. These arguments prove either the formula or its negation according to its truth value.

In particular there is a fixed $`C_0`$ such that PA proves $`\forall y\lt\bar a\,\neg D(y)`$ within $`O((a+1)^{C_0})`$ symbols for each $`a`$. This uses consistency. Choose $`L>C_0`$ once. Put $`m=\lceil\log_2(p+1)\rceil`$ and $`a=\lceil m^{1/L}\rceil`$. In $`O(m)`$ lines with unit joins PA proves

```math
\forall y\,\big(D(y)\to B_p\le 2^{y^L}\big),\qquad
0\lt B_r\lt B_p .
```

Indeed the bounded check at $`a`$ costs $`O(m)`$. Prove $`\bar m\le\bar a^L`$ by the unary conversions, fixedly many binary products and comparison. The conversions take $`O(m)`$ lines. The rest takes $`O_L((1+\log(m+1))^3)`$ lines by the squaring note. Prove $`B_p\lt 2^{\bar m}`$ by appending its bits, using the fixed PA facts about doubling and exponentiation at a successor. At each bit pass from $`b\lt 2^j`$ to $`2b+i\lt 2^{j+1}`$. The comparison with $`B_r`$ uses the same bit count. Monotonicity now finishes the first assertion. These lines use at most polynomially many symbols in $`m+1`$ and do not yet contain the long numeral $`\bar n`$.

It suffices to prove, for a closed term $`Q`$,

```math
\bar n=B_p\cdot Q+B_r.
```

The displayed inequalities, this equation and a fixed PA theorem give $`A(\bar n)`$ in a constant number of additional lines. The fixed theorem uses the fact that a positive remainder below the divisor rules out divisibility. All its substitutions are at bare variables. For $`s=1`$ use $`Q=B_q`$, binary arithmetic and $`B_n=\bar n`$. This gives the claimed quadratic size and linear line count.

## Scaling the places and incorporating the remainder

Now put $`t=s-1\ge1`$. Take integer radices $`R_i\ge2`$, places $`c_1=1`$, $`c_{i+1}=R_i c_i`$ and $`N=c_{t+1}\ge p`$. Discard high places if necessary so that $`c_t\le p`$, reducing $`t`$ accordingly. Put

```math
Q_i=\left\lfloor p/c_i\right\rfloor\quad(1\le i\le t),\qquad
Q_{t+1}=0,\qquad d_i=Q_i-R_i Q_{i+1}.
```

Thus $`0\le d_i\le R_i`$ and $`p=\sum_i d_i c_i`$, allowing equality $`d_t=R_t`$ if $`p=N`$.

We also need small digits for $`r`$. Start with a remainder less than $`Q_1=p`$. For $`i=1,\ldots,t-1`$ divide the current remainder by $`Q_{i+1}`$, keeping the quotient $`e_i`$ and passing the new remainder on. Let $`e_t`$ be the final remainder. This gives

```math
r=e_t+\sum_{i=1}^{t-1}e_i Q_{i+1},
\qquad 0\le e_i\le 2R_i .
```

The bound follows from $`Q_i\lt R_i(Q_{i+1}+1)`$ for $`i\lt t`$ and $`Q_t\le R_t`$. The actual allowed lengths besides 1 are

```math
b_1=q,\qquad b_{i+1}=R_i b_i+e_i\quad(1\le i\lt t).
```

Telescoping with the $`Q_i`$ gives

```math
n=e_t+\sum_{i=1}^t d_i b_i.
```

The small corrections in the places let us use the same lengths for the quotient and remainder. In particular we never have to add 1 to a numeral near $`n`$ as many as $`r`$ times.

### Proof costs

From a starting numeral $`\bar u`$, add $`\bar b`$ repeatedly to derive

```math
\overline{u+j b}=\bar u+\bar j\cdot\bar b
\qquad (0\le j\le h).
```

Use the unary addition proof from the squaring note and one fixed semiring calculation per step, using $`\overline{j+1}=S\bar j`$. Besides unit joins, every pair has summand $`b`$. For $`b\ge1`$ this costs $`O(h+1)`$ lines of size $`O(1+u+(h+1)b)`$ each.

To build $`b_{i+1}`$ start with $`e_i`$ and add $`b_i`$ exactly $`R_i`$ times. To build $`n`$ start with $`e_t`$ and add the places in **increasing** order, with multiplicities $`d_i`$. For large enough $`n`$ we have $`q\ge p`$, so even the starting digit $`e_t`$ is at most $`q`$. Each of these computations at place $`i`$ reaches at most $`O((q+1)c_{i+1})`$. Indeed $`b_i/c_i=q+\sum_{j\lt i}e_j/c_{j+1}\le q+4`$, and $`\sum_{j\le i}R_j c_j\le 2c_{i+1}`$.

At the end of each block express the resulting numeral as $`B_v\cdot\bar q+B_w`$ by substituting the equalities already proved for the starting value, the place and the digit. This is one fixed semiring calculation and a bounded number of binary operations per block. The coefficients are nonnegative. The coefficient of $`q`$ for a place is $`c_i`$, and each such place occurs in the expansion of the last place with positive multiplicity. The last place occurs in the final sum since $`Q_t\ge1`$. Thus all coefficients throughout are at most $`p`$ for the coefficient of $`q`$ and at most $`r`$ for the constant part. Digits used only as multipliers are also at most $`2N`$. Convert the small digits and radices to unary as needed by the unit-join procedure. At the last block we get exactly $`B_p\cdot\bar q+B_r`$ by the two telescoping identities.

In total, up to absolute constant factors depending on the fixed formula, the number of lines is at most

```math
\sum_i R_i+t(1+\log(N+1))^3,
```

and the size is at most

```math
(q+1)\sum_i c_i R_i^2+t(1+\log(N+1))^3+P(m+1)
```

for a fixed polynomial $`P`$. Here the unary conversions of the small digits cost $`O(\sum_i R_i^2)`$ symbols. The fixed calculations at a block use the current unary numerals only a bounded number of times. Binary arithmetic uses no copy of $`\bar q`$ inside its own derivations. The $`O(m)`$ preliminary lines are absorbed since $`m=O(1+\log(N+1))`$. Only 1 and the $`b_i`$ are needed to meet the joins.

## Choosing the radices

For fixed $`t=s-1`$ take $`R_i=\lceil p^{2^{t-i}/(2^t-1)}\rceil`$. Before any discards we have $`p\le N\le 2^t p`$. Every $`c_i R_i^2`$ is $`O_t(p^{1+1/(2^t-1)})`$ by summing the exponents. Every $`R_i`$ is $`O_t(p^{2^{t-1}/(2^t-1)})`$. As $`p=O(\log(n+1))`$ and $`p(q+1)=O(n)`$, the two desired bounds follow, even if some high places are discarded.

For linear size use the variable-length radices of the squaring note with target $`p`$ in place of $`n`$. They have $`N=O(p)`$, $`\sum c_i R_i^2=O(p)`$ and $`t\le\log_2\log_2 p+O(1)`$. This gives linear size and the asserted bound on $`s(\pi_n)`$.

## Fewer lines without a restriction on the joins

Read the $`m`$ bits of $`p`$ and the zero-padded bits of $`r`$ together, starting with zero prefixes. For prefixes $`a,b`$ maintain the theorem

```math
\overline{a q+b}=B_a\cdot\bar q+B_b .
```

For a pair of bits $`i,j`$, double the current numeral by unary addition, add $`\bar q`$ if $`i=1`$ and apply successor if $`j=1`$. The fixed bit identities for the binary terms give the new equation in a constant number of lines. When a zero prefix stays zero use the fixed identity $`0=0\cdot(1+1)`$. These lines have size $`O(1+aq+b+q+m)`$. The quantities $`aq+b`$ at least double at each step once positive and finish at $`n`$. Since $`mq\le pq\le n`$, all these lines together have size $`O(n)`$. The preliminary part still takes $`O(m)`$ lines and polynomial size in $`m+1`$. This gives $`O(\log\log n)`$ lines and linear size.

No one of the constructions here supplies an absolute bound on the number of lines. The threshold examples concern the universal conclusion with a restriction on successor joins or a growing line budget.


## Independent written review

The reviewed draft has SHA-256 9f2207056e5bd7acbc4fe0e61881de5385cc14ad1f5d657af73cccfd2c5e7e09. I clarified the treatment of the numeral 1 under successor translation and moved the bound on the starting digit before its use.

### Session 16 on the universal conclusion and PA construction through the first 92 lines

> Reviewed through line 92 as requested, taking the cited path/determinant bound and elementary PA library as inputs. No mathematical gap found. In particular log q = O(2^s log(s+1)) = o(log log n) in the varying regime, and the ray mass and LCM argument apply. A universal closure implies ordinary consistency by the positive factorial, only bounded D needs polynomial numeral checks, and choosing L>C₀ before m gives O(m) lines. The nondivisor and carry counts work. Tiny optional clarification for the successor translation: read 1 as a constant left fixed, or restore 0+1=1 by congruence after the uniform translation. I did not review the variable-place construction or verify by machine.

### Session 27 on the mixed radices and the two-prefix construction

> 27 December 2026. I reviewed the copy at SHA256 9f2207056e5bd7acbc4fe0e61881de5385cc14ad1f5d657af73cccfd2c5e7e09. I used the earlier join and path estimates and the elementary derivations already checked. I found no gap in the mixed-radix and bit constructions or their stated asymptotic bounds.
>
> * Truncating the list yields positive Q_i for the retained places and p at most the next place. Only the last d_t can equal R_t. The remainder before each division is less than Q_i. Its quotient is nonnegative and less than 2R_i since Q_i is less than R_i times (Q_{i+1}+1) and Q_{i+1} is positive. For t=1 no division is needed. Summing d_i b_i gives Q_1 b_1 plus the sum of Q_{i+1} e_i for i below t, precisely n minus the last remainder. This also works when p equals the full product of radices.
> * The correction in b_i/c_i is at most the sum of 2/c_j over the earlier places, hence at most 4 by geometric growth. The sum of R_j c_j through place i is at most twice c_{i+1}. For large n one has e_t ≤ p ≤ q. Thus both the buildup of a place and the ascending partial sum cost at most O((q+1)c_i R_i²) symbols and O(R_i) lines at that place. The preliminary small conversions over each digit range take a linear number of lines because the total number of propagated carries is geometric, and the quadratic symbol count is absorbed. Binary arithmetic takes place on the coefficients, with only boundedly many lines containing each long numeral per block outside its repeated additions.
> * The coefficient and intercept of each lower place are bounded by those of the last place via the recurrence with nonnegative digits. The last place has positive multiplicity in the full sum, so the final bounds p and r hold. Multipliers fit in the advertised small range. Each unary addition can use b_i as the recorded summand. The set containing 1 and the b_i thus has cardinality at most t+1. The zero quotient for small n can use the stated unit-join fallback.
> * Before rounding, the common exponent of c_i R_i² has numerator (2^t−2^(t−i+1))+2^(t−i+1) over denominator 2^t−1. Rounding changes it only by a multiplicative constant for fixed t. The largest radix gives the line exponent as claimed, and the logarithmic overhead in N is absorbed. The variable radices use the previous linear-size bound with target p, and p = O(log(n+1)) gives the triple iterated logarithm.
> * Without the hitting-set restriction the prefix value u changes to 2u+iq+j at each pair of bits. Fixed semiring identities implement the updates in a bounded number of lines after the unary doubling and possible additions. Zero prefixes can use the fixed zero identity. The positive prefix values sum to at most 2n, the repeated copies of q cost at most mq ≤ n, and m² and any fixed polynomial in m are absorbed. The preliminary bounded checks use O(m) lines because L exceeds the fixed polynomial exponent before taking the Lth root. Thus the total line count is O(log log n) with linear symbol count.
>
> This is a written, scoped review. It does not assess priority, give a formal verification, or establish a constant-line counterexample.
