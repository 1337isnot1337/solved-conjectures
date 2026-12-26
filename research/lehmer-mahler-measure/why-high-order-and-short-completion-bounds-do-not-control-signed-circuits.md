# Why high order and short completion bounds do not control signed circuits

For a list of length $`n`$, a circuit is an inclusion-minimal support of a nonzero relation with coefficients in $`\{-1,0,1\}`$. Two supports have the same translation class if one is an integer translate of the other. Write $`E_n=-\ln\Pr(S=S')`$ for the collision entropy of independent fair binary sums on the list.

There are cyclic residue rings $`\mathbb Z/M\mathbb Z`$ and units $`x`$ of order greater than $`\sqrt M`$ for which the original $`n=\lceil\log_2 M\rceil`$ powers have $`E_n\ge c n`$, yet at some weight $`k=o(n)`$ the number $`B_k`$ of circuit classes satisfies
```math
                   \frac{\ln B_k}{k}\ge c\ln\ln n .                 \tag{1}
```
For every prescribed signed part of a relation, every target and every $`j\ge1`$, there are at most $`\exp(Cj^5\ln(2j))`$ ways to complete it with $`j`$ new signed sites. Completions here specify sites and signs without an ordering. The constants are absolute. For actual geometric lists in prime fields, the unit-equation estimate gives the same bound for completions to a nonzero target without a vanishing subsum, even with arbitrary nonzero coefficients. The construction below identifies a use of field multiplication that this estimate alone cannot replace. [The finite unit-equation and circuit overlap bounds](how-much-two-minimal-signed-relations-can-overlap.md).

## Cycles and a moment condition

Take an integer $`m\to\infty`$, let $`J=\lceil(\ln m/\ln\ln m)^{1/4}\rceil`$ and set $`R=(J+2)^2`$. There is a nonzero signed polynomial $`A`$ of degree $`t\le R^{10}`$, weight at most $`4R^2`$ and vanishing order at least $`R-2`$ at one. Indeed, take all $`2R^2`$-element subsets of $`\{0,\ldots,\lfloor R^{10}\rfloor-1\}`$ and record their sums of $`i^j`$ for $`0\le j<R-2`$. There are at most $`\prod_{j<R-2}(1+2R^2 R^{10j})`$ records, fewer than the number of subsets for large $`R`$. Subtract a pair, then minimize the support over all signed polynomials on those sites satisfying the same vanishing condition. Remove any initial monomial. Hence every nonzero signed polynomial supported on a subset of $`\mathop{\mathrm{supp}} A`$ with this order uses the entire support.

Choose two distinct primes $`a,b`$ between $`8(t+1)m`$ and $`32(t+1)m`$ by Bertrand's postulate. Put $`N=ab`$ and $`H=m(a+b)`$. For each permutation $`\pi`$ of $`0,\ldots,m-1`$ with $`\pi_0=\pi_m=0`$, define
```math
 C_\pi(T)=\sum_{j=0}^{m-1}
       \left(T^{b\pi_j+aj}-T^{b\pi_{j+1}+aj}\right),
 \qquad W_\pi(T)=(1+T^N) A(T^H) C_\pi(T).                         \tag{2}
```
Here $`\pi_m`$ denotes the repeated starting value. Identify $`bi+aj`$ with the edge joining row $`i`$ and column $`j`$. The $`2m`$ sites of $`C_\pi`$ form a simple alternating cycle. Its signed row and column sums vanish, giving divisibility by $`T^a-1`$ and $`T^b-1`$. The sum of the exponents with their signs also vanishes. As the two factors have gcd $`T-1`$, their product divides $`C_\pi`$. The next moment is
```math
 \frac{C_\pi''(1)}{2}
     =ab\sum_{j=0}^{m-1}j(\pi_j-\pi_{j+1})
     =ab\sum_{i=0}^{m-1}i>0.                                      \tag{3}
```
A shift by $`\ell H`$ adds $`\ell m`$ to both vertex labels. For $`0\le\ell\le t`$ these cycles have disjoint vertex sets in each coordinate modulo $`a,b`$, and all their edge exponents are below $`N`$. Thus $`W_\pi`$ is a signed word of weight $`k=4m|\mathop{\mathrm{supp}}A|`$, including the second copy shifted by $`N`$.

## One scalar on a cyclic ring

Set $`M_0=(1+3^N)(3^a-1)(3^b-1)`$. Choose a prime $`P\in[M_0^{2/R},2M_0^{2/R}]`$ coprime to $`M_0`$. The prime number theorem supplies more than $`R`$ candidates and at most $`R/2`$ of them can divide $`M_0`$. Put $`M=M_0 P^R`$ and prescribe $`x=3\bmod M_0`$ and $`x=1+P\bmod P^R`$. Its order is at least $`P^{R-1}>\sqrt M`$ for large $`R`$. Here $`\ln M=3\ln M_0+O(R)`$ and $`\ln M_0\sim N\ln3`$, so $`2N<n\asymp N`$. The first $`N`$ binary digits at three have distinct sums below $`M_0`$. Conditioning on all other bits gives $`E_n\ge N\ln2`$.

For any polynomial of degree below $`n`$ with coefficients of magnitude at most two, each of its first $`R`$ Taylor coefficients at one has magnitude at most $`2n^{R+1}<P`$. Expanding at $`1+P`$ and successively reducing modulo $`P`$ proves that vanishing modulo $`P^R`$ is equivalent to vanishing of these $`R`$ integer Taylor coefficients. Equation (2) therefore vanishes modulo $`P^R`$, and its two displayed factors at three also give $`M_0\mid W_\pi(3)`$.

Consider any nonzero signed dependence supported on a subset of (2), allowing either sign at every retained position. The two length-$`N`$ block values at three are $`u,v\in[-(3^N-1)/2,(3^N-1)/2]`$. Divisibility of $`u+3^Nv`$ by $`1+3^N`$ gives $`u=v`$. Uniqueness of balanced ternary digits makes the two blocks identical. Their common value is divisible by both $`3^a-1`$ and $`3^b-1`$. Reducing exponents modulo $`a`$ gives an integer $`\sum_{i<a} s_i3^i`$, where the $`s_i`$ are signed row sums in the permuted row order. Every row has at most two incident edges, and some rows are absent, so its absolute value is strictly smaller than $`3^a-1`$. It is zero. As $`|s_i|\le2`$, successive reduction modulo three gives $`s_i=0`$ for every row. The column argument is identical.

On each vertex-disjoint cycle, zero row and column sums now force either an empty restriction or the full cycle with one of its two orientations. The whole dependence consequently has the form $`(1+T^N) B(T^H) C_\pi(T)`$ for a nonzero signed $`B`$ supported in $`\mathop{\mathrm{supp}} A`$. By (3) and the Taylor test, $`B`$ has order at least $`R-2`$ at one. Minimality of $`A`$ proves that the dependence uses the whole support of $`W_\pi`$.

The support recovers its first cycle. Its edges in consecutive columns recover their shared row, and therefore the permutation. Thus $`B_k\ge(m-1)!/n`$, even after allowing translations. Since $`\ln n\sim2\ln m`$ and $`k\le16mR^2`$, this gives (1). Finally, two different signed completions using $`j`$ new sites would differ in at most $`2j`$ positions with coefficient magnitudes at most two. For $`2j\le R`$, the Taylor test and the Vandermonde determinant on the distinct integer sites force the difference to vanish. For $`2j>R`$ the trivial bound $`(2n)^j\le\exp(Cj^5\ln(2j))`$ suffices.

## A scalar observation in a prime field

One can retain even the arbitrary-coefficient unit-equation bound for a list in a prime field. Fix the same parameters, take $`n'=2N`$, any prime $`2^{n'-1}<p<2^{n'}`$, and the algebra
```math
 \mathcal A=\mathbb F_p[T]/\big[(1+T^N)(T^a-1)(T^b-1)(T-1)^{R-2}\big].
                                                                        \tag{4}
```
Multiplication by $`T`$ has order at least $`p`$ on the orbit of one, by the factor $`(T-1)^R`$. The first $`N`$ powers are independent. The same supports (2) are circuits in this algebra. Divisibility by $`1+T^N`$ forces the two blocks to agree coefficient by coefficient. After division, the factors $`T^a-1,T^b-1`$ force every row and column sum to vanish. The remaining order condition at one is $`R`$ on the original word and gives exactly the preceding proof, since all the relevant Taylor coefficients have magnitude below $`p`$.

There is a linear functional $`\ell:\mathcal A\to\mathbb F_p`$ such that the scalar observations $`y_i=\ell(T^i)`$ for $`0\le i<n'`$ retain all these circuits and $`E_{n'}\ge N\ln2`$. Indeed, a uniform $`\ell`$ kills a fixed nonzero vector with probability $`1/p`$. The union bound over the $`3^N`$ signed words on the first $`N`$ sites and all words on at most $`k=o(n')`$ sites with coefficient magnitudes at most two is $`o(1)`$.

With probability $`1-o(1)`$ the same functional has the following property. For any $`j\ge1`$, fixed $`c_1,\ldots,c_j,y\in\mathbb F_p^\times`$, the number of ordered solutions $`\sum_{b=1}^j c_b y_{i_b}=y`$ with no vanishing nonempty subsum is $`\le\exp(Cj^5\ln(2j))`$, including repeated indices. For $`j>J`$ use $`(n')^j`$. For $`j\le J`$, form all rows $`(y_{i_1},\ldots,y_{i_j},-1)`$. Every at most $`R`$ different observations are independent uniform field elements, by the Taylor Vandermonde on their powers in (4). Each square minor uses at most $`j(j+1)\le R`$ observations and has degree at most $`j+1`$ in them. The polynomial zero bound and a union over $`(n')^{O(J^2)}`$ minors show that, simultaneously, every minor which vanishes at the observations is identically zero as a polynomial in independent indeterminates over $`\mathbb F_p`$.

Choose independent pivot rows among the solutions of the prescribed equation. They have rank at most $`j`$ and use a set $`S`$ of at most $`j^2`$ indices. Over the rational function field in independent indeterminates $`Y_i`$, their symbolic versions span all solution rows by the minor property. Lift the prescribed kernel vector $`(c_1,\ldots,c_j,y)`$ by keeping the free coordinates constant and solving the pivot equations. All lifted coordinates belong to $`\mathbb F_p(Y_i:i\in S)`$ and specialize back at the observations. In any row using a site outside $`S`$, the corresponding new indeterminate therefore has zero coefficient. Specialization would give a vanishing subsum, so every solution uses only $`S`$. There are at most $`j^{2j}`$ such ordered tuples. This list is a scalar measurement of a high-order linear orbit.

## Cancellation on a prime cycle

For a scalar field multiplier of order $`q>2N`$, the factor $`1+x^N`$ is nonzero. If (2) vanishes at such a multiplier with $`A(x^H)\ne0`$, the single cycle $`C_\pi`$ already vanishes. If $`A(x^H)=0`$, a single monomial translate of $`A(T^H)`$ from the product gives a proper subrelation. In both cases the product support fails minimality on the field cycle.

At the actual field marks $`x=\pm2\bmod p`$ every odd prime satisfies $`B_k\le2^k`$ at width $`n=\lceil\log_2 p\rceil`$, even counting individual signed returns. A nonzero signed word at two has nonzero absolute value below $`2p`$, so a return represents $`p`$ or $`-p`$. For either target the lowest remaining exponent is forced by the two-adic valuation of the residual integer. Specify the first $`k-1`$ signs in increasing exponent order; the final sign is forced. Replacing two by minus two changes the signs on odd sites. For the dilute return polynomial $`D(z)`$ with weight $`z/2`$ per occupied site one can locate a larger zero-free disk exactly. The $`2^n`$ binary words at two give the consecutive integers from zero through $`2^n-1`$. Exactly $`2^n-p`$ residue fibers have size two and the others have size one. The ordered pairs of distinct binary words in these doubletons give
```math
                 D(1)-1=2(1-p/2^n)\lt1.                              \tag{5}
```
Indeed $`2^{-n}D(1)`$ is the binary collision probability. The signed return coefficients are nonnegative and unchanged at minus two, so $`|D(z)-1|\le D(1)-1<1`$ on the closed unit disk. A uniform exponential bound for primitive circuits of all high-order scalar multipliers in prime fields remains open.
