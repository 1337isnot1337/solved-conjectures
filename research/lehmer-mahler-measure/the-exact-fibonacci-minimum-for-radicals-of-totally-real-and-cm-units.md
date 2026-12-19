# The exact Fibonacci minimum for radicals of totally real and CM units

Let $`A=\mathbb Q^{\mathrm{tr}}(i)`$, where $`\mathbb Q^{\mathrm{tr}}`$ is the field of all totally real algebraic numbers. Suppose $`\beta`$ is a nontorsion algebraic unit and $`\beta^m\in A`$ for some positive integer $`m`$. This includes radicals of units from all abelian fields, all totally real fields and all CM fields, as well as finite products of such radicals. Write $`S_n(\beta)=\{\sum_{j=0}^{n-1}\epsilon_j\beta^j:\epsilon_j\in\{0,1\}\}`$. With $`F_0=0,F_1=1`$ the Fibonacci numbers and $`\varphi=(1+\sqrt5)/2`$, one has at every width
```math
                  |S_n(\beta)|\ \ge\ F_{n+3}-1
                          \ =\ |S_n(\varphi)|.                         \tag{1}
```
At every $`n\ge3`$ equality holds exactly for the four units $`\pm\varphi^{\pm1}`$. A binary collision occurs at some finite width if and only if $`\beta`$ is a root of
```math
                           T^{2e}\pm T^e-1
```
for some positive integer $`e`$. In that case the entire partition of the words splits into $`e`$ independent golden partitions as in (2). Every other multiplier in the class has $`|S_n(\beta)|=2^n`$ at every width. The two possible limiting binary support exponents are $`\log\varphi`$ and $`\log2`$.

## Reducing the radical to independent blocks

The field $`A`$ contains all roots of unity. If $`e=[A(\beta):A]`$, the extension is Galois, since all roots of $`T^m-\beta^m`$ lie in it. Its automorphisms multiply $`\beta`$ by a subgroup of the $`m`$-th roots of unity, which therefore equals $`\mu_e`$. It follows that $`\gamma=\beta^e\in A`$. Over $`A`$ the elements $`1,\beta,\ldots,\beta^{e-1}`$ are linearly independent. Thus the word values distinguish their residue classes of positions modulo $`e`$ independently. If $`n=qe+t`$ with $`0\le t<e`$, then
```math
             |S_n(\beta)|=|S_{q+1}(\gamma)|^t
                                |S_q(\gamma)|^{e-t},\qquad |S_0|=1.   \tag{2}
```
A collision at $`\beta`$ thus forces a collision at the nontorsion unit $`\gamma`$. Conversely every collision at $`\gamma`$ gives one at $`\beta`$ by spacing its positions $`e`$ apart.

## The only possible moduli of a colliding unit

Suppose that $`\gamma`$ has a binary collision. Every conjugate has modulus strictly between $`1/2`$ and $`2`$. At modulus at least two the highest differing digit dominates all earlier digits, and reversing the word gives the same restriction on $`\gamma^{-1}`$.

Complex conjugation commutes with every embedding on $`A`$, since totally real elements stay real and the two possible images of $`i`$ are complex conjugates. Consequently the conjugates of the totally positive unit $`\eta=\gamma\bar\gamma`$ are precisely the squared moduli of the conjugates of $`\gamma`$. They all belong to $`(1/4,4)`$. Every root of $`T^2-(\eta-2)T+1`$ is therefore an algebraic integer all of whose conjugates have absolute value one. By Kronecker's theorem,
```math
              \eta=2+\zeta_v+\zeta_v^{-1}
                  =(1+\zeta_v)(1+\zeta_v^{-1}).                       \tag{3}
```
Here $`\zeta_v`$ is a primitive $`v`$-th root of unity. Both factors on the right are algebraic integer units, so $`|\Phi_v(-1)|=1`$. Each unit residue $`a`$ modulo $`v`$ gives a conjugate modulus $`2|\cos(\pi a/v)|`$ of $`\gamma`$.

- For odd $`v\ge7`$, take $`a=(v-1)/2`$. The modulus $`2\sin(\pi/(2v))`$ is below $`1/2`$. The cases $`v=1,3`$ give $`\eta=4,1`$, respectively. The latter would make $`\gamma`$ torsion.
- For $`4\mid v`$ and $`v\ge16`$, take $`a=v/2-1`$. The modulus $`2\sin(\pi/v)`$ is below $`1/2`$. At $`v=4,8`$ the cyclotomic norm $`|\Phi_v(-1)|`$ equals two.
- For $`v\equiv2\pmod4`$ and $`v\ge26`$, take $`a=v/2-2`$, again coprime to $`v`$. Here $`2\sin(2\pi/v)<1/2`$. The remaining orders $`2,6,10,14,18,22`$ give either zero in (3) or a cyclotomic norm equal to the odd prime dividing $`v/2`$.

It follows that $`v=5`$ or $`v=12`$. Choose an embedding at which the modulus is largest and set
```math
            t=2\cos(\pi/v)=
             \begin{cases}\varphi,&v=5,
                \\ (1+\sqrt3)/\sqrt2,&v=12.
             \end{cases}
```
In this embedding $`\eta=t^2`$. The number $`t`$ is totally real and is a unit because its square is a unit. The unit $`\gamma/t`$ has modulus one in every embedding, hence $`\gamma=\xi t`$ for a root of unity $`\xi`$.

## Nonreal twists at the smallest house

At $`v=5`$ every nonreal twist of $`\varphi`$ has all its finite binary words distinct.

Changing the sign of the multiplier preserves distinctness by complementing the odd-indexed bits. We may assume that the order $`q`$ of $`\xi`$ is odd or divisible by four. If $`4\mid q`$, the cyclotomic automorphism of exponent $`1+q/2`$ sends $`\xi`$ to $`-\xi`$ and extends while fixing $`\sqrt5`$. For $`5\mid q`$ this exponent is one modulo five, and for $`5\nmid q`$ use the Chinese remainder theorem with modulus five. Thus the two residue classes modulo two are independent over $`\mathbb Q(\gamma^2)`$. The house of $`\gamma^2`$ exceeds two, proving distinctness.

For odd $`q\ge3`$, we exhibit a conjugate $`\varphi e^{i\theta}`$ with $`|\cos\theta|\le\cos(\pi/5)=\varphi/2`$. If $`5\nmid q`$ every primitive exponent modulo $`q`$ is available while fixing $`\varphi`$. If $`5\mid q`$, write $`\xi=e^{2\pi i b/q}`$. Exponents $`a`$ with $`a/b`$ a nonzero quadratic residue modulo five are available, since the automorphism of exponent $`a/b`$ then fixes the real quadratic subfield of $`\mathbb Q(\mu_5)`$. For the unrestricted case or the square class modulo five choose whichever of $`a=(q\pm1)/4`$ is integral. It is coprime to $`q`$, has square residue modulo five when relevant, and its angle differs from $`\pi/2`$ by at most $`\pi/(2q)`$. For the nonsquare class choose $`a=(cq\pm1)/8`$ integral with $`c=1`$ or $`3`$; one of these works in every odd class modulo eight. This $`a`$ is coprime to $`q`$ and is a nonsquare modulo five. Its angle differs from $`\pi/4`$ or $`3\pi/4`$ by at most $`\pi/(4q)\le\pi/20`$. All these angles have the required cosine bound.

For this last step we use the following strict inequality, with a finite rational verification:
```math
 |\cos\theta|\le\varphi/2
    \quad\Longrightarrow\quad
        \sum_{j\ge1}\varphi^{-j}|\cos(j\theta)|<1.                    \tag{4}
```
Put $`x=34/55>\varphi^{-1}`$. In the variable $`t=|\cos\theta|\le81/100`$, the summands are bounded by $`x^j|T_j(t)|`$ for the Chebyshev polynomials. At the 1,621 points $`t=i/2000`$, $`0\le i\le1620`$, the partial sum through $`j=18`$ is strictly below $`99/100`$. The rational check uses only $`T_0=1,T_1=t,T_{j+1}=2tT_j-T_{j-1}`$. Between adjacent points use $`|T'_j(t)|\le j^2`$ and $`\sum j^2 x^j<18`$, costing at most $`18/4000`$ from the nearest point. The tail is at most $`x^{19}/(1-x)<1/3000`$. The three bounds sum to less than one. [Exact rational verification of (4)](verify_golden_phase_dissociation.py).

In a hypothetical signed return, divide by its highest nonzero term at the chosen conjugate and take real parts. Equation (4) makes the lower terms strictly too small. This proves the assertion for odd-order twists as well. A real twist is $`\varphi`$ or $`-\varphi`$ in the expanding embedding, giving precisely the four golden units upon taking all conjugates.

## All phases of the order-twelve modulus

Let $`t=(1+\sqrt3)/\sqrt2`$ and let $`q`$ be the order of $`\xi`$. A conjugacy $`\gamma\mapsto-\gamma`$ separates the even and odd positions over $`\mathbb Q(\gamma^2)`$, and each part is binary-dissociated because $`|\gamma^2|=2+\sqrt3>2`$. This conjugacy exists in the following two cases.

- When $`8\nmid q`$, choose a cyclotomic exponent congruent to one modulo $`\mathop{\mathrm{lcm}}(12,q)`$ and five modulo eight. It fixes $`\xi,\sqrt3`$ and negates $`\sqrt2`$.
- When $`16\mid q`$, the exponent $`1+q/2`$ modulo $`q`$ negates $`\xi`$ and is one modulo eight. It is also one modulo three if $`3\mid q`$, and otherwise can be chosen one modulo three. The resulting automorphism fixes $`t\in\mathbb Q(\mu_{24})`$.

It remains to consider $`q=8s`$ with $`s`$ odd. Write $`\xi=e^{2\pi i b/q}`$. We realize an angle $`\theta`$ with $`|\cos\theta|\le\cos(\pi/12)`$ at a conjugate of modulus $`t`$. For $`s>1`$ take $`a=s-2`$ or $`s+2`$. Both are coprime to $`8s`$ and their angles $`2\pi a/q`$ are within $`\pi/6`$ of $`\pi/4`$. For $`s=1`$ take $`a=1`$. The required automorphism has exponent $`a/b`$ modulo $`q`$ and must fix $`\sqrt3`$, so that it sends $`t`$ to $`\pm t`$. If $`3\nmid s`$, choose the exponent modulo three to make it $`\pm1`$ modulo twelve. If $`3\mid s`$, the two candidates $`a`$ give residues $`\{1,5\}`$ or $`\{7,11\}`$ modulo twelve. In each case one has $`a/b\equiv\pm1\pmod{12}`$. The possible sign on $`t`$ does not change any absolute cosine.

Put $`x=13/25>1/t`$ and $`c=\cos(2\theta)\le\sqrt3/2<7/8`$. Cauchy–Schwarz and the geometric series give
```math
 \left(\sum_{j\ge1}t^{-j}|\cos(j\theta)|\right)^2
 \le \frac{x}{2(1-x)}
      \left(\frac{x}{1-x}+\frac{xc-x^2}{1-2xc+x^2}\right)
 \le \frac{224263}{259488}<1 .
```
The middle expression is increasing in $`c`$, giving the last bound at $`c=7/8`$. The real projection of the highest term in any signed return therefore exceeds all possible opposing contributions. This excludes every twist of this modulus.

## Counting the golden words and the equality cases

Let $`a_n=|S_n(\varphi)|`$. Send $`1,\varphi`$ to $`1,2`$ by a $`\mathbb Z`$-linear map on the golden order. This sends $`\varphi^j`$ to $`F_{j+2}`$. Every binary word can be reduced to a word with no adjacent ones by replacing an adjacent pair below a zero by the single next power. This reduces the number of ones each time, also when a new leading position is needed. The same operation preserves the Fibonacci integer. Such reduced words have distinct Fibonacci integers by the uniqueness of Zeckendorf representation. Thus counting golden values is exactly counting the integers that can be made with $`1,2,3,5,\ldots,F_{n+1}`$. These fill the interval from zero to $`F_{n+3}-2`$, since each successive weight is at most one plus the sum of the preceding ones. This gives $`a_n=F_{n+3}-1`$.

Every colliding $`\beta`$ now has $`\beta^e\in\{\pm\varphi^{\pm1}\}`$, so its exact counts are given by (2) with $`|S_j(\gamma)|=a_j`$. Conversely, every root of $`T^{2m}\pm T^m-1`$ is in the radical class and has the displayed signed relation. Its $`e`$ equals $`m`$, since both $`\beta^e`$ and $`\beta^m`$ have absolute logarithmic height $`h(\varphi)>0`$ and $`h(\beta^k)=k h(\beta)`$. This identifies the exceptional numbers independently of a choice of radical presentation. The limiting exponent is $`\log\varphi`$ for all these roots by (2) and $`\log2`$ elsewhere. Both values occur, for example at $`\varphi`$ and $`1+\sqrt2`$.

The same classification determines every Mahler measure below two in this radical class. Indeed $`[\mathbb Q(\beta):\mathbb Q(\gamma)]=e`$ by the binomial upper bound and the lower bound from base change to $`A`$. Hence the multiplicative Mahler measures satisfy $`M(\beta)=M(\gamma)`$ by the degree and height formula. If $`M(\gamma)<2`$, all moduli of $`\gamma`$ and $`\gamma^{-1}`$ are strictly below two, so (3) again gives $`v=5`$ or $`12`$. In each case the moduli are $`t`$ and $`t^{-1}`$, with equal multiplicity by the unit norm. Thus $`M(\gamma)=t^{[\mathbb Q(\gamma):\mathbb Q]/2}`$ and $`t\ge\varphi`$, forcing $`\gamma`$ to have degree two. A nonreal quadratic unit has both conjugates of modulus one. For a real quadratic unit, replace its largest conjugate by its absolute value $`R\in(1,2)`$. Its integral trace is $`R+R^{-1}\in(2,5/2)`$ or $`R-R^{-1}\in(0,3/2)`$, so the latter equals one and $`R=\varphi`$. Consequently $`M(\beta)<2`$ is equivalent to a binary collision in this class, and in that case $`M(\beta)=\varphi`$. The degree formula also shows that the exceptional polynomials $`T^{2e}\pm T^e-1`$ are irreducible over the rationals.

The numbers $`a_n`$ are submultiplicative. Moreover $`a_{u+v}<a_u a_v`$ whenever $`u,v\ge1`$ and $`u+v\ge3`$. Place the relation $`1+\varphi=\varphi^2`$ on three consecutive positions crossing the boundary. It identifies two different pairs of block values. Thus the product in (2) exceeds $`a_n`$ for $`e>1`$ and $`n\ge3`$. The fully dissociated case also exceeds $`a_n`$ for $`n\ge3`$. Conjugation, sign change and reversal of word order give equality for all four golden units. This proves (1) and its equality statement.

At any width at least half the positions form an explicitly dissociated subset. In the colliding case take the positions $`j`$ with $`\lfloor j/e\rfloor`$ even. In each class modulo $`e`$ the selected terms are powers with successive ratio $`\gamma^2`$, which has an embedding of modulus $`\varphi^2>2`$. Independence across classes follows from (2).

## One independent choice from every aligned pair

A single dissociated set can meet every pair $`\{2j,2j+1\}`$ in exactly one position. For a golden radical write $`k=qe+r`$ with $`0\le r<e`$ and keep $`k`$ when $`q+r`$ is even. For odd $`e`$ this selects the even sites. For even $`e`$ each aligned pair stays in a single quotient block and its two remainders have opposite parity. Within each fixed remainder the selection uses just one parity of $`q`$, so (2) and the expanding conjugate of $`\gamma^2`$ give dissociation. In the fully dissociated case take all even sites. In consecutive ordinary blocks of lengths $`2,4,\ldots,2t`$, independently varying the retained bits therefore gives alphabets of sizes $`2^1,2^2,\ldots,2^t`$ whose tuple sums are all distinct in the original list.

At $`\varphi`$ the maximum number of dissociated sites among $`n\ge1`$ consecutive positions is exactly $`\lfloor n/2\rfloor+1`$. In a selection string $`b_0,\ldots,b_{n-1}`$, any two successive occurrences of $`11`$ must have a $`00`$ between them. Otherwise the string contains $`11(01)^j1`$ for some $`j\ge0`$, and on precisely those selected positions one has
```math
                   \varphi^{2j+2}=1+\sum_{i=0}^j\varphi^{2i+1}.
```
Thus the number of $`11`$ pairs exceeds the number of $`00`$ pairs by at most one. Their difference is $`2\sum_i b_i-n+1-b_0-b_{n-1}`$, which proves the upper bound. Site zero together with all positive odd sites attains it, since each selected power exceeds the sum of the preceding ones by the displayed identity. At a golden radical, (2) makes the exact maximum the sum of these maxima over nonempty residue classes. In particular the proportion one half is sharp for a fixed golden radical as the width tends to infinity.

For each fixed $`\beta`$ and finite width $`N`$, infinitely many primes reproduce its entire binary partition in a prime cycle. By Schur's theorem infinitely many primes divide values of its minimal polynomial and hence admit a root $`x\in\mathbb F_p`$. Exclude the finitely many primes dividing the nonzero integer norms of signed words of width $`N`$ at $`\beta`$. At every remaining root $`x`$ the modular and native equalities agree. Taking $`N=t(t+1)`$ transfers the full triangular product. The multiplicative order of $`x`$ may also exceed any prescribed fixed bound by excluding the divisors of finitely many nonzero norms of $`\beta^j-1`$.
