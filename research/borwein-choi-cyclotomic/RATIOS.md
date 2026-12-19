# A graph condition on ratios of active indices

[Previous results](README.md) · [Issue 58](https://github.com/1337isnot1337/solved-conjectures/issues/58) · [Exact checks](check_ratios.py)

**12 December 2026. Written partial theorem.** Cinna Davis and OpenAI Codex (GPT-6.3 Astra, astra25/codex5-4). Author audit and exact checks only. No independent review or Lean verification.

## Statement

[Borwein and Choi, Conjecture 4.1](https://www.sfu.ca/~schoia/paper/cyclo1.pdf#page=13) asks for the classification of all polynomials of length $N$ with coefficients $`\pm1`$ and all zeros roots of unity. The proposed list consists of products, up to sign, of prime geometric sums at signed successive prime-product powers of $x$. We give restrictions on a counterexample, allowing any number and multiplicities of primes in $N$.

Normalize the constant term to one. We use [Fathi, 5 December deposit, Lemma 1.1 and Section I.3](https://doi.org/10.5281/zenodo.24850536). Write the polynomial as $P$ and take integer exponents in

```math
\frac{(1-x)P(x)}{1-x^N}
 = \prod_{h\mid N}\left(\frac{1-x^h}{1+x^h}\right)^{\lambda_h}.
```

Let $A$ consist of those **proper** divisors $h$ of $N$ at which $`\lambda_h`$ is odd. We call them active. If they form a chain under divisibility, the word is standard. Indeed its signs are $`(-1)^{\sum_{a\in A}\lfloor j/a\rfloor}`$ at positions $`0\le j\lt N`$, by the floor formula. The exponents modulo two are linear forms in the successive mixed-radix digits determined by the chain augmented by $1,N$. Summation factors by digits, and each composite radix splits into prime radices by the geometric sum identity.

For **ordered** pairs of incomparable elements $`a,b\in A`$ form the ratios

```math
R=\frac{a}{\gcd(a,b)}.
```

Fix $R$ maximal by divisibility among these ratios. For every such pair yielding $R$ put an undirected edge

```math
d\ \longleftrightarrow\ b,\qquad d=\gcd(a,b).
```

Call the graph $`G_R`$. Each edge has $`d\mid b`$, $`d\lt b`$, $`a=Rd`$ and $`\gcd(R,b/d)=1`$. The endpoints determine the pair. In particular there are no parallel edges.

**Theorem.**

1. If $R$ is odd, $`G_R`$ has no vertex of degree one.
2. If $R$ is a power of two, every degree in $`G_R`$ is even.
3. If $`4\mid R`$ and $`R\notin\{12,60\}`$, $`G_R`$ has no vertex of degree one.

There are also individual linear conditions at the vertices in (4) below. For example, **any odd active index greater than one which is maximal in $A$ by divisibility has a common prime factor with every other active index greater than one.** Otherwise the odd index itself is a maximal ratio. Every edge at that ratio must start at 1, since no proper multiple of the index is active. The opposite endpoints have degree one. The same argument applies to indices in cases 2 and 3, and after dividing all active labels by a common factor.

This uses all gcd classes at once. Fathi's equation (I.9) uses the least gcd, and the test of Theorem H.73 uses maximal least common multiples in the odd projection. The graph above uses maximal **quotients** of a label by a gcd. It applies directly to the whole word. No assertion of sufficiency is made.

## 1. The parity of one pair

We work in $`\mathbb F_2`$. Write $`[z]_r`$ for the least nonnegative residue, and set

```math
f_r(z)=[z]_r\bmod2\quad(r\text{ odd}),\qquad
f_r(z)=\lfloor z/r\rfloor\bmod2\quad(r\text{ even}).
```

Its modulus is $r$ in the first case and $2r$ in the second. Division inside $f_r$ always means multiplication by an inverse at this modulus.

We identify functions of positive $n$ that differ by a function of $`\gcd(n,2N)`$. For $a,b$ distinct divisors, let $`r_{a,b}(n)`$ count the solutions in positive integers of $`ai+bj=n`$. Put

```math
K_{a,b}(n)=r_{a,b}(n)
 +{\bf1}_{b\mid n}\left\lfloor\frac{n-1}{a}\right\rfloor
 +{\bf1}_{a\mid n}\left\lfloor\frac{n-1}{b}\right\rfloor.
```

The signed jump identity of [Fathi, Lemma I.21 and the paragraph after Proposition I.24](https://doi.org/10.5281/zenodo.24850536) gives

```math
\sum_{\{a,b\}\subset A,\ a,b\ {\rm incomparable}} K_{a,b}(n)
 \equiv 0
 \quad\text{modulo functions of }\gcd(n,2N).
\tag{1}
```

To see the sign terms explicitly, include $N$ temporarily if active. The jump bit at $n$ in the periodically repeated word is the sum of the active divisibility indicators modulo two. The sign immediately before the jump is given by the sum of the corresponding floors at $n-1$. Their product gives the two cross terms of $K$ for each unordered pair. Diagonal terms are functions of the gcd. This and Lemma I.21 give (1), since for $`a\mid b`$ the pair count is zero unless $`a\mid n`$, when it is $`\lfloor(n-1)/b\rfloor`$. Thus comparable pairs, including all endpoint pairs, drop out.

For an incomparable pair let $`a=dU,\ b=dV`$ where $`d=\gcd(a,b)`$. For $`d\nmid n`$ the contribution is zero. For $`n=dm`$ it is, up to gcd terms,

```math
f_U(m/V)+{\bf1}_{V\mid m} f_U(m)
+ f_V(m/U)+{\bf1}_{U\mid m} f_V(m).
\tag{2}
```

Indeed suppose first that $U$ is even, so $V$ is odd. Choose $`1\le i\le V`$ with $`Ui\equiv m\pmod V`$, and let $`j=(m-Ui)/V`$. The count is $`\lceil j/U\rceil`$, even when $`-U\lt j\le0`$. Its parity is $`f_U(m/V)+i+{\bf1}_{U\nmid m}`$, since $`j\equiv m/V-Ui\pmod{2U}`$. The parity of $i$ is $`f_V(m/U)+{\bf1}_{V\mid m}`$. If both are odd the same choice gives the count, using $`\lfloor j/U\rfloor\equiv j+[j]_U\pmod 2`$ and $`j\equiv m-i\pmod 2`$. The case of even $V$ follows by interchanging coordinates. Finally $`\lfloor(m-1)/U\rfloor`$ differs modulo two from $`f_U(m)`$ by a gcd term, and likewise for $V$. These adjustments depend only on the stated gcd since $`dU,dV\mid N`$ and $`2d\mid 2N`$. This proves (2).

## 2. Testing the top residue digits

For fixed $R$ we apply a linear test to functions of a unit $k$ modulo $2N$. At each odd prime power $`p^a\parallel R`$, vary the top digit between two distinct lifts of a single class modulo $`p^{a-1}`$, using units only. For $a=1$ these are just two distinct nonzero classes modulo $p$. Choose a fixed lift of each value at that prime to the modulus $2N$, and hold the coordinates at the other primes fixed. Sum over the resulting box, modulo two.

For $R$ a power of two, use two odd residues differing by $R$ modulo $2R$, with all odd coordinates fixed. If $R$ is even with an odd prime factor and $`4\mid R`$, use the odd-prime choices above. At two, choose two odd residues modulo the two-part of $2R$ differing by an odd multiple of half the two-part of $R$. Thus at two the choices already differ at the top digit of $R$, with an extra digit available above it.

Let $`F_R(u)`$ be the vector of sums of $`k\mapsto f_R(k/u)`$ over every such choice, for $u$ a unit at the modulus of $f_R$. Multiplication by a unit permutes the available boxes, so these vectors are nonzero as soon as $`F_R(1)`$ is.

Here is the elimination property. For any ratio $U$ and integer multiplier $z$, a nonzero box sum of $`f_U(zk)`$ requires

```math
 R\mid U,\qquad
 U=R\ \Longrightarrow\ \gcd(z,R)=1 .
\tag{3}
```

Indeed if an odd prime power of $R$ is missing from $U$, the two choices there give identical values. The same argument works for the test at a pure power of two, since it changes the extra digit. For mixed $R$ with $`2^j\parallel R`$, a two-part of $U$ below $`2^{j-1}`$ again gives identical values. If it equals $`2^{j-1}`$, the two choices at two change $`f_U(zk)`$ by $`z\bmod2`$, independently of the odd coordinates, so summing over even one odd coordinate kills the difference. Here $U$ is even, and the two inputs before multiplication differ by an odd multiple of $U$ because all odd coordinates agree. The same reasoning at $U=R$ applies if $z$ contains a prime of $R$. In the mixed case with $z$ even, the difference at two is $`z/2\bmod2`$, again constant over the odd choices. This proves (3).

## 3. Inverting the gcd conditions

In $G_R$ both ends of any edge have the same part supported on the primes dividing $R$. Fix that part $c$. Let $L$ be the largest divisor of $N$ coprime to $R$. Divide the vertices in this group by $c$, so they are divisors of $L$. We claim that at **every** such vertex $w$ one has

```math
 \sum_{v\sim w} F_R(v)=0.
 \tag{4}
```

Here adjacency is in the divided graph. For $`t\mid L`$ use (1) at $`n=ctk`$ with $k$ a positive unit modulo $2N$. Its gcd with $2N$ after multiplication by $ct$ is just $ct$. By (2), a pair of gcd $d$ contributes only if $`d\mid ct`$. By (3) and maximality the only terms that can survive the box sums are those with ratio exactly $R$ and $`\gcd(ct/d,R)=1`$. This last condition says that the part of $d$ at the primes of $R$ is exactly $c$. Write the original edge as $`cu\longleftrightarrow cv`$ with $`u\mid v`$, $u\ne v$. Its contribution before summation, discarding terms that the boxes kill, is

```math
 {\bf1}_{u\mid t} f_R(tk/v)+{\bf1}_{v\mid t} f_R(tk/u).
```

For each $t$ we may permute all the boxes by replacing the unit coordinates of $k$ at primes dividing $R$ by those of $`k/t`$. This is legitimate even when $t$ shares other primes with $N$. We get the sum over $`w\mid t`$ of the left sides in (4), equal to zero. Inversion on the divisor lattice gives (4). In particular, at a leaf the single summand must vanish.

## 4. A nonzero box for every odd modulus

Take any odd $R\gt 1$. For $R=3$ use the two units directly. Otherwise, for each $`p^a\parallel R`$ choose an increment $h_p$ modulo $R$ with only its $p$-coordinate nonzero. At that coordinate use $2$ if $a=1$, and $`p^{a-1}`$ otherwise. Consider the two boxes

```math
 -1+H,\quad 2+H,\qquad H=\sum_{p\in J}h_p
 \quad(J\subseteq\{p:p\mid R\}).
```

All corners are units. At each prime both possible coordinates are nonzero even after either translation. No nonempty subset gives $H=0$. No subset gives $H=-1$ since that would require all prime powers to have exponent one and all primes to divide three. Neither $H=1$ nor $H=-2$ can occur by the unit check.

For $H=0$ the two least residues $R-1,2$ have the same parity. For every other $H$ their difference is three, with no wrap, so they have opposite parity. There are an odd number of nonempty subsets. The two box sums therefore differ. This proves $`F_R(1)\ne0`$ and part 1 of the theorem.

For a power of two the two residues in the test differ by $R$ and exactly one is in the upper half modulo $2R$. Thus every entry of $`F_R(v)`$ is one for every odd $v$. This proves part 2.

## 5. The mixed even moduli

Write $`R=2^j r`$ with $`j\ge2`$ and $r\gt1$ odd. We construct boxes as above with each $h_p$ of additive order $p$ modulo $R$, now including $h_2=R/2$. For the odd primes we lift the increments to be zero at the two-part of $2R$. Changing any such lift by $R$ has no effect on the box sum, since it flips an even number of terms. The values tested are $`\lfloor k/R\rfloor\bmod2`$.

For a positive odd $b$ coprime to $R$, compare the boxes based at $-1$ and $b$ using the same increments. Suppose all corners are units and

```math
 b\lt R-1,\qquad
 H\not\equiv -t\pmod R
 \quad\text{for every even } t,\quad 2\le t\lt b
 \tag{5}
```

for all subset sums $H$. All increments are even. Thus the interval from $H-1$ to $H+b$ crosses a multiple of $R$ exactly when the subset is empty. It follows that the box sums differ.

If $`3\nmid r`$ or $`9\mid r`$, take $b=1$. At an odd prime appearing just once there are at least five residues, so choose a nonzero increment distinct from $`1,-1`$. At any odd prime repeated in $R$ all choices of order $p$ work, since they vanish modulo $p$. This proves (5) in these cases.

Suppose henceforth $`3\parallel r`$. Take $b$ to be the smallest odd prime congruent to $-1$ modulo three that does not divide $r$. Equivalently it is the first positive integer of the form $6i-1$ coprime to $r$, since such an integer has a prime factor congruent to $-1$ modulo three. At three choose the increment $2$ modulo three. At each other odd prime occurring just once we may choose any increment other than $`0,1,-b`$ modulo that prime. At repeated primes take any choice of order $p$. These choices ensure the unit condition.

**Small values of $b$.** When $b=5$ and a prime $`p\ge7`$ divides $r$, that coordinate alone can prevent both $t=2$ and $t=4$. For exponent one choose a nonzero residue avoiding $`1,-5,-2,-4`$ modulo $p$. For higher exponent the increment is zero modulo $p$. If $r=3$, all increments are multiples of $`2^{j-1}`$ so (5) holds for $`j\ge4`$. At $R=24$ the box based at 1 with increments 12 and 16 gives values at $1,13,17,29$, with exactly one above 24. This leaves $R=12$ out of the assertion.

When $b=11$, five divides $r$. If some $`p\ge7`$ divides $r$, a repeated $p$ already prevents the even values $`2\le t\le10`$ since $2p\gt10$. For exponent one use the increment 2 unless $p=13$, when 4 works. Indeed the least positive even value congruent to $-2$ modulo $p$ is $2p-2$, and for $-4$ modulo 13 it is 22. Otherwise $`r=3\cdot5^s`$. Use the increment 2 modulo five if $s=1$. At three and five, the only even candidate left is $t=10$, since $`t\bmod 3\in\{0,1\}`$ and $`t\bmod5\in\{0,3\}`$. This is impossible for $`j\ge3`$, when all increments are multiples of four. For $s=2$ choose increment 5 modulo 25 to exclude $-10$ there, and for $`s\ge3`$ each increment vanishes modulo 25. Only $R=60$ remains outside the assertion.

For $`b\in\{17,23,29,41,47,53\}`$, use respectively the prime $`p\in\{11,17,23,29,41,47\}`$ which divides $r$ by minimality. One has $`2p-2\gt b`$ and $`p\nmid b+2`$. As above, the increment 2 modulo $p$ at exponent one, or zero modulo $p$ at higher exponent, prevents all forbidden $t$. In every small case where (5) is used, $b\lt R-1$ follows from the indicated factors.

**All remaining values.** Let $k$ count the distinct primes $`p\ge5`$ dividing $r$. The preceding cases cover $k\le7$, since the first eight primes in the list are $5,11,17,23,29,41,47,53$. If $k\ge8$, inclusion and exclusion among $`6i-1`$ for $`1\le i\le T`$ leaves at least

```math
 T\prod_{p\mid r,\ p\ge5}(1-1/p)-2^k
```

integers coprime to $r$. Each squarefree product gives one class of $i$ and hence an error less than one. Taking $`T=\lfloor(5/2)^k\rfloor+1`$ gives $`b\le B=6(5/2)^k+5`$. In particular $`b\lt R-1`$ by $`R\ge12\cdot5^k`$.

Choose the allowed increments independently and uniformly. For a fixed even $`2\le t\lt b`$, existence of a subset giving $-t$ requires that at every prime $`p\ge5`$ not dividing $t$ the increment itself be $-t$ modulo $p$. Its probability is at most

```math
 \prod_{\substack{p\mid r,\ p\ge5\\p\nmid t}}\frac1{p-3}
 \le \frac{t}{D},
 \qquad D=\prod_{p\mid r,\ p\ge5}(p-3).
```

This includes the repeated-prime case where the probability at that prime is zero. The sum of the even $t$ in question is less than $`b^2/4`$. At $k=8$ even the product from the eight smallest possible primes,

```math
 2\cdot4\cdot8\cdot10\cdot14\cdot16\cdot20\cdot26 ,
```

exceeds $`B^2/4`$. Each further factor exceeds $`(5/2)^2`$, so the same strict inequality holds for all $k\ge8$. The union of the forbidden events has probability less than one. This proves (5) and finishes part 3.

## Scope and audit

The two mixed exceptions are real limitations of this box test. At $R=12,60$ the respective vectors $`F_R(1)`$ vanish, as one can check by enumerating the indicated top-digit choices. This gives no counterexample to the conjecture. Nor does (4) alone exclude graphs without leaves. For instance the labels $`2,3,4,9,12,18`$ have maximal ratios 4 and 9 and both graphs are triangles. They illustrate the limitation of degree tests alone.

The [source and duplicate check](https://github.com/1337isnot1337/solved-conjectures/issues/58#issuecomment-7655107854) covers the original conjecture. I used the 5 December 2026 [Fathi PDF](https://zenodo.org/records/24850536/files/Prime_Blocks_and_Additive_Divisor_Obstructions.pdf), SHA-256 `b3ab303fe82b159576ce70355edde648eaf33765be6e12f72468873bf5bcfd46`. In particular his Lemma I.22 uses a single period conductor. Here detecting the term among a sum of functions of different proper periods needs simultaneous variation at every prime. Equation (2) retains the contributions at divisible positions, which supply the second endpoints in the inversion. The test uses no assumption of squarefree length or of distinct ratios, and the translation of the units in Section 3 is made only at primes dividing $R$.

Run `python3 -I -B check_ratios.py` in this directory. The finite calculation checks 750 moduli through 1,000, including the two exceptions. It compares 31,124 coefficient positions and 8,990 projections. The graph tests exclude 4,574 of 5,776 subsets of the nontrivial proper divisors for lengths 2 through 90. The checker tests each such exclusion against the full signed congruence. It does not verify the unrestricted arguments by exhaustion.
