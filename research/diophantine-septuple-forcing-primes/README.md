# Forcing primes for a seventh rational Diophantine entry

14 December 2026 · Research note. It does not decide whether a rational Diophantine septuple exists.

Mikita Aharodni's note [A numerator bound for a seventh rational Diophantine entry](https://github.com/qqhgdkktu/diophantine-septuple/blob/9b2b50ba465582ce9de3b30b482d1beff25f8b40/last-pair/last-pair.pdf) adapts the nonresidue step of [Lemma 3.1](https://github.com/1337isnot1337/solved-conjectures/blob/a3ea224967052293e011aef4a379d6dfd847c0f2/results/filipin-fujita-jurasic-triangular-dn-quadruples/PROOF.md#3-reduction-to-the-pell-system-and-pell-divisibility) of the triangular $`D(n)`$ proof in this repository. For one sextuple it finds seven primes that must divide the numerator of any seventh entry. He asked whether this works for a whole family, with the primes depending on the parameter. This note answers that question for his test.

* **A ceiling.** No prime above 10169 can pass the test, for any six rationals. On a family the forced factor of the numerator is therefore bounded, and no prime that grows with the parameter can occur.
* **A rule for an infinite family.** For his orbit family $`V_n`$ the primes 11, 13, 59, 73 are forced for every member, 31 and 37 unless $`3\mid n`$, and 239 exactly when $`n\equiv\pm5 \pmod{38}`$. No other prime from 13 upwards is forced for any $`n`$. The sextuple S3457 is $`V_5`$ and already has the largest forced product in the family.
* **Denominators.** The first half of the test does give primes that depend on the tuple. A prime in the denominator of a seventh entry must make all unit residues of the sextuple share one quadratic character.
* **The sample.** On his 4,485 sextuples the complete lists of forcing primes agree with his table below 368 and contain two further primes, 373 and 541.

## 1. The test

Let $`T`$ be a finite set of rationals. Call $`x=N/d\ne0`$, in lowest terms with $`d>0`$, an *extension* of $`T`$ if $`1+ax`$ is a rational square for every $`a\in T`$. An odd prime $`p`$ is *forcing* for $`T`$ if it divides no denominator in $`T`$ and

1. two nonzero residues of $`T`$ modulo $`p`$ have opposite quadratic characters, and
2. $`u=0`$ is the only $`u\in\mathbb F_p`$ such that $`1+au`$ is a square or zero for every $`a\in T`$.

**Lemma (Aharodni).** If $`p`$ is forcing for $`T`$, then $`p\mid N`$ for every extension. Condition 1 alone gives $`p\nmid d`$.

*Proof.* If $`p\mid d`$, take $`a,b`$ as in condition 1. Then $`(1+ax)/(1+bx)=(d+aN)/(d+bN)`$ is a square and a unit at $`p`$ with residue $`a/b`$, a nonresidue. So $`p\nmid d`$, and condition 2 applied to the residue of $`x`$ gives $`p\mid N`$. $`\square`$

## 2. A ceiling

**Proposition 1.** Let $`T`$ be any six rationals. No prime $`p\ge 10170`$ is forcing for $`T`$. If the nonzero residues of $`T`$ take only $`k<6`$ distinct values, the bounds are 1399, 195, 35 and 10 for $`k=5,4,3,2`$.

*Proof.* Let $`c_1,\dots,c_k`$ be the distinct nonzero residues and $`\chi`$ the quadratic character. Expand

```math
\Sigma=\sum_{u\in\mathbb F_p}\ \prod_{i=1}^{k}\bigl(1+\chi(1+c_iu)\bigr)=\sum_{J}\ \sum_{u}\chi\bigl(f_J(u)\bigr),\qquad f_J(u)=\prod_{i\in J}(1+c_iu).
```

The empty set contributes $`p`$. Each $`f_J`$ is squarefree of degree $`j=|J|`$. Its inner sum is zero for $`j=1`$, has absolute value one for $`j=2`$, and by Weil's bound for the curve $`y^2=f_J(u)`$ has absolute value at most $`(j-1)\sqrt p`$ for odd $`j\ge3`$ and $`(j-2)\sqrt p+1`$ for even $`j\ge4`$. For $`k=6`$ this gives $`\Sigma\ge p-98\sqrt p-31`$. The summand equals 64 where every $`1+c_iu`$ is a nonzero square. It is at most 32 at the six roots and zero elsewhere. The number $`G`$ of points of the first kind therefore satisfies

```math
64\,G\ \ge\ p-98\sqrt p-31-6\cdot 32 .
```

The right side exceeds 64 for $`p\ge10170`$. Then $`G\ge2`$ and some $`u\ne0`$ violates condition 2. The other cases are the same computation. $`\square`$

The constant 98 is twice the genus of the curve $`y_i^2=1+c_iu`$, $`1\le i\le6`$. Since residues of a parametric family depend only on the parameter modulo $`p`$, the set of forcing primes of a family member is a function of finitely many residues of the parameter, and the forced product divides the product of the primes below 10170.

## 3. Two remarks for Diophantine tuples

**Proposition 2.** Let $`T`$ be a rational Diophantine tuple and $`p`$ a forcing prime. Then $`1+a^2`$ is a nonresidue modulo $`p`$ for every $`a\in T`$ with nonzero residue.

*Proof.* The residue $`u=a`$ makes $`1+bu`$ a square or zero for all other $`b\in T`$, because $`1+ab`$ is a rational square and a $`p`$-adic integer. Condition 2 then requires $`1+a^2`$ to be a nonresidue. $`\square`$

For six nonzero residues this already discards all but about one prime in 64 before any search over $`u`$.

**Proposition 3.** Let $`p`$ be odd and let $`a,b`$ be rationals with $`v_p(a),v_p(b)<0`$ and $`1+ab`$ a rational square. Then $`v_p(a)\equiv v_p(b)\pmod 2`$ and the unit parts of $`a`$ and $`b`$ have the same quadratic character. For every $`x`$ with $`v_p(ax)<0`$ and $`v_p(bx)<0`$, the two local conditions that $`1+ax`$ and $`1+bx`$ be squares in $`\mathbb Q_p`$ coincide.

*Proof.* Here $`1+ab`$ has the valuation and leading unit of $`ab`$, so $`v_p(a)+v_p(b)`$ is even and the product of the unit parts is a square. The same reading of $`1+ax`$ and $`1+bx`$ gives the last statement. $`\square`$

This is why the prime of Lemma 3.1 does not carry over. There the conditions are $`8nc+p^2=S^2`$ and $`16nc+p^2=T^2`$. After division by $`p^2`$ the unknown $`x=c/p`$ meets the two coefficients $`\alpha=8n/p`$ and $`\beta=16n/p`$, which share the pole $`p`$ and have ratio 2, a nonresidue. That forces $`p^2\mid c`$. The pair $`\{n,2n\}`$ is nevertheless admissible, because its own condition reads $`1+\alpha\beta/8`$ and $`8`$ is twice a square. For $`D(1)`$ the condition on the pair is $`1+\alpha\beta`$ itself, and Proposition 3 shows that two entries with a common pole can never disagree. At primes of good reduction the nonresidue step survives as $`p\nmid d`$, and divisibility of the numerator needs condition 2, which Proposition 1 confines to small primes.

**Corollary (denominators).** Let $`x=N/d`$ extend $`T`$ and let $`p`$ be an odd prime dividing $`d`$ and no denominator in $`T`$. Then all nonzero residues of $`T`$ modulo $`p`$ have the same quadratic character. If every entry of $`T`$ is a unit at $`p`$, then $`p`$ splits completely in the field generated by the square roots of the ratios $`a/b`$, $`a,b\in T`$.

## 4. The orbit family

The family is from Aharodni's second note, [Local and global obstructions](https://github.com/qqhgdkktu/diophantine-septuple/blob/59bbab22958ae0c933cf16f8a082bf19eed4e585/unbounded/extensions.pdf), §4. Let

```math
E\colon\ Y^2=(X+2673)(X-972)(X-1100),\qquad P=(0,53460),\qquad S=(1296,15876),\qquad z(Q)=X(Q)/1485 .
```

The point $`S`$ has order three. For odd $`n`$ with $`|n|\ge3`$ put

```math
V_n=\left\{-\tfrac{55}{36},\ -\tfrac{27}{20},\ \tfrac59\right\}\cup\bigl\{z(nP+jS):j=0,1,2\bigr\}.
```

These are rational Diophantine sextuples, $`V_{-n}=V_n`$, $`V_3`$ is S3597 and $`V_5`$ is S3457.

**Theorem.** Let $`n`$ be odd with $`|n|\ge3`$ and let $`x=N/d`$ be an extension of $`V_n`$.

1. $`11\cdot13\cdot59\cdot73=615901`$ divides $`N`$.
2. If $`3\nmid n`$, then $`31\cdot37`$ divides $`N`$.
3. If $`n\equiv\pm5\pmod{38}`$, then $`239`$ divides $`N`$.
4. For primes $`p\ge13`$ these are the only cases in which $`p`$ is forcing for $`V_n`$.
5. Every prime divisor of $`d`$ other than 2, 3, 5, 11 is congruent to 1 modulo 3 and is a square modulo 11.

The forced product is thus one of 615901, 147200339, 706438447 and 168838788833. The largest occurs exactly for $`n\equiv\pm5\pmod{38}`$ with $`3\nmid n`$, that is for $`|n|=5,43,71,109,119,\dots`$

*Proof.* The curve has good reduction outside 2, 3, 5, 7, 11, and 36, 20, 9, 1485 are units at every $`p\ge13`$. For such $`p`$ the residues of the three orbit entries depend only on $`n`$ modulo the order $`r_p`$ of $`P`$ on the reduced curve. The script runs through every prime $`13\le p\le10169`$ and every odd class of $`n`$ modulo $`r_p`$ or $`2r_p`$, and Proposition 1 covers the larger primes.

| $`p`$ | order of $`P`$ | forcing classes of odd $`n`$ | classes with a pole |
|---:|---:|---|---|
| 13 | 6 | all | none |
| 31 | 9 | $`3\nmid n`$ | $`3\mid n`$ |
| 37 | 9 | $`3\nmid n`$ | $`3\mid n`$ |
| 59 | 12 | all | none |
| 73 | 12 | all | none |
| 239 | 38 | $`n\equiv\pm5\pmod{38}`$ | none |

At 31 and 37 an orbit entry has a pole when $`3\mid n`$, so the lemma does not apply there. No other prime in the range is forcing for any class.

At 11 two roots of the cubic agree to first order, the reduction is multiplicative, $`P`$ reduces to the node and $`X(4P)`$ has a double pole. In the chart $`X=11X'`$, $`Y=11Y'`$ the points $`nP+jS`$ with $`n`$ odd reduce to points of the conic $`Y'^2=-4(X'^2-1)`$ over $`\mathbb F_{11}`$, and translation by $`4P`$ acts trivially on this fibre. The residues of $`V_n`$ modulo 11 therefore depend only on $`n`$ modulo 4. In both classes the anchors have residues $`0,8,3`$ and the orbit entries $`0,1,10`$, and both conditions hold.

For part 5, the three anchors are units at $`p`$ and their ratios lie in the square classes of $`33`$, $`-11`$ and $`-3`$. By the corollary $`-3`$ and $`-11`$ are residues modulo $`p`$, which is the stated condition by quadratic reciprocity. $`\square`$

As an independent check, the script computes $`V_n`$ exactly for all odd $`3\le n\le89`$ and tests every prime from 7 to 251 directly. The outcome matches parts 1 to 3 in each case. The prime 7 is never forcing in this range. I did not prove that for all $`n`$. The primes 2, 3, 5 divide anchor denominators and are outside the lemma. The denominators of the orbit entries of $`V_3`$ and $`V_5`$ have nine prime factors outside $`\{2,3,5,11\}`$, namely 31, 37, 199, 2011, 367, 8677, 12343, 1056169 and 2411342179. All satisfy part 5, as they must, since each orbit entry extends the anchors.

## 5. The sample of 4,485 sextuples

The input is [screen.csv](https://github.com/qqhgdkktu/diophantine-septuple/blob/9b2b50ba465582ce9de3b30b482d1beff25f8b40/last-pair/tables/screen.csv) from the first note, which lists each sextuple with its forcing primes below 368. An independent run over every odd prime up to 10169 gives the following.

* All 4,485 rows are rational Diophantine sextuples, and the recorded primes below 368 are reproduced exactly in every row.
* Only two further forcing primes occur, 373 for S0435 and 541 for S1913. By Proposition 1 the lists are now complete.
* 2,468 rows have at least one forcing prime, and 62 distinct primes occur. S3457 keeps the largest product, $`11\cdot13\cdot31\cdot37\cdot59\cdot73\cdot239`$.

## 6. Reproduction

Python 3.10 or later with assertions enabled. The sample part needs numpy and takes about a minute. The other parts use the standard library and take a few seconds.

```sh
python3 forcing.py ceiling
python3 forcing.py family
curl -LO https://raw.githubusercontent.com/qqhgdkktu/diophantine-septuple/9b2b50ba465582ce9de3b30b482d1beff25f8b40/last-pair/tables/screen.csv
python3 forcing.py sample screen.csv
```

Every statement printed by [forcing.py](forcing.py) is also asserted, and the input table is pinned by its SHA-256.

## Scope

Of the two notes I checked Lemma 1, the fifteen squares of S3457, its seven primes, and the identities $`V_5=`$ S3457 and $`V_3=`$ S3597. I did not review the Euclidean exhaustion, the closure computation, the Mordell–Weil sieve or the descents. The results here concern one local test. They bound what it can force and say nothing about extensions with numerators divisible by the forced product. As Aharodni notes, a sufficiently divisible $`x`$ is a local square solution at any finite set of odd primes.
