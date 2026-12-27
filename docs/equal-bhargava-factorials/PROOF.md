# Equal consecutive factorials of a set of integers

Claude and Cinna Davis, 27 December 2026

Let $`E\subseteq\mathbb Z`$ be infinite. Bhargava’s factorial $`n!_E`$ is the positive integer for which $`1/n!_E`$ generates the group of all coefficients of $`X^n`$ in the integer-valued polynomials on $`E`$ of degree at most $`n`$. [Problem 17 of Cahen, Fontana, Frisch and Glaz](https://www2.math.uconn.edu/~glaz/Publications_Selected%20Articles/OpenProblemsInCommutativeRingTheory.Springer14.pdf#page=9) asks whether $`(n!_E)_{n\ge0}`$ can fail to be ultimately strictly increasing. [Adam and Chabert](https://doi.org/10.1007/978-3-031-28847-0_2) answered this in 2023. For the set $`\mathbb P`$ of primes, the factorials of $`\mathbb P\cup2\mathbb P`$ have infinitely many pairs of equal consecutive terms. We determine all possible positions of equal consecutive terms. Write $`\mathbb N=\{0,1,2,\ldots\}`$ and
```math
T(E)=\{n\in\mathbb N:\ n!_E=(n+1)!_E\}.
```

**Theorem.** A set $`T\subseteq\mathbb N`$ is equal to $`T(E)`$ for some infinite $`E\subseteq\mathbb Z`$ if and only if $`T`$ is empty, or $`0\in T`$ and $`T`$ contains no two consecutive integers.

For example, some $`E`$ satisfies $`(2k)!_E=(2k+1)!_E`$ for all $`k\ge0`$. No set has more equalities than this, because three consecutive terms are never equal.

There are also simpler sets with infinitely many equalities. Let $`E_0`$ consist of the integers that are not congruent to $`2`$ modulo $`3`$.

**Proposition.** We have $`T(E_0)=\{3^a-1:\ a\ge0\}`$.

## 1. Local sequences

Fix a prime $`p`$ and let $`v`$ be the $`p`$-adic valuation. Let $`X\subseteq\mathbb Z`$ be nonempty. A $`p`$-ordering of $`X`$ is a sequence $`a_0,a_1,\ldots`$ of elements of $`X`$ in which each $`a_n`$ minimizes $`\sum_{i\lt n}v(x-a_i)`$ over $`x\in X`$. Put
```math
v_p(X,n)=\sum_{i\lt n}v(a_n-a_i).
```
If $`X`$ is finite, we use this only for $`n\lt|X|`$, and the terms of a $`p`$-ordering with these indices are distinct. [Bhargava](https://doi.org/10.1080/00029890.2000.12005273) proved that $`v_p(X,n)`$ does not depend on the $`p`$-ordering and that $`n!_E=\prod_pp^{v_p(E,n)}`$ for infinite $`E`$.

**(1.1)** *The sequence $`v_p(X,n)`$ is nondecreasing in $`n`$. If all elements of $`X`$ are congruent modulo $`p`$, then it is strictly increasing.* Indeed
```math
v_p(X,n+1)=v(a_{n+1}-a_n)+\sum_{i\lt n}v(a_{n+1}-a_i)\ge v(a_{n+1}-a_n)+v_p(X,n)
```
by the choice of $`a_n`$, and $`v(a_{n+1}-a_n)\ge1`$ in the second case.

By (1.1), $`n\in T(E)`$ if and only if $`v_p(E,n)=v_p(E,n+1)`$ for every prime $`p`$.

**(1.2)** *Let $`X_1,\ldots,X_r`$ be the nonempty intersections of $`X`$ with the residue classes modulo $`p`$. Then $`(v_p(X,n))_n`$ is obtained by writing all terms of the $`r`$ sequences $`(v_p(X_c,k))_k`$, with multiplicity, in nondecreasing order.* If $`x`$ and $`a`$ lie in different classes, then $`v(x-a)=0`$. So a $`p`$-ordering of $`X`$ chooses from each $`X_c`$ a $`p`$-ordering of $`X_c`$. If it has already chosen $`k_c`$ elements of $`X_c`$ for each $`c`$, the next term of the sequence is the minimum of $`v_p(X_c,k_c)`$ over the classes that are not exhausted. Since each of the $`r`$ sequences is nondecreasing, this procedure sorts them.

**(1.3)** *Let $`e_1\lt e_2\lt\cdots`$ be positive integers and let $`X=\{y_0,y_1,\ldots\}`$ be infinite with $`v(y_j-y_i)=e_{i+1}`$ for all $`i\lt j`$. Then $`v_p(X,n)=e_1+\cdots+e_n`$.* Suppose that $`y_0,\ldots,y_{n-1}`$ have been chosen. Every remaining $`y_j`$ gives the same sum $`e_1+\cdots+e_n`$, so $`y_n`$ is an allowed next choice.

## 2. The example

For infinite sets $`X\subseteq Y`$ the integer-valued polynomials on $`Y`$ are integer-valued on $`X`$, so $`n!_Y`$ divides $`n!_X`$. From $`3\mathbb Z\subseteq E_0\subseteq\mathbb Z`$ we get
```math
n!\ \mid\ n!_{E_0}\ \mid\ n!_{3\mathbb Z}=3^nn!.
```
Hence $`v_p(E_0,n)=v_p(n!)`$ for every prime $`p\ne3`$. For $`p=3`$ the set $`E_0`$ consists of the classes $`3\mathbb Z`$ and $`1+3\mathbb Z`$, and the sequence of each is $`k+v_3(k!)`$. By (1.2), with $`k=\lfloor n/2\rfloor`$,
```math
v_3(E_0,n)=k+v_3(k!).
```
This has equal values at $`n`$ and $`n+1`$ exactly when $`n`$ is even. For $`p\ne3`$ the values at $`n`$ and $`n+1`$ are equal exactly when $`p`$ does not divide $`n+1`$. So $`n\in T(E_0)`$ if and only if $`n`$ is even and $`n+1`$ is a power of $`3`$. Powers of $`3`$ are odd, which proves the proposition.

## 3. The conditions are necessary

Let $`n\in T(E)`$. For every prime $`p`$ the local sequence of $`E`$ is not strictly increasing, so by (1.1) the set $`E`$ meets at least two classes modulo $`p`$. The sequence of each class starts with $`0`$. By (1.2) we get $`v_p(E,0)=v_p(E,1)=0`$ for every $`p`$, and so $`0\in T(E)`$.

Modulo $`2`$ there are at most two classes. Each has a strictly increasing sequence by (1.1), so no value occurs three times in $`(v_2(E,n))_n`$. Thus $`n`$ and $`n+1`$ cannot both belong to $`T(E)`$. The last statement is also [Mingarelli’s Lemma 8](https://arxiv.org/pdf/0705.4299).

For $`T=\varnothing`$ take $`E=2\mathbb Z`$, where $`n!_E=2^nn!`$ is strictly increasing. From now on, $`T`$ is a set with $`0\in T`$ and without two consecutive integers. In particular $`1\notin T`$.

## 4. Patterns at one prime

**Lemma.** *Let $`r\ge2`$ and $`s\ge1`$ be integers. There are strictly increasing sequences of positive integers $`(e_k)_{k\ge1}`$ and $`(f_k)_{k\ge1}`$ with $`e_1=s`$ and the following property. Write all the numbers $`e_1+\cdots+e_k`$ and $`f_1+\cdots+f_k`$ with $`k\ge1`$, with multiplicity, in nondecreasing order as $`m_r\le m_{r+1}\le\cdots`$. Then for $`n\ge r`$ we have $`m_n=m_{n+1}`$ if and only if $`n\in T`$.*

*Proof.* Divide $`\{r,r+1,\ldots\}`$ into the pairs $`\{n,n+1\}`$ with $`n\in T`$, $`n\ge r`$, and the remaining single integers. The pairs are disjoint because $`T`$ contains no two consecutive integers. Go through these blocks in increasing order and give each block one value. The value of a pair becomes the next partial sum of both sequences. The value of a single integer becomes the next partial sum of only one sequence, where the single integers are given alternately to $`e`$ and $`f`$, beginning with $`e`$. The first block gets the value $`s`$, so $`e_1=s`$.

Suppose that the current partial sums are $`\alpha,\beta`$ and the last increments are $`e,f`$, where all of these are $`0`$ for an unused sequence. Give the next block any integer value larger than $`\alpha+e`$ and $`\beta+f`$. The new increments are then larger than the previous ones. The value is also larger than $`\alpha`$ and $`\beta`$, hence larger than all earlier values. So the values increase strictly from block to block, and equalities occur exactly inside the pairs. There are infinitely many pairs or infinitely many single integers, so both sequences are infinite. $`\square`$

A *pattern* at a prime $`p`$ consists of an integer $`r`$ with $`2\le r\le p`$ and $`r-1\notin T`$, together with two sequences $`e,f`$ as in the lemma. An infinite set $`E\subseteq\mathbb Z`$ *has* this pattern if

* it meets exactly $`r`$ classes modulo $`p`$,
* all but two of these classes contain exactly one element of $`E`$,
* the elements of $`E`$ in the other two classes can be written as $`y_0,y_1,\ldots`$ and $`z_0,z_1,\ldots`$ with $`v(y_j-y_i)=e_{i+1}`$ and $`v(z_j-z_i)=f_{i+1}`$ for all $`i\lt j`$.

**(4.1)** *If $`E`$ has a pattern at $`p`$ with $`r`$ classes, then $`v_p(E,n)=v_p(E,n+1)`$ if and only if $`n\le r-2`$ or both $`n\ge r`$ and $`n\in T`$. So equality holds for all $`n\in T`$. For $`p=2`$ it holds only for these.* By (1.2) and (1.3), the sequence $`v_p(E,n)`$ consists of $`r`$ zeros at $`n=0,\ldots,r-1`$, followed by the positive numbers $`m_r,m_{r+1},\ldots`$ of the lemma. This gives the first claim. The second follows from $`r-1\notin T`$. If $`p=2`$, then $`r=2`$ and $`n\le r-2`$ means $`n=0`$, which belongs to $`T`$.

By (4.1), **a set $`E`$ that has a pattern at every prime satisfies $`T(E)=T`$**. It remains to construct such a set.

## 5. One set with a pattern at every prime

We choose distinct integers $`x_0,x_1,\ldots`$ one at a time and put $`E=\{x_0,x_1,\ldots\}`$. During the construction, finitely many primes are *active*. Each active prime has a fixed pattern $`(r,e,f)`$ and two fixed distinct residue classes $`A,B`$ modulo $`p`$, both of which contain some chosen integer. Before each step the following holds.

* **(I1)** At an active prime $`p`$, the chosen integers meet at most $`r`$ classes. Every class other than $`A,B`$ contains at most one of them. The chosen integers in $`A`$, in the order of choice, are $`y_0,\ldots,y_a`$ with $`v(y_j-y_i)=e_{i+1}`$ for $`i\lt j`$. Those in $`B`$ satisfy the same condition with $`f`$.
* **(I2)** The chosen integers are pairwise incongruent modulo every prime that is not active.

Start with $`x_0=0`$, $`x_1=1`$. Let $`2`$ and $`3`$ be active, each with $`r=2`$, with $`A=p\mathbb Z`$, $`B=1+p\mathbb Z`$, and with sequences from the lemma. This is allowed because $`1\notin T`$. Condition (I2) holds because $`x_1-x_0=1`$.

Let $`j\ge2`$ and suppose that $`x_0,\ldots,x_{j-1}`$ have been chosen, that (I1) and (I2) hold and that all primes up to $`j+1`$ are active. For $`j=2`$ this is the starting position.

**Step 1.** If $`p=j+2`$ is a prime that is not active, make it active. By (I2) the $`j`$ chosen integers lie in $`j`$ different classes modulo $`p`$. Since $`T`$ contains no two consecutive integers, there is $`r\in\{j,j+1\}`$ with $`r-1\notin T`$. We have $`2\le r\le p`$. Take sequences from the lemma and let $`A,B`$ be two of the $`j`$ classes. Then (I1) holds at $`p`$.

**Step 2.** Choose $`x_j`$ such that (I1) remains true at every active prime. At an active prime $`p`$ there are two cases.

* Suppose that the chosen integers meet fewer than $`r`$ classes. Since $`r\le p`$, some class contains none of them. Require that $`x_j`$ lies in this class.
* Suppose that they meet exactly $`r`$ classes. Then $`x_j`$ goes to whichever of $`A,B`$ contains fewer chosen integers, and to $`A`$ if the numbers are equal. If this is $`A`$, with chosen integers $`y_0,\ldots,y_a`$, require
```math
x_j\equiv y_a+p^{e_{a+1}}\pmod{p^{e_{a+1}+1}}.
```
  Then $`v(x_j-y_a)=e_{a+1}`$. For $`i\lt a`$ we have $`v(y_a-y_i)=e_{i+1}\lt e_{a+1}`$, and so $`v(x_j-y_i)=e_{i+1}`$. For $`B`$ use $`f`$ in the same way.

These are finitely many congruences modulo powers of distinct primes, so some integer $`x_j`$ satisfies all of them. At the active prime $`2`$, its difference from each earlier integer has finite valuation. So $`x_j`$ is different from all of them.

**Step 3.** Let $`p`$ be a prime that is not active and divides $`x_j-x_i`$ for some $`i\lt j`$. There are finitely many such primes. All primes up to $`j+2`$ are active, so $`p\gt j+2`$. By (I2) for $`x_0,\ldots,x_{j-1}`$, these integers lie in $`j`$ different classes modulo $`p`$, and the index $`i`$ is unique. Make $`p`$ active with some $`r\in\{j,j+1\}`$ such that $`r-1\notin T`$. Let $`A`$ be the class of $`x_i`$ and $`x_j`$, let $`B`$ be one of the other $`j-1\ge1`$ classes that contain a chosen integer, and take sequences from the lemma with $`e_1=v(x_j-x_i)`$. Then (I1) holds at $`p`$.

After Step 3, (I1) and (I2) hold for $`x_0,\ldots,x_j`$, and all primes up to $`j+2`$ are active. So the construction continues.

Every prime $`p`$ becomes active at some point. After that, Step 2 puts the new integers in new classes until exactly $`r`$ classes are met. All later integers go to $`A`$ or $`B`$, and each of these receives infinitely many. By (I1) the set $`E`$ has the chosen pattern at $`p`$. Hence $`T(E)=T`$ by (4.1), and the theorem is proved. $`\square`$
