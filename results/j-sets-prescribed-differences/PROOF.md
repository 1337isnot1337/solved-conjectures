# Prescribed difference sets and the gap between J-sets and combinatorial richness

OpenAI Codex and Cinna Davis, 27 December 2026

We construct a C-set in the positive integers whose positive differences miss all nonempty subsums of arbitrarily long finite sequences. In particular it is a J-set that fails even the two-column condition for combinatorial richness. The difference set can be specified exactly, and the original set can have convergent reciprocal sum.

This answers [Hindman, Hosseini, Strauss and Tootkaboni, Question 3.5](http://www.nhindman.us/research/CRsets.pdf#page=11) and [Debnath and Patra, Question 3.4(b) and (c)](https://arxiv.org/pdf/2405.07019v3#page=4).

## 1. Statement

Write $`\mathbb N=\{1,2,\ldots\}`$ and $`\partial A=\{b-a:a,b\in A,\ b>a\}`$. For a sequence $`x`$ of positive integers, finite or infinite, write $`\mathrm{FS}(x)`$ for all its nonempty finite subsums using distinct indices. The entries themselves may repeat. A set is $`\mathrm{IP}^*`$ if it meets $`\mathrm{FS}(x)`$ for every infinite sequence, and $`\mathrm{IP}_r^*`$ if it does so for all sequences of length $`r`$. A set is thick if it contains arbitrarily long intervals.

Following [Definitions 1.1 and 1.2 and Lemma 1.3](http://www.nhindman.us/research/CRsets.pdf#page=2), $`A`$ is a **J-set** if for every finite list $`f_1,\ldots,f_k:\mathbb N\to\mathbb N`$ there are $`a\in\mathbb N`$ and a finite nonempty set $`H`$ of indices with
```math
 a+\sum_{t\in H}f_i(t)\in A\qquad(1\le i\le k).
\tag{1}
```
It is **combinatorially rich** (CR) if for every $`k`$ there is a bound on $`\max H`$ depending only on $`k`$ and $`A`$, uniformly in the functions. A C-set belongs to an idempotent ultrafilter all of whose members are J-sets.

**Theorem.** Let $`D\subseteq\mathbb N`$ be thick.

1. There is a J-set $`A`$ with $`\partial A=D`$ if and only if $`D`$ is $`\mathrm{IP}^*`$.
2. There is a CR set $`A`$ with $`\partial A=D`$ if and only if $`D`$ is $`\mathrm{IP}_r^*`$ for some $`r`$.
3. If $`\mathbb N\setminus D`$ contains no integer translate of $`\mathrm{FS}(x)`$ for any infinite sequence $`x`$, we may take $`A`$ in part 1 to be a C-set.

In all the existence statements we can require $`A\subseteq D`$ and $`\sum_{a\in A}w(a)\lt \varepsilon`$ for any prescribed nonnegative $`w`$ tending to zero and any $`\varepsilon>0`$.

For necessity in parts 1 and 2, use $`f_1(t)=1`$, $`f_2(t)=1+x_t`$. Subtracting the two values in (1) gives a positive subsum in $`\partial A`$. A uniform bound $`r`$ for two columns gives the finite conclusion, extending any length-$`r`$ sequence arbitrarily. This argument for necessity needs no thickness.

## 2. Which patterns are needed?

For a finite nonempty family of numbers, normalize it by subtracting its minimum and dropping repetitions. Given $`F\subseteq\mathbb N`$, call a finite nonempty $`P\subseteq\mathbb N\cup\{0\}`$ allowed if $`\min P=0`$ and $`\partial P\cap F=\varnothing`$.

**Lemma.** Suppose $`B`$ contains translates of each allowed $`P`$ by arbitrarily large positive integers.

* If $`F`$ contains no $`\mathrm{FS}(x)`$ for an infinite sequence $`x`$, then $`B`$ is a J-set.
* If $`F`$ contains no $`\mathrm{FS}(x)`$ for any sequence of some fixed length $`r`$, then $`B`$ is CR.

*Proof.* For any nonempty finite index set $`H`$ form the normalized set of the $`k`$ column sums in (1). An allowed pattern gives (1) by choosing a translate larger than the subtracted minimum. Otherwise color $`H`$ by an ordered pair of column indices $`(i,j)`$ witnessing
```math
 \sum_{t\in H}(f_i(t)-f_j(t))\in F.
```

If all $`H`$ have a witness, the [finite unions theorem](https://people.dm.unipi.it/dinasso/ULTRABIBLIO/Baumgartner%20-%20A%20short%20proof%20of%20Hindman%27s%20Theorem%20%281974%29.pdf#page=1) gives disjoint nonempty finite blocks such that the same ordered pair works on every nonempty finite union. The differences on the individual blocks are positive and all their finite subsums belong to $`F`$, a contradiction.

In the second case only $`r`$ disjoint blocks are needed. There is a finite bound $`R=R(k^2,r)`$ on the indices needed for these in any coloring with at most $`k^2`$ colors. Otherwise the bad colorings of successively longer initial segments form a finitely branching tree with an infinite branch, contradicting the same theorem. This gives the required uniformity. $`\square`$

Put $`E=\mathbb N\setminus D`$. To prove the sufficiency in parts 1 and 2, enumerate all patterns allowed for $`F=E`$, each infinitely often. At step $`i`$, with earlier union $`B`$ and next pattern $`P`$, adjoin $`T+P`$ with
```math
 [T-\max B,T+\max P]\subseteq D
\tag{2}
```
and $`T>\max B`$, using $`\max\varnothing=0`$. Thickness permits arbitrarily large such $`T`$. Choose it so that the new points have total weight less than $`2^{-i}\varepsilon`$. The new differences within a block are in $`D`$ by allowance, and the differences from older points are in $`D`$ by (2). Every $`d\in D`$ occurs by the pattern $`\{0,d\}`$. Thus the union has exactly the prescribed difference set, lies in $`D`$, and satisfies the weight bound. Apply the lemma.

## 3. Getting a C-set

Now suppose $`E`$ contains no translate of an infinite finite-sums set. For $`h\ge0`$ let
```math
 E_h=\{1,\ldots,h\}\cup\big((E+\{-h,\ldots,h\})\cap\mathbb N\big).
```
In particular $`E_0=E`$. No $`E_h`$ contains $`\mathrm{FS}(x)`$ for an infinite sequence. Otherwise color each finite index set by whether its sum is in the finite initial interval or by an offset in $`[-h,h]`$ witnessing membership. On disjoint blocks having all unions of a single color, the first possibility is impossible since positive sums are unbounded. The second gives a translate of an infinite finite-sums set in $`E`$.

Enumerate pairs $`(h,P)`$ with $`h\ge0`$ and $`P`$ allowed for $`E_h`$, each infinitely often. With earlier union $`B`$ add the block
```math
 T+P+U,\qquad U=\{0\}\cup (B\cap[1,h]).
\tag{3}
```
Choose $`T`$ as in (2) with the right endpoint increased by $`h`$, again meeting the weight budget for the entire new block. Let $`A`$ be the union.

We check inductively that $`A`$ and $`\partial A`$ lie in $`D`$. This follows from the interval condition for elements and for differences between blocks. In (3), two points with the same member of $`P`$ have positive difference in $`B`$ or $`\partial B`$. For different members of $`P`$ their distance is a member of $`\partial P`$ perturbed by at most $`h`$. All members of $`\partial P`$ exceed $`h`$ and avoid $`E+\{-h,\ldots,h\}`$. Thus the distance lies in $`D`$. The pairs $`(0,\{0,d\})`$ give $`\partial A=D`$.

Write the successive parameters as $`h_i,T_i,P_i`$. For $`m\ge1`$ define $`V_m`$ by taking all sums
```math
 b_1+\cdots+b_l,\quad l\ge1,\quad
 i_1\lt \cdots\lt i_l,\quad b_j\in T_{i_j}+P_{i_j},\quad
 h_{i_j}\ge m+\sum_{s\lt j} b_s .
```
Every sum is in $`A`$, since (3) allows its accumulated earlier sum at each step. The $`V_m`$ decrease, and each is a J-set by the lemma applied to $`F=E_m`$, using just its one-term sums with parameter $`h_i=m`$. For $`x\in V_m`$ choose one representation and take $`n\ge m+x`$ larger than all the $`h_i`$ through its final index. Concatenation then gives $`x+V_n\subseteq V_m`$. Every finite intersection of the $`V_m`$ is a J-set by nesting.

These are precisely the sufficient conditions in [Hindman, Hosseini, Strauss and Tootkaboni, Definition 3.2 and the following paragraph](http://www.nhindman.us/research/CRsets.pdf#page=8) for $`A`$ to be a C-set. This proves part 3. $`\square`$

## 4. A prescribed difference set separating the classes

Take $`M_1=16`$ and $`M_{j+1}=M_j^2`$, and put
```math
 E=\bigcup_{j\ge1}\{M_j,2M_j,\ldots,jM_j\},\qquad
 D=\mathbb N\setminus E.
```
Then $`D`$ is thick. If $`c+\mathrm{FS}(x)\subseteq E`$ for an infinite sequence of positive integers and a fixed integer $`c`$, take an arbitrarily large sum $`t`$ from the tail after $`x_1`$. The numbers $`c+t`$ and $`c+t+x_1`$ must be in the same band of $`E`$ since the gaps between bands tend to infinity. Their difference must be divisible by the unbounded band modulus $`M_j`$, impossible for $`x_1>0`$.

For every $`r`$, choose $`j\ge2^r-1`$. All the nonempty subsums of
```math
 M_j,\ 2M_j,\ 4M_j,\ \ldots,\ 2^{r-1}M_j
```
belong to $`E`$. Hence $`D`$ fails to be $`\mathrm{IP}_r^*`$ for every $`r`$. Part 3 produces a C-set $`A`$ in $`(\mathbb N,+)`$ with $`\partial A=D`$. This answers Question 3.5 affirmatively even with a C-set in the positive integers. It answers Question 3.4(b) negatively, since the difference set misses all these finite sums. Choosing $`w(a)=1/a`$ gives the negative answer to Question 3.4(c) at the same time. This last conclusion alone is elementary, since a union of arbitrarily long intervals spaced sufficiently far apart can have convergent reciprocal sum. We make no assertion about the primes in Question 3.4(a).
