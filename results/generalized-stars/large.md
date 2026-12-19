# A sharp range in every uniformity

Use the [conditional support reduction](reduction.md) for the star with degrees $`d_1,\ldots,d_{r-1}`$. Suppose there are at least two indices with $`d_i>1`$. Let a be the first and b the last. Write

```math
 D=\prod_i d_i,\qquad
 B=\frac D{\min\{d_a,d_b\}},\qquad
 c=r-b,\qquad m=r-a,\qquad s=\min\{b+1,m\}.
```

When $`D\ge n`$ the order is $`n^r`$ by the reduction, since the full relation fails the test from a to r. Hence suppose $`D\lt n`$. For $`a\lt p\le b`$ put $`\mu_p=\min_{p-1\le i\lt b}d_i`$. Define

```math
 G=\max\left\{
 n^{r-s}D^s,\quad n^b d_b^c,\quad
 \max_{\substack{a\lt p\le b\\ \mu_p>1}}
      n^{r-p}D^{p-1}\mu_p
 \right\},
```

omitting an empty maximum.

**Theorem.** For the maximum size M of an obstructing relation,
```math
 G\ll_r M\le\max\{G,n^{r-2}B^2\}.
 \tag{1}
```
Consequently, for **all fixed uniformities and all degree lists with**
$`G\ge n^{r-2} B^2`$, the Turán number of the generalized star has order G. A sufficient condition is
```math
 (n/D)^{s-2}\le \min\{d_a,d_b\}^2.
```
No assumption of consecutive splits or equal degrees is needed. For example, take just two splitting levels a and b with $`b\ge a+2`$, $`c\ge2`$ and the same degree d. Then $`s\ge4`$, the inner maximum is empty and the answer has order $`n^{r-s}d^{2s}`$ for
$`n^{(s-2)/(2s-2)}\le d\lt n^{1/2}`$. In this range $`n^b d^c\le n^{r-2}d^2`$.

## Lower bounds

The first two terms are instances of the [polynomial construction](small.md). For $`s=b+1`$ just restrict $`b+1`$ coordinates to alphabets of size D. For $`s=r-a`$ use all r coordinates with $`q_u=n`$ for $`u\lt a`$ and $`q_u=D`$ otherwise. Test the last coordinate given the first a. Replacing a and D in this last construction by b and $`d_b`$ gives the second term.

For the p term use p distinguished coordinates with alphabet the cyclic group of order D. Require their sum to lie in a fixed set of $`\mu_p`$ residues. All remaining coordinates are unrestricted. In any order consider the position j of the last distinguished coordinate. If $`j>b`$, use the first split a and the alphabet bound D. Otherwise $`p\le j\le b`$ and given the first $`j-1`$ coordinates there are at most $`\mu_p\le d_{j-1}`$ possibilities. This is a test since $`\mu_p>1`$. Counting the tuples gives the claimed term.

## A set selection fact

Let a family of subsets of an N-element set be closed under unions and contain the empty set. Suppose every subset of size $`t=\min\{N-u+1,v\}`$ contains a nonempty member. Then some member has size between u and v, for $`1\le u\le v\le N`$.

Take an inclusion-maximal set I containing no nonempty member. With $`h=|I|`$ we have $`h\le v-1`$ and $`N-h\ge u`$. For each x outside I there is a member $`\{x\}\cup B_x`$ with $`B_x\subseteq I`$. Use the [Frankl–Katona intersection lemma, Proposition 6 in Bradač, Bucić and Sudakov](https://people.math.ethz.ch/~sudakovb/sunflowers-turan-number.pdf#page=7). Given $`k+1`$ subsets of a k-set, repetitions allowed, some nonempty selection of j of them has intersection of size $`j-1`$.

* If $`h\ge u-1`$, restrict I to a set J of size $`u-1`$. Apply the lemma to $`J\setminus B_x`$ for u distinct outside points. The union of the selected members has exactly u points counting their outside points and those in J. It has at most $`h+1\le v`$ in total.
* If $`h\lt u-1`$, first take the union L of members for $`u-h-1`$ outside points. Use $`h+1`$ further outside points and apply the lemma to $`I\setminus(L\cup B_x)`$. Adjoining the selected members to L gives size $`u-h-1+j+h-(j-1)=u`$.

## The long tests and the other tests

Suppose an obstructing relation R on V exceeds both quantities on the right of (1). A test covering **all** splits starts at a and ends after b. Every other test has bound at most B, since it omits the first or the last split. Define

```math
 F=\{x\in V:\Delta_R(x\mid V\setminus\{x\})\le B\}.
```

If a test with bound at most B holds for y given S, then y belongs to F and $`S`$ contains $`F\setminus\{y\}`$. Otherwise, with $`x\in F\setminus(S\cup\{y\})`$, specify all coordinates except x and y, then y and then x. This gives at most $`n^{r-2}B^2`$ tuples. In particular such a test can only target the **last** element of F in an order.

Call U safe if every $`y\in U`$ has $`\Delta_R(y\mid V\setminus U)>D`$. Unions are safe by monotonicity. Every s-set contains a nonempty safe subset. Otherwise, starting by specifying the coordinates outside the set, keep specifying a remaining coordinate with at most D possible values given the coordinates already specified. The lack of any nonempty safe subset lets this continue to the end, giving at most $`n^{r-s}D^s`$ tuples. The set selection fact gives a safe U of size between c and m. Write $`Z=V\setminus U`$ and $`z=|Z|`$, so $`a\le z\le b`$.

We will keep the first a positions in Z and the last c positions in U. This rules out all tests covering all splits. We arrange the other positions to rule out every remaining test as well.

1. If $`F\subseteq Z`$ and $`|F|\le a`$, include F in the first a positions. There is no possible target for the other tests.
2. If just one element x of F lies in U, put Z first, then x, then the rest of U. Any possible target is x, and the conditioning is contained in Z, so safety rules it out.
3. If at least two elements of F lie in U, put two of them in the final two positions. When $`c\ge2`$ the only possible target would need a conditioning prefix of length at least $`r-1>b`$. When $`c=1`$ put one of the two at b and the other at r. A test at b would give at most $`n^{r-1}d_b\le G`$ tuples.
4. It remains that $`F\subseteq Z`$ and $`p=|F|>a`$. Choose $`p\le j\le b`$ with $`d_{j-1}=\mu_p`$. Put any prescribed $`x\in F`$ at j and another element of F at $`j-1`$, with all of F placed by j. This is possible keeping the first a positions in Z and the last c in U, since $`a\lt p\le z\le b`$. A remaining test can only be at $`j-1`$ targeting x. Thus obstruction requires $`\mu_p>1`$ and
```math
 \Delta_R(x\mid V\setminus\{x\})\le \mu_p
 \qquad (x\in F).
 \tag{2}
```

## Finding a safe set meeting F in the last case

By (2), any $`\min\{p,m\}`$ elements of F contain a nonempty safe subset. Indeed, if all can be specified successively as above, use (2) for the last one. For $`p\le m`$ this gives the p term in G, and for $`p>m`$ the bound with m factors D suffices. Choose an inclusion-minimal nonempty safe set $`L\subseteq F`$ of size $`l\le m`$. Since $`B\le D`$, no singleton of F is safe. Thus $`l\ge2`$. If $`l\ge c`$ we can use L as U in case 3.

Suppose $`l\lt c`$, so $`m\ge c+1\ge4`$. Work on $`V\setminus L`$ with a set K called safe there when every $`y\in K`$ has $`\Delta_R(y\mid V\setminus(L\cup K))>D`$. This condition says exactly that $`L\cup K`$ is safe in V. We claim every set of size
```math
 t=\min\{b+1,m-l\}
```
there contains a nonempty such K. If one does not, specify all coordinates outside it and L freely, then specify its t coordinates successively at cost D each. Specify one element of L freely. Every nonempty proper subset of L is unsafe in V by minimality. Thus the remaining $`l-1`$ elements can be specified successively with at most D options each. For the very last one we have at most B options since it belongs to F.

Set $`h=t+l-2\ge\min\{b+1,m-2\}\ge s/2`$, using $`m\ge4`$. The resulting upper bound contradicts the assumed size of R, since
```math
 \frac{|R|}{n^r}
 \le \left(\frac Dn\right)^h\frac Bn
 \le \sqrt{\left(\frac Dn\right)^s\left(\frac Bn\right)^2}
 \le \max\left\{\frac G{n^r},\frac{B^2}{n^2}\right\}.
```
The set selection fact now gives K of size in $`[c-l,m-l]`$. Use $`L\cup K`$ in case 3, finishing the proof.
