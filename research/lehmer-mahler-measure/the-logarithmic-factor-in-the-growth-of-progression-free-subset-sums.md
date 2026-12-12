# Subset sums without a long progression have exponential rate at least a constant times log k over k

Let $`a_1,\ldots,a_n`$ be nonzero elements of a torsion-free abelian group or of $`\mathbb F_p`$ under addition. Repeated elements are allowed. Let $`S`$ denote their ordinary subset sums, including zero, and put $`K=|S|`$ and $`h=(\ln K)/n`$. There is an absolute $`c>0`$ such that for every $`k\ge3`$, with $`k\le p`$ in the prime field, one has

```math
 S\ \text{contains no arithmetic progression of } k\text{ distinct terms}
              \quad\Longrightarrow\quad
             h\ge c\,\frac{\ln k}{k}.                                      \tag{1}
```

In particular, as $`h\to0`$ the longest progression has at least $`c'\ln(1/h)/h`$ terms, provided a prime modulus is large enough for this length. In the prime application $`n=\lfloor\log_2p\rfloor`$ this proviso holds for all sufficiently large primes since $`K\ge2`$ implies $`1/h\le n/\ln2`$. The proof counts distinct endpoints directly. Its constants are absolute across the lists, their lengths and the target lengths.

For distinct positive integer generators, inequality (1) answers the support-growth question posed in equation (7.2) of Korsky's preprint. [Korsky, Section 7, equation (7.2)](https://arxiv.org/html/2606.24139v1#S7.E2)

For a geometric list the same scale occurs in exponentially many directions through a single ordinary endpoint, as quantified below. This strengthens the elementary consecutive-residue bound of order $`1/h`$. To prove Lehmer by the progression criterion, the lengths would have to diverge with the prime in one fixed positive rate band. [The fixed-band criterion, PR #1334](https://github.com/1337isnot1337/solved-conjectures/pull/1334)

## A collision between positional encodings gives a long progression

For a set of indices $`T`$, write $`A=S_T`$ for its binary subset sums and $`G_Q(T)`$ for all sums on those indices with integer digits from zero through $`Q`$. The set $`G_Q(T)`$ is the sum of $`Q`$ copies of $`A`$. Suppose a translate of $`G_Q(T)`$ lies in $`S`$. For $`4\le Q<k`$ put

```math
 b=1+\lceil 8k/Q\rceil,\qquad
 t_Q=1+\left\lfloor\frac{\ln(Q/4)}{\ln b}\right\rfloor .
```

For $`Q=1,2`$ set $`t_Q=1`$. If $`S`$ contains no $`k`$-term progression then

```math
                         |S_T|^{t_Q}\le K .                                \tag{2}
```

Indeed the map from $`A^{t_Q}`$ sending $`(a_0,\ldots,a_{t_Q-1})`$ to $`\sum_{i<t_Q} b^i a_i`$ has image in $`G_Q(T)`$. When $`Q\ge4`$, the sum of its place values is at most $`2b^{t_Q-1}\le Q/2`$. Suppose two distinct tuples have the same value, and let $`j`$ be the highest position at which their **endpoints** differ. Put $`u=a_j-a'_j\ne0`$, and let $`v=\sum_{i<j}b^i(a_i-a'_i)`$. Then $`b^j u=-v`$. In the original generators on $`T`$, the endpoint $`u`$ has a signed representation $`U`$ with coefficients of absolute value at most one, and $`v`$ has a representation $`V`$ with coefficients of absolute value at most $`(b^j-1)/(b-1)`$.

For $`0\le l<k`$, the vector

```math
                 (l\bmod b^j)U-\lfloor l/b^j\rfloor V
```

represents $`l u`$. In each coordinate, its range as $`l`$ varies has diameter at most $`b^j-1+(k-1)/(b-1)\le3Q/8`$. Subtracting the minimum in each coordinate places all the vectors simultaneously in $`[0,Q]^T`$. Their images form a progression of $`k`$ distinct terms since $`u\ne0`$. This proves injectivity under the hypothesis and hence (2). The case $`t_Q=1`$ follows directly.

## Finding a larger digit box inside an ordinary one

Fix $`T`$ of size $`N`$. One fiber of the binary endpoint map on $`T`$ has at least $`2^N/|S_T|`$ binary words. A family of binary words *shatters* a set of indices if its restrictions realize all binary patterns there. A family with largest shattered size $`d`$ contains at most $`\sum_{i\le d}\binom Ni`$ words. For completeness, split on the last coordinate. The union of the two resulting families has shattered size at most $`d`$, while their intersection has shattered size at most $`d-1`$ since both last-bit values are then available. Induction and Pascal's identity give the bound.

If $`d<N/2`$, the binomial lower-tail inequality bounds this sum by $`2^N\exp(-2(N/2-d)^2/N)`$. One derivation applies the exponential Markov inequality to centered fair bits, using $`\cosh(v/2)\le e^{v^2/8}`$, and minimizes the resulting bound over $`v>0`$. The fiber therefore shatters a set of at least $`N/2-\sqrt{N\ln|S_T|/2}`$ indices. Pass to a subset $`T'`$ of size $`N'=\min(d,\lfloor N/2\rfloor)`$. This gives

```math
       \frac N2-\sqrt{\frac{N\ln |S_T|}{2}}\ \le N'\le\frac N2 .            \tag{3}
```

For $`N>0`$, the trimmed size still satisfies the lower bound since $`|S_T|\ge2`$, so the square root exceeds $`1/2`$. For $`N=0`$ take the empty set.

If $`x`$ is the endpoint of the fiber, $`S_T`$ contains $`x+S_{T'}-S_{T'}`$. In fact one may prescribe any binary pattern on $`T'`$ in a word attaining $`x`$, and replace it by any other pattern there. Complementing all digits identifies $`S_{T'}-S_{T'}`$ with a translate of $`G_2(T')`$. Taking $`Q`$ copies now shows that $`G_Q(T)`$ contains a translate of $`G_{2Q}(T')`$.

## Summing the losses

Start at $`Q=1`$ with all $`n`$ sites. Iterate (3) at the dyadic caps until the first $`Q_f\ge k-1`$. Write $`T_Q`$ for the retained set and $`u_Q=Q|T_Q|/n`$. Then $`u_1=1`$, $`0\le u_Q\le1`$, and a translate of every $`G_Q(T_Q)`$ lies inside $`S`$. Combining (2) and (3) gives

```math
       u_{2Q}\ge u_Q-\sqrt{2u_Q Qh/t_Q}
                \ge u_Q-\sqrt{2Qh/t_Q}.
```

In the absence of a $`k`$-term progression the last retained set is empty, since a single retained generator would give $`k`$ distinct multiples. Hence

```math
          1\le\sqrt{2h}\sum_{\substack{Q\lt Q_f\\ Q\ {\rm dyadic}}}
                                  \sqrt{Q/t_Q}.                           \tag{4}
```

The sum is at most $`C\sqrt{k/\ln k}`$ for an absolute $`C`$. For $`Q<\sqrt k`$ it is at most a geometric sum of order $`k^{1/4}`$. For $`\sqrt k\le Q<Q_f`$, when $`k`$ is sufficiently large, $`\ln(Q/4)\ge c_0\ln k`$, and $`\ln b\le\ln(10k/Q)`$. Thus $`t_Q\ge c_1\ln k/(1+\ln(k/Q))`$. With $`Q_* = Q_f/2`$ and $`Q=2^{-j}Q_*`$, one has $`(k-1)/2\le Q_*<k`$. The contribution from this range is bounded by

```math
       C_1\sqrt{\frac{k}{\ln k}}\sum_{j\ge0}2^{-j/2}\sqrt{j+1}.
```

This series converges. Enlarging the absolute constant covers the bounded remaining $`k`$. Inequality (4) proves (1). It also gives the explicit finite lower bound $`1/(2(\sum_Q\sqrt{Q/t_Q})^2)`$ for $`h`$.

## The integer extremal problem and sharpness

Let $`g_k(n)`$ be the least $`N`$ for which some $`n`$ distinct positive integers at most $`N`$ have subset sums avoiding a nonconstant $`k`$-term progression. These sums lie in $`[0,nN]`$. Therefore

```math
 g_k(n)\ge\frac{\exp(cn\ln k/k)-1}{n},\qquad
 \liminf_{n\to\infty}\frac{\ln g_k(n)}n\ge c\,\frac{\ln k}{k}.
```

Korsky's distinct-generator construction gives the upper bound $`(2+o(1))\ln k/k`$ on the corresponding limit superior as $`k\to\infty`$. Thus the lower and upper exponential rates have the same order in $`k`$. [Korsky, Theorem 1.3 and Corollary 1.4](https://arxiv.org/html/2606.24139v1#S1)

The exponential rate actually has a limit for each fixed $`k`$. Let $`W_k(n)`$ be the minimum total sum of an admissible set of $`n`$ distinct positive integers. Then $`g_k(n)\le W_k(n)\le n g_k(n)`$. Given minimizers $`A,B`$ at lengths $`n,m`$, take $`A\cup (2W_k(n)+1)B`$. The generators are distinct. Every three-point equality among its endpoints separates into the corresponding equalities on the two blocks, since the second difference of the lower block has magnitude at most $`2W_k(n)`$. A nonconstant progression therefore projects to one of the same length in at least one block. The new list is admissible and its total gives

```math
             1+2W_k(n+m)\le (1+2W_k(n))(1+2W_k(m)).
```

Subadditivity yields the limit of $`n^{-1}\ln(1+2W_k(n))`$, hence of $`n^{-1}\ln g_k(n)`$. Combining the bounds determines the order of this limit as $`k\to\infty`$. The optimal leading constant remains undetermined.

A simple repeated-generator example also gives sharpness at the prime width itself. For fixed $`k\ge5`$ put $`m=k-2`$ and $`B=2m+1`$. Use $`m`$ copies of each successive $`B^j`$, stopping after $`n=\lfloor\log_2p\rfloor`$ sites. The possible digits in each full position are exactly $`0,\ldots,m`$. Since $`B^{1/m}<2`$, all integer endpoints are $`O_k(B^{n/m})=o(p)`$, so every three-point midpoint equality is preserved by reduction for sufficiently large primes. In a native midpoint equality the absolute second difference of each digit is at most $`2m<B`$, so reducing successively modulo $`B`$ shows that all digit second differences vanish. A nonconstant progression must vary in some digit, giving length at most $`m+1=k-1`$, and an entire single digit attains it. The support rate tends to $`\ln(k-1)/(k-2)`$. These lists establish the scale of (1) for general prime-field generators. The Lehmer criterion uses the additional condition that the generators are successive powers of one element.

## Many directions through one midpoint for a power list

Now take $`a_i=y^{i-1}`$ in $`\mathbb F_p`$, $`y\ne0`$. There is an absolute $`c_2>0`$ with the following property. For any odd $`3\le k\le p`$ such that $`h\le c_2\ln k/k`$, there is $`z\in S`$ for which

```math
 \left|\left\{v\in\mathbb F_p:
 z+jv\in S\text{ for every integer }|j|\le(k-1)/2\right\}\right|
                   \ \ge\ \exp\!\left(\frac{nh}{16k}\right).              \tag{5}
```

The count includes zero and both signs of a nonzero direction. In particular it gives at least $`(\exp(nh/(16k))-1)/2`$ unoriented nonzero directions. At fixed sufficiently small $`h`$, the length can be taken of order $`\ln(1/h)/h`$ and the number of directions grows exponentially with $`n`$.

Let $`J`$ be the maximum of the cardinality on the left over $`z\in S`$. For any even cap $`Q\ge4`$, center its translated box at the endpoint $`z`$ represented by the vector with every digit $`Q/2`$. Consider a collision of positional encodings as in (2). For $`0\le l\le(k-1)/2`$, every coordinate of the displayed representative of $`lu`$ has absolute value at most $`3Q/8`$. Using its negative for $`-lu`$ shows that the difference $`u`$ belongs to the direction set counted at this same $`z`$, independently of which collision was used.

On $`A=S_T`$, join two different endpoints when their difference is in that direction set. This graph has degree at most $`J-1`$. Greedy selection gives an independent set of at least $`|A|/J`$ endpoints. The positional encoding restricted to tuples from this set is injective, since a collision would put the two different highest digits on an edge. At every stage of the preceding iteration we may therefore use $`\ln |S_T|\le(\ln K)/t_Q+\ln J`$. For $`Q=1,2`$ the trivial size bound suffices. Write $`g=(\ln J)/n`$. Now (3) gives

```math
      u_{Q_f}\ge 1-C_2\sqrt{hk/\ln k}-C_3\sqrt{kg}.
```

Here $`\sum_{Q\lt Q_f}\sqrt Q\le C_4\sqrt k`$ bounds the extra term. If $`g<h/(16k)`$ and $`c_2`$ is sufficiently small, the right-hand side is at least $`1/2`$. Thus the last mask $`T`$ has at least $`n/(2Q_f)>n/(4k)`$ sites.

For this last step we use the geometric list. Every mask $`T\subseteq[0,n)`$ of powers satisfies

```math
                (2n-1)\ln |S_T|\ge |T|\ln K .                             \tag{6}
```

Choose a uniform full endpoint and its lexicographically first binary representation. Its restrictions to any subset of positions are themselves first representations of their partial sums, since a lexicographically smaller replacement improves the full word. Consequently the entropy of a restriction is at most the logarithm of the number of partial sums. Take the $`2n-1`$ translates of $`T`$ by integers between $`-(n-1)`$ and $`n-1`$, intersected with the original window. Each position is covered $`|T|`$ times. By the entropy chain rule, the entropy of each restriction is at least the sum of the full word's conditional site entropies over the retained positions, since fewer preceding bits are conditioned on. Summing gives at least $`|T|\ln K`$. Each translated mask has at most $`|S_T|`$ partial sums because translation of exponents multiplies by one nonzero scalar, and clipping can only reduce the count. This proves (6).

At the center of the last box, every direction in $`S_T-S_T`$ gives a centered $`k`$-term progression because $`Q_f\ge k-1`$. Hence $`\ln J\ge\ln |S_T|\ge |T|\ln K/(2n-1)>nh/(8k)`$, contradicting $`g<h/(16k)`$. This proves (5).

Equivalently, for every such nonzero direction the cycle with that step, restricted to $`S`$ and given zero boundary values, has a path with at least $`k`$ vertices, or is the whole cycle. The first Dirichlet eigenvalue of the normalized Laplacian is therefore at most $`1-\cos(\pi/(k+1))`$. In the case of a proper subset the path statement follows by splitting the step cycle into its maximal occupied runs. A sine vector on a run gives the eigenvalue formula. When $`h\to0`$ at the original prime width, one can take $`k\asymp \ln(1/h)/h`$, giving a first eigenvalue $`O(h^2/\ln^2(1/h))`$ in all the directions counted by (5).
