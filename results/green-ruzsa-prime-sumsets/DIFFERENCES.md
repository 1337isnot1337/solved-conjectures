# Counting distinct difference sets modulo a prime

For a prime $`p=4m+2e+1`$ with $`e\in\{0,1\}`$ let

```math
       N=(p-1)/2=2m+e,\qquad
       \mathcal D_p=\{A-A:A\subseteq\mathbb Z/p\mathbb Z\}.
```

**Theorem.** There are positive finite constants $`c_0,c_1`$ and an absolute $`\eta>0`$ such that, as $`p`$ tends to infinity through odd primes,

```math
          |\mathcal D_p|=N\,2^m\left(c_e+O(2^{-\eta m})\right).
          \tag{1}
```

Section 5 specifies the two constants by limits of finite counts. In particular the answer is $`\Theta(p2^{p/4})`$.

This corrects the lower bound for $`k=l=1`$ in [Sargsyan 2012, Theorem 1](https://arxiv.org/pdf/1207.6374#page=1), [2013, Theorem 3](https://www.mathnet.ru/eng/dm1228) [2015, Theorems 2 and 3](https://www.mathnet.ru/eng/da814) and [2016, Theorem 5](https://www.mathnet.ru/eng/dm1370). The 2012 and 2016 bounds would give $`\gg 2^{p/3}`$, and the 2013 and 2015 papers would give $`\gg p^2 2^{p/3}`$. The [source notes](SOURCES.md) distinguish the other claims in those papers.

One can already see a problem in [2013, Lemma 5, pp. 154–155](https://www.mathnet.ru/php/getFT.phtml?jrnid=dm&option_lang=eng&paperid=1228&what=fullt#page=3). With $`L=\lfloor p/6\rfloor-1`$, take the progression $`[-2L,2L]`$ used in its proof. Every difference set is invariant under negation. Among **all** symmetric supersets of this progression there are only $`2^{N-2L}=2^{p/6+O(1)}`$ choices. Requiring exact containment as defined there can only lower this number. There is also an explicit collision in the asserted injection on p. 155. For $`p=29`$ and $`L=3`$ take $`B=\{-3,-2,-1,1,2,3\}`$ and $`B'=B\setminus\{1\}`$. Adjoining $`2L+1=7`$ to either gives exactly the same positive distances $`1,2,3,4,5,6,8,9,10`$. Translating a set of inputs leaves its differences unchanged.

The later [2016, Lemma 2, p. 73](https://www.mathnet.ru/php/getFT.phtml?jrnid=dm&option_lang=eng&paperid=1370&what=fullt#page=3) has a different collision. Take $`k=l=1`$ in that paper's notation. Put $`L=\lfloor p/3\rfloor-1`$ and $`x=2L+1`$. For every sufficiently large prime, the distinct singletons $`\{x-N\}`$ and $`\{x-N-1\}`$ lie in $`[0,L]`$. Adjoining $`x`$ to either gives difference set $`\{0,\pm N\}`$ since $`N+1\equiv -N\pmod p`$. To settle the count over **all** outputs we give a separate argument below.

Write $`\|z\|_p`$ for the least absolute value of a representative. For nonempty $`A`$ its output is determined by the distances

```math
             E(A)=\{\|x-y\|_p:x,y\in A,\ x\ne y\}\subseteq[1,N].
```

Integer intervals are inclusive, and $`I_r=\{0,\ldots,r-1\}`$. We will show that almost every output arises, up to scaling, from zero and a subset of a slightly enlarged interval $`[m,N]`$. Beyond $`N`$, two possible points give the same distance from zero. Section 3 handles the resulting loss of information.

## 1. Two counting tools

**Containers and removal.** We use two relations with three distinct vertices per edge.

* On disjoint copies of $`\mathbb Z_p`$ and $`[1,N]`$, use edges $`\{x,y,\|x-y\|_p\}`$ with $`x\ne y`$ in the first copy and the distance in the second.
* On three disjoint copies of $`I_r`$, use the relation $`s+d=u`$ in order.

In either case, writing $`n=p`$ or $`r`$ respectively, there are $`\Theta(n)`$ vertices, $`\Theta(n^2)`$ edges and at most two edges containing any specified pair of vertices. The independent sets are covered by $`2^{o(n)}`$ sets of vertices each spanning $`o(n^2)`$ edges. Indeed apply [Saxton and Thomason, Corollary 3.6](https://arxiv.org/pdf/1204.6595v3#page=14) with $`\tau=n^{-1/3}`$. The codegree function is $`O(1/(n\tau)+1/(n\tau^2))=O(n^{-1/3})`$, so we may take error $`n^{-1/6}`$ for large $`n`$. The logarithm of the count is $`O(n^{2/3}\log^2 n)`$.

Each such container can be made edge-free by deleting $`o(n)`$ vertices. For the first relation with parts $`P_0,B_0`$, apply [Green's arithmetic removal lemma, as stated by Král’, Serra and Vena, Theorem 1](https://arxiv.org/pdf/0804.4847#page=1) to $`P_0,-P_0,B_0\cup(-B_0)`$ in $`\mathbb Z_p`$. There are twice as many zero-sum triples as edges. Intersect the two cleaned copies of $`P_0`$ after undoing the sign, and retain a distance only if both its signs survive. For the second relation apply the same lemma modulo $`3r+1`$ with the third part negated. There is no wraparound. The deleted vertices may still belong to an independent set inside the original container. We keep track of these by allowing $`2^{o(n)}`$ choices on those positions.

**Comparing two counts.** We use the following elementary consequence of the binomial tail bound. Suppose a family of distinct outputs of size at least $`2^{b-o(n)}`$ is described both by inputs and by output bits, with at most $`b+o(n)`$ binary positions in each description. Fixed bits are free of cost. We choose one input per output. On either side we may discard any event of probability $`2^{-\Omega(n)}`$ under independent fair bits on all the available positions. Indeed such an event accounts for at most $`2^{b-\Omega(n)}`$ outputs, even when some of the bit strings are invalid.

In particular the following two patterns, on $`\Omega(n)`$ disjoint groups of bits, are impossible.

1. Either of two distinct input bits being one forces a given output bit to be one. For fair input the forcing event has probability $`3/4`$, whereas a fair output bit is one with probability $`1/2`$.
2. A single input bit being one forces two distinct output bits to be one. The respective probabilities are $`1/2`$ and $`1/4`$.

In each case use a frequency strictly between the two probabilities. The binomial lower tail for the forcing events and upper tail for the forced events together account for exponentially few outputs. Disjointness is required within each description. We need no independence between the descriptions.

## 2. The shape of a typical representation

Fix $`\delta=1/1000`$. Except for $`O(2^{m-\rho m})`$ outputs for some $`\rho>0`$, every nonempty difference set can be obtained by multiplying by a nonzero residue an output from

```math
               A=\{0\}\cup X,\qquad
               X\subseteq[m-\lfloor\delta m\rfloor,N+\lfloor\delta m\rfloor].
               \tag{2}
```

To prove this, suppose there is a sequence with at least $`2^{m-o(m)}`$ exceptional outputs. For each choose one input $`A`$. The union of $`A`$ and $`[1,N]\setminus E(A)`$ in the two parts of the first relation in Section 1 is independent. One common container $`P_0,B_0`$ accounts for at least $`2^{m-o(m)}`$ distinct exceptional outputs. Clean it to $`P,B`$ as in Section 1. Since either the input or the missing distances determine the output,

```math
 |P|,|B|\ge m-o(m),\qquad
 |P-P|+2|B|\le p,\qquad
 |P-P|\ge\min(p,2|P|-1).
```

The last inequality is Cauchy–Davenport. Thus $`|P|,|B|=m+o(m)`$ and $`|P-P|=2|P|+o(m)`$. This argument alone gives the upper bound $`2^{p/4+o(p)}`$ for the total count. A lower bound $`2^m`$ follows from $`\{0\}\cup X`$ for arbitrary $`X\subseteq[m+1,N]`$, since the distances above $`m`$ recover $`X`$.

Apply [Grynkiewicz, Theorem 1.3](https://arxiv.org/pdf/2402.15028#page=8) to $`P,-P`$. With $`h=|P-P|-2|P|=o(m)`$, both required inequalities

```math
             |P-P|\le 2.0527|P|-3,\qquad |P-P|\le p-9(h+3)
```

hold for large $`m`$. We get a progression containing $`P`$ of length at most $`|P|+h+1=m+o(m)`$. A common affine change of inputs scales the output sets bijectively and preserves exceptionality. Thus we may take this progression to be $`Q=[0,\ell-1]`$ with $`\ell=m+o(m)`$. The possible missing distances, after applying the same scaling to the distance pairs, are $`[m+1,N]`$ up to $`o(m)`$ positions. Indeed $`P`$ fills $`Q`$ up to $`o(m)`$ deletions, so $`P-P`$ contains all signed distances up to $`m-o(m)`$, and $`B`$ has size $`m+o(m)`$. This also applies to $`B_0`$.

Fix the outlier set $`F=A\setminus Q`$, leaving $`2^{m-o(m)}`$ outputs, as only $`o(m)`$ positions outside $`Q`$ were available. The input bits on $`Q`$ and the output presence bits on the transformed $`B_0`$ now satisfy the comparison principle in Section 1.

* All but $`o(m)`$ of $`[m+1,N]`$ must be attainable as distances from $`F`$ to $`Q`$. Otherwise linearly many output bits would be fixed, since $`F-F`$ is fixed and $`Q-Q`$ reaches only $`o(m)`$ positions there. In particular some $`f\in F`$ has distance $`N-o(m)`$ to a point of $`Q`$. In representatives $`[0,p-1]`$ this gives $`2m-o(m)\le f\le3m+o(m)`$.
* The point $`f`$ must be within $`o(m)`$ of $`2m`$ or $`3m`$. If $`2m+\epsilon m\le f\le3m-\epsilon m`$ along a subsequence for a fixed $`\epsilon>0`$, every distance $`d`$ in $`[N-\epsilon m/3,N]`$ has two possible points $`f\pm d`$ in $`Q`$ modulo $`p`$. These pairs are disjoint for distinct distances and all but $`o(m)`$ of the corresponding output bits are available. This contradicts pattern 1 of Section 1. Reflecting in $`Q`$ by $`x\mapsto\ell-1-x`$ if needed, take $`f=2m+o(m)`$.
* For all but $`o(m)`$ distances $`d\in[m+1,N]`$ the point $`f-d`$ lies in $`Q`$. Any second outlier $`g`$ at cyclic distance at least $`\epsilon m`$ from $`Q`$ would have $`\Omega(m)`$ distances in this range to $`Q`$. Indeed one may take $`0<\epsilon<1/4`$ and $`m+\epsilon m/2\le g\le4m-\epsilon m/2`$. As $`q`$ runs over $`Q`$, the interval of $`g-q`$ meets $`[m+1,p-m-1]`$ in $`\Omega(m)`$ positions, with at most two per distance. For each such available $`d`$ choose $`q=g\pm d\in Q`$. This point differs from $`f-d`$ except possibly for the unique solution of $`2d=f-g`$ modulo $`p`$. In these pairs each input point occurs at most twice, so greedily retain a linear number of disjoint pairs. Again pattern 1 gives a contradiction.

All remaining points of $`A`$ therefore lie in $`[-o(m),m+o(m)]`$ on the circle. Sending $`x`$ to $`f-x`$ gives (2), the required contradiction.

## 3. A strict bound at the two ends

Let $`k\ge1`$, $`r=25k+e+1`$ and $`R=r-k`$. Map $`I_r`$ onto $`I_R`$ by

```math
       \pi(u)=
       \begin{cases}
         u & u\lt R,
         \\ 2R-1-u & u\ge R.
       \end{cases}
```

For $`S,U\subseteq I_r`$ put

```math
            H=\pi(U),\qquad Z=S\cup((U-S)\cap I_r).
```

**Lemma.** For some $`\gamma>0`$ the number of distinct pairs $`(H,Z)`$ admitting a representation with $`11k\in S`$ or $`r-1\in U`$ is

```math
                        O(2^{(3r-k)/2-\gamma k}). \tag{3}
```

**Proof.** Otherwise along a sequence with $`k\to\infty`$ there are at least $`2^{(3r-k)/2-o(r)}`$ pairs with one fixed alternative. Choose one such representation per pair. With $`D=I_r\setminus Z`$ we have no solution of $`s+d=u`$ in $`S,D,U`$. Use Section 1 to pass to one container still giving $`2^{(3r-k)/2-o(r)}`$ pairs. Denote its cleaned parts by $`A,B,W`$, of sizes $`a,b,w`$. Thus

```math
                  (A+B)\cap W=\varnothing.
```

Counting by the input $`S,U`$ and by the output $`D,H`$ gives respectively

```math
   a+w\ge(3r-k)/2-o(r),\qquad
   b+|\pi(W)|\ge(3r-k)/2-o(r).
   \tag{4}
```

The $`o(r)`$ terms allow all deleted positions, including their images under $`\pi`$. We have $`w>0`$ by (4). Let $`j=\max W`$. The positions of $`A`$ and $`j-B`$ in $`[0,j]`$ are disjoint, so

```math
             a+b\le 2r-(j+1)\le 2r-w.
```

Adding (4) and using $`|\pi(W)|\le R`$ now forces equality up to $`o(r)`$ in all these bounds. In particular $`j+1=w+o(r)`$, so $`W`$ differs from the prefix $`I_w`$ in $`o(r)`$ positions. Write $`v=r-w`$. We have

```math
   |\pi(W)|=R-o(r),\qquad v\le k+o(r),\qquad
   a=R/2+v+o(r),\qquad b=(r+k)/2+o(r).
```

There are $`w-|\pi(W)|=k-v+o(r)`$ double fibers of $`\pi`$ inside $`W`$. If there were linearly many, either bit of $`U`$ in each fiber would force its corresponding $`H`$ bit. Pattern 1 of Section 1 with the two descriptions in (4) rules this out. Thus $`v=k+o(r)`$, and $`W`$ differs from $`I_R`$ by $`o(r)`$ positions.

Both $`A`$ and $`B`$ now differ from $`[R/2,r-1]`$ by $`o(r)`$ positions. For example, let $`x=\min A`$. At most $`o(r)`$ members of $`B`$ lie below $`R-x`$ since adding $`x`$ would put them in $`I_R\setminus W`$. Hence $`b\le r-R+x+o(r)`$ and $`x\ge R/2-o(r)`$. Conversely $`x\le r-a=R/2+o(r)`$. This proves the claim for $`A`$ by its size and symmetrically for $`B`$.

* Suppose $`r-1\in U`$. For $`x\in[R/2,r-1-R/2]`$ the bit $`x\in S`$ forces both $`x`$ and $`r-1-x`$ into $`Z`$. The interval has $`k+O(1)`$ positions. Discard the possible central singleton and take one per reflected pair. Except for $`o(r)`$ choices the input position is in $`A`$ and both output positions are in $`B`$. Pattern 2 of Section 1 is impossible.
* Suppose $`11k\in S`$. For $`d\in[R/2,R/2+k/2]`$, put $`u=11k+d`$. Then $`u\in I_R`$ for large $`k`$. The bit $`u\in U`$ forces both $`u\in H`$ and $`d\in Z`$. These positions are disjoint across the two output parts and distinct within each. All but $`o(r)`$ of these choices have $`d\in B`$ and $`u\in W`$, so both output bits are available in (4). Again pattern 2 is impossible.

This proves (3). The argument uses the actual endpoint in every chosen input, even if that position was deleted in cleaning.

## 4. Recovering the output from three intervals

We now use integer $`m`$ sufficiently large, $`e\in\{0,1\}`$ and $`p=4m+2e+1`$. Primality is unnecessary in this section and the next. For $`0\le k\le m/1000`$ let $`\mathcal F_k(m,e)`$ consist of the distance sets of

```math
                   \{0\}\cup X,\qquad X\subseteq[m-k,N+k].
```

For $`k\ge1`$ put $`M=m-12k`$ and use $`r,R`$ from Section 3. Thus $`N+k=2M+r-1`$, $`N=2M+R-1`$ and $`M>r`$. Decompose $`X`$ uniquely as

```math
         X=(M+S)\cup V\cup(2M+U),\qquad
         S\subseteq[11k,r-1],\quad V\subseteq[M+r,2M-1],
         \quad U\subseteq I_r.
```

The distances at least $`M`$ form exactly

```math
                     (M+Z)\cup V\cup(2M+H). \tag{5}
```

In fact distances to zero reflect the last $`k`$ positions by $`\pi`$, since $`p=2N+1`$. The span of $`X`$ is less than $`N`$. For two points in $`X`$ to differ by at least $`M`$ the larger must be at least $`2M`$ and the smaller at most $`M+r-1`$. This gives exactly the additional distances $`M+((U-S)\cap I_r)`$.

For some absolute $`\beta>0`$, at most $`O(2^{m-\beta k})`$ inputs in this model miss even one distance in $`[1,M-1]`$. Indeed choose fair bits on the interval of length $`n=m+2k+e+1`$. At distance $`d`$ there are $`n-d`$ pairs, forming a union of paths with a matching of size at least $`(n-d)/2`$. We have

```math
           2^n\sum_{d=1}^{M-1}(3/4)^{(n-d)/2}
                \ll 2^{m+2k}(3/4)^{7k}=O(2^{m-\beta k}),
```

where $`4(3/4)^7\lt1`$. Distances to zero can only help.

A member of $`\mathcal F_k(m,e)\setminus\mathcal F_{k-1}(m,e)`$ requires $`m-k\in X`$ or $`N+k\in X`$, precisely the alternatives in (3). Count the outputs with all distances below $`M`$ present by (5), with at most $`2^{M-r}`$ choices of $`V`$. Since

```math
          M-r+\frac{3r-k}{2}=m+\frac{e+1}{2},
```

there exists $`\sigma>0`$ with

```math
          |\mathcal F_k(m,e)\setminus\mathcal F_{k-1}(m,e)|
                         \ll 2^{m-\sigma k}. \tag{6}
```

We may and do take $`\sigma\le\beta`$.

## 5. Limiting constants

Let $`T_e(k)`$ be the number of distinct pairs $`(H,Z)`$ in Section 3 from **all** choices $`S\subseteq[11k,r-1]`$ and $`U\subseteq I_r`$, with neither endpoint required. Put

```math
              a_e(k)=2^{-12k-r}T_e(k).
```

For any $`m\ge1000k`$, (5) gives precisely $`2^{M-r}T_e(k)`$ different restrictions to distances at least $`M`$. Each is attainable by some input. Any extra full output beyond one per restriction must be paid for by an input missing a smaller distance, as at most one full output per restriction includes every smaller distance. Therefore

```math
              2^{-m}|\mathcal F_k(m,e)|=a_e(k)+O(2^{-\sigma k}).
```

For integers $`l>k\ge1`$ use a common $`m\ge1000l`$. Summing (6) shows $`|a_e(l)-a_e(k)|\ll2^{-\sigma k}`$. Consequently

```math
         c_e=\lim_{k\to\infty}a_e(k),\qquad
         2^{-m}|\mathcal F_k(m,e)|=c_e+O(2^{-\sigma k}).
```

Both constants are finite and at least $`2^e`$ by the construction with $`X\subseteq[m+1,N]`$ in Section 2.

## 6. Different directions

Return to primes. Take $`k=\lfloor m/1000\rfloor`$. By Section 2 we need only dilate the outputs in $`\mathcal F_k(m,e)`$, apart from an exponentially small error on the scale $`2^m`$. Restore zero and both signs to each output. Keep just those containing all positive distances below $`M`$. Section 4 bounds the discard by $`O(2^{m-\beta k})`$ per direction. Each retained output has its missing residues in the cyclic interval $`[M,p-M]`$ of length $`b=p-2M+1\le 2.03m`$ for large $`m`$.

Take one multiplier from each of the $`N`$ pairs of opposite nonzero residues. Two different such directions have missing intervals, after scaling, intersecting in at most $`9b/10`$ points. For clarity, the argument from [the sumset proof, Section 3](PROOF.md#3-affine-images-and-their-overlaps) also works here with $`b`$ slightly above $`p/2`$. Normalize to steps one and $`d\not\equiv\pm1`$, and let $`a`$ be the number in the first progression outside the second. Comparing each progression with its translate by $`jd`$ gives

```math
                  \min(b,p-b,\|jd\|_p)\le 2a+j.
```

If $`a\lt b/10`$, first take $`j=1`$ to get $`2\le q=\|d\|_p\le 2a+1`$. Then $`j=\lceil b/(2q)\rceil\le b/4+1`$ gives $`b/2\le jq\lt0.71b\lt p/2`$ for large $`m`$. As $`p-b>b/2`$ this contradicts the bound.

Each common missing set is symmetric, excludes zero and lies in this intersection. There are at most $`2^{9b/20}`$ such sets. Summing the per-direction counts and subtracting at most $`N^2 2^{9b/20}`$ for overlaps gives (1), since $`9b/20\le0.914m`$ and all errors absorb polynomial factors after reducing the exponent saving. The empty input adds one output. This completes the proof.
