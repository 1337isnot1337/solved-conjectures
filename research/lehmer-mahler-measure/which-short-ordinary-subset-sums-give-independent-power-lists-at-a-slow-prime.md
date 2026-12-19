# Independent power lists from short ordinary subset sums at a slow prime

Let $n=\lfloor\log_2p\rfloor$ and $A=S_n(y)$ be the ordinary binary subset sums of $1,y,\ldots,y^{n-1}$ in $C_p$. There is a density-one set of primes with the following property on every sequence of multipliers of order above $p^{1/3}$ with $\ln|A|=o(n)$. The two explicit elements
```math
           u=1+y+y^2,\qquad v=1+y^3+y^6
```
belong to $S_7(y)$. One can use binary digits on their powers while retaining **the entire original endpoint** as an independently decodable coordinate. Here and throughout, different ordinary endpoints are counted once even if they have several binary representations.

More precisely take two binary tapes of lengths $L,M$ and shift their starting exponents by $g=\lceil C\ln(2n)\rceil$ for an absolute $C$. Encode the two tapes $U,V$ (viewed as binary polynomials starting at exponent zero) and any $a\in A$ by
```math
                   a+u^g U(u)+v^g V(v)\pmod p.                         \tag{1}
```
For fixed $\varepsilon>0$ the following hold for all sufficiently large sequence members.

* If $(L+M)\ln3\le(1-\varepsilon)\ln p$, every tape pair and every ordinary endpoint are jointly decodable.
* If $(L+M)\ln2\le(1-\varepsilon)\ln p$, one can keep a $1-o(1)$ fraction of the tape pairs and decode all of them jointly with every $a\in A$. The retained family here is a subset of the pairs.
* If $\max(L,M)\ln2+\min(L,M)\ln3\le(1-\varepsilon)\ln p$, one can keep the full shorter tape and a $1-o(1)$ fraction of the longer tape, as a Cartesian product, jointly with every $a\in A$.

Thus the translates of the same ordinary subset-sum set indexed by the retained tapes are pairwise disjoint. Counting gives the necessary bound $\ln |A|+(L+M)\ln2\le\ln p+o(1)$ when a $1-o(1)$ fraction of all pairs is kept. Since $\ln|A|=o(n)$ here, the second assertion reaches every fixed fraction below this counting threshold in the leading exponent. The same three claims hold for $u=1+y$, $v=1-y$.

## Native separation on two arcs

Use a nontorsion reciprocal algebraic unit $\alpha$ with $H=\ln M(\alpha)\to0$ reproducing the ordinary endpoint partition at $y$. The finite-prime construction below explains the uniform choice. At any two fixed open arcs on the unit circle we may choose conjugates arbitrarily close to the arcs with modulus at most one. Indeed all conjugate moduli lie in $[e^{-H},e^H]$, Bilu's equidistribution theorem gives conjugates in each angular interval, and reciprocal conjugation $z\mapsto1/\overline z$ preserves its argument. The degrees tend to infinity by Northcott finiteness. [Bilu's theorem](https://people.math.harvard.edu/~demarco/Math295/Bilu_equidistribution.pdf)

For $F=1+T+T^2$ and $G=1+T^3+T^6$, take the arcs at $e^{2\pi i/9}$ and $e^{2\pi i/3}$. At the first point $G=0$ and $|F|=1+2\cos(2\pi/9)>2$. At the second $F=0$ and $G=3$. On sufficiently small neighborhoods, the dominant base has modulus at least $R>2$ and the other base has modulus at most $1/2$, with absolute constants. A nonzero signed polynomial $W$ of degree $h$ at the dominant base $w$ satisfies
```math
             |W(w)|\ge |w|^h(1-1/(R-1)).
```
The other tape contributes at most two in modulus even before inserting the guard. The difference of two ordinary endpoints has modulus at most $n$ at the chosen nonexpanding conjugate. Choose $C$ large enough that the dominant separation after the guard exceeds $n+2$. Testing in the first embedding rules out different first tapes, and testing in the second rules out different second tapes. Native decoding holds at **all** tape lengths.

For $F=1+T$, $G=1-T$ use an arc at $z_0=e^{i\pi/6}$ and another at $-z_0$. At the first point $|G|<3/5$ and $w=F(z_0)=R e^{i\pi/12}$, where $R=2\cos(\pi/12)>1.9$. Although $R<2$, projection onto the real axis gives
```math
 \sum_{j\ge1}|\Re w^{-j}|\le
 \Re\frac1{w-1}+\frac{2R^{-6}}{R-1}
 =\cos(\pi/6)+\frac{2R^{-6}}{R-1}<1.
```
Indeed only indices $j\ge7$ can have negative real part. By continuity, on a fixed neighborhood we still have $|w|>1.8$ and a fixed positive margin below one in this sum. Normalize a signed difference of degree $h$ by its leading term to see $|W(w)|\ge c|w|^h$. The second arc interchanges the two bases. The same logarithmic guard works.

## Counting nonnative equalities in the prime field

We give the details because a separate entropy estimate on each shifted base would not ensure that all ordinary endpoints can be retained. On a dyad $X\le p\le2X$ there are only $O(1)$ possible natural widths $n$. For a fixed sufficiently small $s>0$ restrict attention to $|S_n(y)|\le e^{sn}$. A collision at width $w=\lceil sn/\ln2\rceil+1$ exists. List all monic irreducible factors of normalized nonzero signed polynomials of that width with initial monomials stripped. There are $O(w3^w)=X^{O(s)+o(1)}$ candidates, all with unit constant term. For each candidate take one native binary representative for up to $\lfloor e^{sn}\rfloor+1$ distinct endpoints at width $n$, exhausting the endpoint set if it is smaller. The nonzero norms of the pair differences have logarithm bounded by a polynomial in $n$, because the degree is at most $w$ and the factor has Mahler measure at most $w$. Exclude the dyadic primes dividing any of these norms. There are $X^{O(s)+o(1)}$ such primes. At a remaining mark, a factor $P$ of the short collision vanishes at $y$. The chosen representatives at a root $\alpha$ of $P$ remain distinct modulo $p$, so they exhaust the native endpoint set and the entire ordinary equality partition agrees with the prime one. A cyclotomic factor is ruled out by the order cutoff and the bound on its degree, using $j\le2\varphi(j)^2$. [Ordinary transfer and representative sieve](https://github.com/1337isnot1337/solved-conjectures/blob/2f13ccb0c7c96d2f5941c1104ea36bd3446d36ab/research/lehmer-mahler-measure/independent-positions-and-the-boundary-integral-for-binary-subset-sums.md#transferring-the-equalities-at-a-slow-base)

Write $\delta=\sqrt{1-e^{-2H}}$ and $I(H)=\tfrac12[(1+\delta)\ln(1+\delta)+(1-\delta)\ln(1-\delta)]$. The fair-word atom bound $|S_n(\alpha)|\ge e^{nI(H)}$, with $I$ increasing and positive away from zero, gives uniformly small $H$ as $s\downarrow0$. Smyth's gap for nonreciprocal algebraic integers makes all these small units reciprocal. Thus the two arcs and the native guard apply for sufficiently small $s$. Keep only candidates with at most $e^{sn}$ native ordinary endpoints. The set of their native endpoint differences contains at most $e^{2sn}$ values per candidate; choose just one polynomial representative for each. [Native peak estimate](https://github.com/1337isnot1337/solved-conjectures/blob/9234c3d64588882fc69b77c79579e583a1ebf51a/research/lehmer-mahler-measure/the-sharp-lehmer-bound-and-signed-polynomial-gcds.md#a-bound-on-the-largest-binary-word-fiber) · [Smyth's nonreciprocal bound](https://arxiv.org/abs/math/0701397)

For distinct tape pairs and a native ordinary difference $D$, the mixed difference
```math
 D(\alpha)+F(\alpha)^g W(F(\alpha))+G(\alpha)^g Z(G(\alpha))
```
is a nonzero algebraic integer by native separation. Here $W,Z$ are the respective tape differences. Its log absolute norm is bounded by a polynomial in $n$ uniformly over the catalogue and tape lengths at most $n$. Indeed $D$ has signed coefficients at width $n$, $F,G$ have fixed degrees and coefficient sums, $g=O(\ln n)$, and $\ln M(\alpha)\le\ln w$. Apply the triangle inequality in each embedding and multiply. Every such nonzero norm has at most polynomially many dyadic prime divisors. An ordinary difference alone can never yield a new collision at the marked primes, by the first sieve.

For the first assertion there are at most $3^{L+M}$ signed tape differences. Excluding all primes dividing any of the relevant norms therefore costs at most $X^{1-\varepsilon+O(s)+o(1)}$ primes. For the second put $`D_* =L+M`$. Count ordered distinct pairs of tape pairs, at most $`2^{2D_*}`$. Summed over the dyadic primes, the number of tape pairs participating in any extra equality, divided by $`2^{D_*}`$, is at most $`X^{O(s)+o(1)}2^{D_*}`$. This union already includes all catalogue members and all ordinary differences. Markov's inequality excludes $o(X/\ln X)$ primes while making the participating fraction $o(1)$ for $s$ sufficiently small relative to $\varepsilon$. Delete the participating pairs.

For the third assertion take $L\ge M$. Differences in the shorter tape alone are handled by an exact sieve costing $X^{O(s)+o(1)}3^M$. For two different longer tapes test their difference against every shorter-tape signed difference. There are at most $2^{2L}3^M$ such labeled tests before the catalogue and ordinary difference costs. Dividing by $2^L$ and applying the same averaging argument makes the fraction of participating longer tapes $o(1)$. The shorter tape is unrestricted. Interchange the two tapes if $M>L$.

The polynomially many choices of lengths do not affect these estimates. To take one density-one prime set for all fixed margins, enforce the tests for margins $1/j$, choosing for each $j$ a sufficiently small fixed threshold $s_j$ so the exclusions on a large dyad are $O_j(X^{1-1/(3j)})$. Enforce the first $J_X$ tests with $J_X\to\infty$ sufficiently slowly that the union still has density zero. Any slow sequence eventually passes each fixed threshold. The same diagonal construction accommodates every fixed finite number of tapes below.

## Any fixed number of multiplier choices inside the ordinary sumset

For $r\ge2$ fixed use the following $r$ binary subset sums, all in the first $3^r$ positions:
```math
 F_j(T)=\prod_{0\le k\lt r,\ k\ne j}
              (1+T^{3^k}+T^{2\cdot3^k}),\qquad 0\le j\lt r.
```
Uniqueness of base-three digits makes the coefficients binary. At $\zeta_j=\exp(2\pi i/3^{j+1})$ all $F_k$ for $k\ne j$ vanish, whereas
```math
 |F_j(\zeta_j)|=3^{r-1-j}\frac{\sqrt3}{2\sin(\pi/3^{j+1})}
                  \ge\frac{3^r\sqrt3}{2\pi}>2 .
```
Use small fixed neighborhoods where the other $r-1$ bases each have modulus less than $1/2$. A logarithmic guard then dominates all their contributions and the original endpoint differences. The first two assertions of the theorem hold verbatim with the sum of the tape lengths. For the Cartesian version keep the longest tape up to a vanishing fraction, and keep every word on all other tapes, under the condition $L_{\max}\ln2+(\sum_jL_j-L_{\max})\ln3\le(1-\varepsilon)\ln p$. The proof counts differences on all tapes except the longest, just as above.

These conclusions describe multiplicative growth from explicit elements already inside the original subset-sum set. Exponentiating these elements uses new operations. The estimate needed for Lehmer concerns the original binary sums under addition alone, and remains open.

## The sphere-packing threshold in the ordinary endpoint Cayley graph

Use $A-A$ as the generating set of the additive cycle and put $B_k(y)=k(A-A)$ for its radius-$`k`$ ball, with $`B_0=\{0\}`$. The centers now are the sums of the shifted tapes alone. A message can be decoded after arbitrary errors in $B_k$ precisely when its translate of $B_k$ is disjoint from the translates for the other messages. For every fixed $\varepsilon>0$, on the same slow sequences, the following hold simultaneously at **all nonnegative integer radii**.

1. If $\ln|B_k(y)|+(L+M)\ln2\le(1-\varepsilon)\ln p$, choose $g=\lceil C\ln((2n+2)(2k+1))\rceil$. A $1-o(1)$ fraction of the tape pairs give pairwise distances greater than $2k$ in the original endpoint graph. Thus they correct any $k$ steps with jumps in $A-A$.
2. With $(L+M)\ln3$ in the condition, every tape pair works. With $\max(L,M)\ln2+\min(L,M)\ln3$ in the condition the full shorter tape works independently of a $1-o(1)$ fraction of the longer tape.
3. Conversely any perfectly decodable family of those tape pairs, even with arbitrary centers instead, has size at most $p/|B_k(y)|$. If $\ln|B_k(y)|+(L+M)\ln2\ge(1+\varepsilon)\ln p$, its fraction is at most $p^{-\varepsilon}$.

The guard is $o(n)$ under the sufficient conditions. These conclusions extend to every fixed number of the explicit binary subset sums constructed above. The logarithmic capacity in part 1 is the actual ball volume; no cardinality bound of the form $|A|^{2k}$ is required.

Two uniform facts make the all-radii claim possible. First, at every multiplier and every $k\ge1$,
```math
        B_{2k}\subset B_k+(2k+1)B_1,\qquad
        |B_{2k}|\le |B_k|\,|A|^2 .
```
Here $(2k+1)B_1$ denotes the scalar dilation $`\{(2k+1)b:b\in B_1\}`$. The ball $B_s$ consists exactly of the sums with coefficients in $[-s,s]$. Each coefficient through $2k$ in absolute value can be written as a centered digit through $k$ plus $2k+1$ times a signed digit. Their logarithms thus differ by $o(\ln p)$ at a slow mark. This elementary fact alone supplies the same leading packing exponent by an unrestricted greedy choice of centers. The assertions above realize it with independently prescribed multiplier choices, fixed tape lengths and almost every input message.

Second, fix $0<\tau<1$ and a catalogue candidate with $d=\deg\alpha\le n$. There is a last integer $J_\alpha$ with $|B_{J_\alpha}(\alpha)|\le2X^\tau$. It exists because the balls are nested and their sizes are at least $2J+1$ from the first site alone. At radius $J_\alpha+1$ select $m=\lfloor 2X^\tau\rfloor+1$ distinct native representatives. They have digit bound at most $2X^\tau+1$ and width $n$, so their nonzero pair-difference norms have log magnitude polynomial in $n$. Summed over dyadic primes and all catalogue candidates, the number of ordered pairs colliding at any reducing root is at most $m^2X^{O(s)+o(1)}$, counting a prime once for each candidate and pair. If at any such root the reduced ball of this radius has at most $X^\tau$ elements, Cauchy–Schwarz gives at least $m^2/X^\tau-m\ge m$ ordered distinct colliding pairs. This excludes at most $X^{\tau+O(s)+o(1)}$ primes. At each remaining mark, for every $j$ with $|B_j(y)|\le X^\tau$ one has $j\le J_\alpha$ and $|B_j(\alpha)|\le2X^\tau$. This argument needs approximate cardinality control, which allows the full range $\tau<1$.

For any part 1 pair of lengths choose $\tau$ from a fixed grid of mesh below $\varepsilon/16$ that bounds $\ln|B_{2k}(y)|/\ln X$ from above with error below $\varepsilon/8$, including at small ball sizes. One can take $\tau\le1-\varepsilon/2$ for sufficiently slow marks. Apply the preceding observation to $j=2k$. Every error difference lifts to a member of $B_{J_\alpha}(\alpha)$, a single list of size at most $2X^\tau$ sufficient for all radii in this volume bin. For the sieve at a given guard $g$, use only members of this list admitting a representative of height at most $2k'$ for some radius $k'$ with that guard, $2k'\le J_\alpha$. The largest such $k'$ suffices. Its nonexpanding-coordinate bound is $2k'n$, dominated by the guard in the two native separation tests. This avoids counting any native zero as a spurious reduction. Repeat the ordered tape-pair sieve above with $X^\tau$ in place of the ordinary difference count. The normalized dyadic sum is at most $2^{L+M}X^{\tau+O(s)+o(1)}$, a power below $X$ by the capacity condition. For parts 2 and the independent shorter tape use the corresponding signed-difference counts. There are only $O(n)$ guards since $J_\alpha\le2X^\tau$, and only a fixed number of bins for a fixed margin. This proves simultaneity in the radius after the same density-one diagonalization.

Finally the first $d$ powers are linearly independent over $\mathbb Q$, giving $|B_{2k}(\alpha)|\ge(4k+1)^d$. In the admissible bins this gives $\ln(2k+1)=O(1+\ln p/d)$, and $d\to\infty$ for a slow sequence. Thus $g=O(\ln n+\ln p/d)=o(n)$. In particular one can correct a diverging number of original endpoint steps even under the elementary estimate $|B_k(y)|\le|A|^{2k}$, for instance $k=\lfloor \varepsilon\ln p/(8\ln |A|)\rfloor$ with a corresponding fixed bit-rate margin. What remains open is a uniform lower bound on the size of the original generating set $A$ itself.
