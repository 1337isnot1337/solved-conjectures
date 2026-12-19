# How many prime readings of positive representations of one detect Lehmer

Take the fixed positive number $`q=1/\beta`$, where $`\beta=1.324717957\ldots`$ is the real root of $`T^3-T-1`$. For $`n=\lfloor\log_2p\rfloor`$ keep only width-$`n`$ binary words $`F`$ satisfying $`F(q)=1`$. These positive representations of one are independent of $`p`$ and the prime multiplier $`y`$. Let $`B_n(y)`$ be their set of readings $`F(y)`$, and $`K_n(y)`$ the number of all ordinary binary readings at the same width.

At every nonzero $`y`$ with $`y+y^5\ne1`$ and every sufficiently large $`n`$,
```math
                             |B_n(y)|\ge (K_n(y)/128)^{1/3}.              \tag{P}
```
Lehmer's conjecture is equivalent to the existence of $`\epsilon>0`$ such that on a density-one set of primes every multiplier of order greater than $`p^{1/3}`$ and satisfying $`y+y^5\ne1`$ admits two such words with
```math
                        0<|F(y)-G(y)|_p\le p^{1-\epsilon}.
```
No lower cutoff, initial erasure, or moving field is required. One may include every high-order multiplier by also permitting the two words in reverse order on the fixed $`n`$ sites. The forward implication follows by cyclic spacing and (P). The radical norm argument below proves the converse for both orientations, taking the fixed evaluation points $`q`$ and $`1/q`$.

## Three physical sites per independent choice at the plastic number

The identities $`1=q^2+q^3=q+q^5`$ follow from the cubic equation. For $`m\ge1`$ put $`V(T)=T^{3(m+1)}+\sum_{j=0}^{m}T^{3j+2}`$, so $`V(q)=1`$ by the first identity. Each $`T^{3j+2}`$ with $`0\le j<m`$ may independently be replaced by $`T^{3j+3}+T^{3j+7}`$ by the second identity. All switch triples are disjoint, using residues $`2,0,1`$ respectively modulo three. They avoid the two unaltered terms at the end. All resulting binary words fit in $`3m+5`$ sites. Their image in the prime field is
```math
               V(y)+y^2(y+y^5-1)S_m(y^3),
```
where $`S_m`$ is the set of ordinary width-$`m`$ readings. For $`m=\lfloor(n-5)/3\rfloor`$, the $`n-3m\le7`$ leftover bits and the first $`m`$ sites in each of the three lanes give $`K_n(y)\le 128|S_m(y^3)|^3`$. This proves (P).

For reversed words the support is $`y^{n-1} B_n(y^{-1})`$ and $`K_n(y^{-1})=K_n(y)`$ by reversing all binary inputs. If both $`1-y-y^5=0`$ and $`1-y^{-1}-y^{-5}=0`$, then $`y^5=1-y=1+y^4`$. Using the two equations gives $`y^2-y+1=0`$, hence $`y^6=1`$. Thus at least one orientation satisfies the comparison at every mark of order above six. A signed difference of reversed words vanishes at $`1/q`$, as needed for the converse below.

## The fixed graph of positive binary representations

The language consists of the paths from state $`A`$ to state $`O`$ in the following directed, digit-labeled graph. A dash denotes an unavailable transition. Read the coefficients starting at site zero.

| State | Residual value | Digit 0 | Digit 1 |
| --- | --- | --- | --- |
| $`A`$ | $`1`$ | $`B`$ | $`O`$ |
| $`B`$ | $`\beta`$ | $`C`$ | $`D`$ |
| $`C`$ | $`\beta^2`$ | $`G`$ | $`A`$ |
| $`D`$ | $`\beta^2-\beta`$ | $`E`$ | — |
| $`E`$ | $`1+\beta-\beta^2`$ | $`F`$ | — |
| $`F`$ | $`\beta^2-1`$ | $`A`$ | — |
| $`G`$ | $`1+\beta`$ | $`H`$ | $`C`$ |
| $`H`$ | $`\beta+\beta^2`$ | — | $`I`$ |
| $`I`$ | $`1+\beta^2`$ | $`J`$ | $`G`$ |
| $`J`$ | $`1+2\beta`$ | — | $`K`$ |
| $`K`$ | $`2\beta^2`$ | — | $`L`$ |
| $`L`$ | $`2+\beta`$ | — | $`H`$ |
| $`O`$ | $`0`$ | $`O`$ | — |

Indeed a residual $`r`$ updates to $`\beta(r-b)`$ on a digit $`b`$. A finite completion requires $`0\le r<1/(1-q)=1+\beta+\beta^2`$. The excluded upper endpoint permits only an infinite string of ones. For $`r=a+b'\beta+c\beta^2`$, the next coordinate vector is $`(c,a-b+c,b')`$. Substitution and the rational bounds $`1.3247<\beta<1.3248`$ verify every surviving transition and the exclusions. From $`A`$ the table is closed under all permitted transitions; $`O`$ is accepting because the residual after $`n`$ bits equals $`\beta^n(1-F(q))`$.

On its 12 nonzero states the adjacency matrix has characteristic polynomial
```math
 (T^6-T^5-T^3-T+1)(T^6+T^5-T^3-T-1).
```
This follows by taking the determinant of the table's unweighted adjacency matrix. The 12-state graph is strongly connected and has loops of lengths three and five through $`A`$. Its Perron root $`\rho=1.5061356795\ldots`$ is the largest real zero of the first factor (the second factor has just one positive root by its coefficient signs, below $`3/2`$, while the first factor changes sign above $`3/2`$). The number of width-$`n`$ representations of one is $`\sum_{j=0}^{n-1}(M^j)_{AA}=\Theta(\rho^n)`$, or $`2^{(0.5908517404\ldots)n+O(1)}`$, where $`M`$ is this 12-state adjacency matrix. Each accepting path enters $`O`$ once and then reads only zeros.

There is a stationary affine graph over $`\mathbb F_p`$ computing the prime readings. Reverse every edge of the table, attach a residue coordinate, and on a reversed edge labeled $`b`$ send the coordinate $`x`$ to $`yx+b`$. Starting at $`(O,0)`$, the reachable coordinates after $`n`$ steps with terminal state $`A`$ form exactly $`B_n(y)`$ by Horner evaluation from the highest site. The forward table with the same affine updates instead reads reversed inputs. Thus the number of accepting words is explicitly exponential; the size of their projection on the residue coordinate at *every* required multiplier is the unresolved bound.

## Two freely switchable lanes at further fixed labels

Fix an integer $`k\ge5`$, let $`d=k+1`$, and let $`q=q_k\in(0,1)`$ be the root of $`1-T-T^k`$. At width $`n`$ take the binary polynomials
```math
   \mathcal B_{n,k}=\{F\in\{0,1\}[T]:\deg F\lt n,\ F(q)=1\}.
```
Here $`\{0,1\}[T]`$ means ordinary polynomials having only digits zero and one. In particular the constant polynomial one is allowed. For $`y`$ in the prime field put $`B_{n,k}(y)=\{F(y):F\in\mathcal B_{n,k}\}`$ and let $`K_n(y)`$ be the full binary support size. Put $`\nu_k=g\lceil d/(2g)\rceil`$, with $`g=\gcd(d,3)`$. There is a constant $`c_k>0`$ such that in **every** prime field, at every nonzero $`y`$ with $`1-y-y^k\ne0`$ and all sufficiently large widths,
```math
       c_k K_n(y)^{1/\nu_k}\le |B_{n,k}(y)|\le K_n(y).
       \tag{1}
```
At $`k=12`$ only seven mask translates are needed. The comparison is between one fixed algebraic endpoint and the ordinary source. It does not sum over exponentially many algebraic labels.

### The two-lane construction

Repeatedly use $`q^a=q^{a+1}+q^{a+k}`$, keeping the $`k`$-step child and then the one-step child in each pair of replacements. The following binary polynomial has value one at $`q`$ for every integer $`s\ge1`$,
```math
        U_s(T)=T^{ds}+\sum_{j=0}^{s-1}(T^{dj+1}+T^{dj+2k}).
```
Indeed the block identity is $`1=q+q^{2k}+q^d`$, and it telescopes over the $`s`$ blocks. The first sequence of positions is $`1\bmod d`$ and the second is $`k-1\bmod d`$. Independently at any of the positions $`i=dj+1`$ and $`i=dj+2k`$ with $`0\le j<s-1`$, one may replace $`T^i`$ by $`T^{i+1}+T^{i+k}`$. The possible original and new residue classes for the first sequence are $`1,2,0`$ and those for the second are $`k-1,k,k-2`$. The two triples are disjoint for $`k\ge5`$. Within either sequence the two new classes are distinct; the omitted end block prevents collision with the extra term $`T^{ds}`$. All resulting polynomials are binary, still have value one at $`q`$, and have degree at most $`ds+k-1`$.

Write $`H`$ for the set of the switch positions and $`S_H(y)`$ for their full ordinary binary subset sums. The image of the displayed family at $`y`$ is exactly
```math
                  U_s(y)+(y+y^k-1)S_H(y).
```
Take $`s=\lfloor(n-k)/d\rfloor`$. The two lanes of $`H`$ have residues $`1,k-1`$ and differ by $`-3\bmod d`$. The graph of translates of this residue pair consists of $`g`$ cycles of length $`d/g`$. Taking alternating edges of each cycle, and the closing edge when needed, covers all $`d`$ residues with $`\nu_k`$ translates. Represent the translations by integers in $`[0,d)`$. The union of the corresponding translates of $`H`$ covers every position of $`[0,n)`$ except at most $`O_k(1)`$ at its two ends: each shifted lane contains $`s-1`$ consecutive positions in its residue class. Assign each covered position to one translate containing it. The ordinary sum then has at most $`2^{O_k(1)}|S_H(y)|^{\nu_k}`$ possible values, including the uncovered sites. This proves (1).

Even one switch lane gives an unconditional alternative in the erasure test. Set $`n=\lfloor\log_2p\rfloor`$ and suppose no signed word supported on sites $`k,\ldots,n-1`$ takes value one. The first switch lane is $`k`$-separated and lies in width $`n-k`$ after a bounded number of end sites is dropped. All its subsets take distinct modular values by the separated-word collision construction. Thus the one algebraic endpoint has at least $`2^{n/(k+1)-O_k(1)}`$ distinct prime readings whenever $`1-y-y^k\ne0`$. [Collision normalization on separated sites](https://github.com/sashakolpakov/solved-conjectures/blob/9450e4cfe4b8290dd4a4ef11d4ffbf660bc9000b/research/lehmer-mahler-measure/how-separated-binary-words-bound-signed-sums-after-erasing-the-first-powers.md#a-collision-gives-one-and-distinct-words-give-a-small-gap)

## A single nonzero integer hit in that same fiber

At $`n=\lfloor\log_2p\rfloor`$ the following is equivalent to Lehmer's conjecture. There are $`\epsilon>0`$ and a set of primes of relative natural density one such that, for every sufficiently large such prime and every $`y`$ of order above $`p^{1/3}`$ with $`1-y-y^k\ne0`$, some $`F,G\in\mathcal B_{n,k}`$ satisfy
```math
                         0<|F(y)-G(y)|_p\le p^{1-\epsilon}.
                         \tag{2}
```
Both inputs are positive binary representations of the same integer one at the fixed $`q`$. Distance one is allowed, and no initial sites are erased. Equivalently one can include **every** high-order $`y`$ and allow either of the two preassigned labels $`q_k,q_{k+1}`$ in (2), with both words always sharing the selected label. The two trinomials have no common nonzero root in any prime field: subtract them to force $`y=1`$, which does not solve either equation.

If Lehmer holds, all eligible ordinary supports have $`K_n\ge p^\delta`$ at these quantifiers. Use (1) and the shortest cyclic gap in $`B_{n,k}(y)`$ for any $`\epsilon<\delta/\nu_k`$. For the two-label version take the smaller admissible exponent. [Ordinary finite-field criterion](https://github.com/1337isnot1337/solved-conjectures/pull/1319)

For the converse assume Lehmer fails and fix a nontorsion algebraic unit $`\beta`$ with $`H=\ln M(\beta)<\epsilon\ln2`$, minimal polynomial $`P`$. It has a contracting conjugate of modulus $`r<1`$. Choose an arbitrarily large prime $`j`$ for which $`T^j-\beta`$ is irreducible over $`\mathbb Q(\beta)`$. Here is a direct justification. The unit group is finitely generated, so the fixed nontorsion unit $`\beta`$ is not a $`j`$th power in the field for all sufficiently large prime $`j`$ (a $`j`$th root of a unit would be a unit). If a proper monic factor of the binomial had degree $`a`$ with $`0<a<j`$, the product $`v`$ of its roots would belong to the field and satisfy $`v^j=\beta^a`$. Bézout for $`a,j`$ would then make $`\beta`$ a $`j`$th power, a contradiction.

For $`\alpha^j=\beta`$ the minimal polynomial is $`P(T^j)`$ and the Mahler measure remains $`M(\beta)`$. A signed word $`D`$ evaluating at $`\alpha`$ to a rational integer $`u`$ satisfies
```math
                  |u|\le (1-r^{1/j})^{-1}=O_\beta(j)
```
at a contracting conjugate. If also $`D(q)=0`$, divisibility of $`D(T)-u`$ by the monic polynomial $`P(T^j)`$ in $`\mathbb Z[T]`$ gives $`P(q^j)\mid u`$ in the ring of integers of the **fixed field** $`\mathbb Q(q)`$. Let $`D_q=[\mathbb Q(q):\mathbb Q]`$. The unit $`q`$ has no conjugate on the unit circle: if it did, its real irreducible minimal polynomial would share a root with its reciprocal and hence be reciprocal, forcing $`1/q>1`$ to be a root of $`1-T-T^k`$. As $`q`$ is a proper contracting unit, $`M(q)>1`$. Using separately the conjugates of modulus below and above one, and $`|P(0)|=1`$, gives
```math
                |N_{\mathbb Q(q)/\mathbb Q}(P(q^j))|
                      =(1+o_{\beta,q}(1))M(q)^{j\deg P}.
```
For sufficiently large such $`j`$ this exceeds the $`D_q`$th power of the bound on $`|u|`$. Hence **every** signed word of any finite width with $`D(q)=0`$ has either value zero or nonrational-integer value at $`\alpha`$. One fixed $`j`$ works simultaneously for the two fixed labels. Also choose $`j`$ sufficiently large that $`\deg P(T^j)>k+2`$; the finitely many primes dividing the resultant with either trinomial can then be excluded.

In the plastic construction the irreducible factor of $`1-T-T^5`$ through $`q`$ is $`1-T^2-T^3`$ up to leading sign. The same norm argument applies at $`1/q`$: it is an algebraic unit of the same fixed degree, has Mahler measure $`\beta>1`$, and has no unit-circle conjugates. Test both labels with one common large $`j`$. Every forward or reversed signed witness has one of these two algebraic zeros. For instance, for $`D(T)=T^{n-1}(F(1/T)-G(1/T))`$, evaluation at $`1/q`$ is zero. The chosen degree excludes roots of both fixed switch trinomials at the marked reductions except for finitely many primes.

In the dyad $`X=2^n\le p<2X`$, there are $`O_\alpha((n+1)^{\deg\alpha}M(\alpha)^n)`$ distinct native values of signed width-$`n`$ words, by counting the embedding box in the integer lattice. For the subcollection with $`D(q)=0`$, or either fixed label zero, none equals a nonzero integer. Test these values against all $`0<|u|\le(2X)^{1-\epsilon}`$. Each nonzero norm of a difference has logarithmic size $`O_\alpha(n)`$, and costs $`O_\alpha(1)`$ dyadic prime divisors. Thus the total exclusions are $`o(X/\ln X)`$. By Chebotarev a positive proportion in each sufficiently large dyad split completely in the normal closure of $`\mathbb Q(\alpha)`$. Discard the prime divisors of the product of the norms $`N(\alpha^i-1)`$ for $`1\le i\le (2X)^{1/3}`$, whose logarithmic size is $`O_\alpha(X^{2/3})`$. A positive proportion remains, with high-order reductions of $`\alpha`$ and no witness (2). This establishes both converses. The needed uniform existence of (2) is still open.

## The prime distribution of a uniformly chosen accepting path

Let $`W`$ be uniform on all width-$`n`$ positive representations of one at the plastic reciprocal $`q`$, and set $`X=W(y)`$. Let $`b_n(y)`$ be the maximum size of a set of ordinary sites at which all binary subset sums are different. There are absolute constants $`c,C>0`$ for which, whenever $`y+y^5\ne1`$,
```math
                 \max_x\Pr(X=x)\le C\exp(-c b_n(y)).                    \tag{3}
```
Thus conditional uniformity over the entire language also detects expansion. If ordinary support has $`K_n(y)\ge e^{\delta n}`$, the largest prime atom of these positive representations is exponentially small with a rate depending only on $`\delta`$. Conversely the reciprocal of this atom lower bounds the ordinary support. For the reverse orientation replace $`y`$ by $`y^{-1}`$ and rescale; $`b_n`$ and $`K_n`$ are unchanged by reversal.

Here is a finite-block proof. With $`M`$ the 12-state adjacency matrix in the table, direct multiplication gives $`(M^{10})_{uA},(M^{10})_{Av}\ge1`$ for all core states $`u,v`$. The core admits two length-nine loops at $`A`$ with occupied positions $`\{2,5,8\}`$ and $`\{3,5,7,8\}`$. They express $`1=q^9+q^2+q^5+q^8`$ and its switch at site 2. For every pair $`u,v`$ a length-29 path can therefore be chosen in these two variants: take the same ten-step prefix from $`u`$ to $`A`$ and the same ten-step suffix from $`A`$ to $`v`$. Their prime readings differ by $`\Delta=y^{12}(y+y^5-1)`$, regardless of the boundary states. Every uniform path between those states gives the designated pair probability at least $`2/37655`$, since $`\max_{u,v}(M^{29})_{uv}=37655`$. The crude bound $`2^{1-29}`$ also suffices.

Take $`m=\lfloor n/58\rfloor`$ and expose the states at times $`0,29,\ldots,29m`$. The probability that the path has already exited the core by time $`29m`$ is $`O(\rho^{-n/2})`$, by the accepting path count at the two widths and the forced zeros after exit. Otherwise, conditional on the exposed states, the first $`m`$ blocks are mutually independent, each uniform on the core paths between its endpoints. They are also independent of the later digits under this conditioning.

Some set $`I\subseteq\{0,\ldots,m-1\}`$ of size at least $`(b_n(y)-57)/58`$ has dissociated powers $`y^{29i}`$. To see this, drop the at most 57 sites in the last incomplete 58-site block at the level of the full width, then partition the first $`58m`$ sites by half (two intervals of length $`29m`$) and residue modulo 29. One of these 58 sublists meets a largest dissociated set in at least the claimed count. Its powers are the $`y^{29i}`$ up to a common scalar, which preserves dissociation.

For $`i\in I`$ designate the two variants in the corresponding block. Conditional on which of these blocks used such a variant, on all nonvariant blocks, and on the rest of the word, each active choice is an independent fair bit. The output can take each value with probability at most $`2^{-a}`$ if $`a`$ blocks are active, since their differences are $`\Delta y^{29i}`$ on a dissociated sublist. Averaging this bound over independent trials and then the states gives
```math
       \max_x\Pr(X=x)\le O(\rho^{-n/2})+
                   (1-1/37655)^{(b_n(y)-57)/58},
```
which implies (3).

For clarity, $`K_n\ge e^{\delta n}`$ forces $`b_n\ge c_\delta n`$: take the lexicographically first word for every ordinary value. A set of coordinates shattered by these representatives must be dissociated, since the lexicographically later pattern in an equal-sum pair there could be replaced with the earlier one on those same coordinates. The Sauer–Shelah lemma gives $`K_n\le\sum_{i\le b_n}\binom ni`$, proving the implication. At every sufficiently large prime the existing shortest-relation bound for $`b_n`$ also gives the same sublinear unconditional entropy gain in (3), up to absolute constants. [Shortest-relation estimate for the dissociated sites](https://github.com/sashakolpakov/solved-conjectures/blob/9450e4cfe4b8290dd4a4ef11d4ffbf660bc9000b/research/lehmer-mahler-measure/how-the-shortest-relation-controls-binary-collisions-and-closed-walk-meetings.md#lifting-just-the-shortest-relation)

One may now require positive probability mass in the interval test. There exist fixed $`\epsilon,c'>0`$ such that at every required prime and multiplier for the forward label, two independent uniform accepting paths satisfy
```math
                  \Pr(0<|X-X'|_p\le p^{1-\epsilon})\ge c'p^{-\epsilon}
```
if Lehmer holds; the assertion in turn implies Lehmer by the radical converse. Indeed partition the circle into at most $`2p^\epsilon+1`$ arcs of length at most $`p^{1-\epsilon}`$; two independent outputs belong to a common arc with probability at least the reciprocal of that many, whereas equal outputs have probability at most the largest atom. Choose $`\epsilon`$ strictly below the exponential rate supplied by (3) in units of $`\ln p`$. The same statement with a choice of orientation includes all eligible marks.

## Removing native integer coincidences at all sufficiently small units

The need for the radical construction in the qualitative converse can also be removed. More generally let $`Q`$ be a fixed monic irreducible unit polynomial of positive log Mahler measure having no unit-circle root. For each root $`v`$ put $`m_v=1`$ at a real root and $`m_v=2`$ otherwise, and set
```math
                      h_Q=\min_{Q(v)=0} m_v\,|\ln|v||>0.
```
Fix $`0<H_0<h_Q`$. Uniformly over irreducible monic unit polynomials $`P`$ of growing degree $`d`$ with $`H=\ln M(P)\le H_0`$, one has
```math
                \ln|\mathop{\mathrm{Res}}(P,Q)|
                   = d\ln M(Q)+O_{Q,H_0}(d^{3/4}).                        \tag{4}
```
For the plastic reciprocal's cubic and its reversal, $`h_Q=\ln\beta`$ exactly. Consequently, for each fixed $`B<\beta`$, all but finitely many nontorsion algebraic units $`\alpha`$ with $`M(\alpha)\le B`$ have the following property at **all** word widths: a signed polynomial $`D`$ with $`D(q)=0`$ or $`D(1/q)=0`$ cannot take any nonzero rational integer value at $`\alpha`$.

To see the consequence, let $`P`$ be the minimal polynomial at $`\alpha`$. If $`D(\alpha)=u\in\mathbb Z`$ and $`D`$ vanishes at a root $`v`$ of either cubic, then $`P(v)\mid u`$ in $`\mathbb Z[v]`$. Thus a nonzero $`u`$ has $`|u|^3\ge|\mathop{\mathrm{Res}}(P,Q)|`$. On the other hand some contracting conjugate has modulus at most $`e^{-H/d}`$, by the unit norm; hence $`|u|\le(1-e^{-H/d})^{-1}\le1+d/H`$. The unconditional Dobrowolski lower bound for nontorsion units makes $`d/H`$ polynomially bounded in $`d`$. Formula (4) contradicts these inequalities for large $`d`$. There are only finitely many polynomials in the remaining degrees at bounded measure. In particular **every** sufficiently small positive logarithmic measure rules out a native nonzero integer, with no change of source. One may use this fact directly in the splitting-prime norm sieve for (2). [Dobrowolski's theorem](https://doi.org/10.4064/aa-34-4-391-401)

Here is an elementary proof of (4) using the discriminant. Write the complex roots as $`\alpha_i=r_i\omega_i`$, $`|\omega_i|=1`$. Then $`\sum_i|\ln r_i|=2H`$. Every radial segment from $`\omega_i`$ to $`\alpha_i`$ stays a fixed positive distance from every root of $`Q`$. Indeed the real segments remain real with log radii in $`[-H_0,H_0]`$, and nonreal segments have absolute log radii at most $`H_0/2`$ since nonreal roots of $`P`$ occur in pairs. The definition of $`h_Q`$ bounds the distance to roots of $`Q`$ of the same type; nonreal segments also cannot approach a real root of $`Q`$ by the modulus bound, and real segments stay away from nonreal roots. The derivative bound for $`\ln|Q|`$ on these segments yields
```math
           \sum_i\big|\ln|Q(\alpha_i)|-\ln|Q(\omega_i)|\big|
                        \ll_{Q,H_0}\sum_i |r_i-1|\ll_{Q,H_0}1.
```
Put $`a=1-d^{-1/2}`$ for $`d\ge4`$, $`Z_j=\sum_i\omega_i^j`$. For $`i\ne l`$, the ratio $`|\alpha_i-\alpha_l|/|1-a\omega_i\bar\omega_l|`$ is at most
```math
                   a^{-1/2}+\frac{|r_i-1|+|r_l-1|}{1-a},
```
by $`|1-a z|^2=(1-a)^2+a|1-z|^2`$ on $`|z|=1`$. The log of the integer absolute discriminant is nonnegative. Summing the preceding log bounds, using $`\sum |r_i-1|=O_{H_0}(1)`$, and adding the diagonal terms in the logarithmic power series gives
```math
  \sum_{j\ge1}\frac{a^j}{j}\left|\frac{Z_j}{d}\right|^2
     \ll_{H_0} (1-a)+\frac{1}{d(1-a)}+\frac{|\ln(1-a)|}{d}
     \ll_{H_0}d^{-1/2}.
```
The Fourier coefficients of $`\ln|Q(e^{it})|`$ at nonzero $`j`$ are $`O_Q(s^{|j|}/|j|)`$ for a fixed $`s<1`$: expand each root factor from inside or outside the circle. Its mean is $`\ln M(Q)`$. Cauchy–Schwarz bounds the error in its average over the $`\omega_i`$ by $`O_{Q,H_0}(d^{-1/4})`$, since $`\sum_{j\ge1}(s^2/a)^j/j`$ stays bounded for all sufficiently large $`d`$. The radial estimate proves (4).

## Transferring the full ordinary collision entropy

Write $`c_n(y)`$ for the probability that independent ordinary fair binary words agree at $`y`$. The uniform accepting path above satisfies the stronger quantitative estimate
```math
                    \max_x\Pr(W(y)=x)\le C c_n(y)^{a_0}
                    \quad\text{when }y+y^5\ne1,
```
for absolute constants $`a_0,C>0`$. One may use $`a_0=\theta/(116(2-\theta))`$, $`\theta=2/37655`$. This lower bounds the min-entropy of the constrained graph by a fixed multiple of the collision entropy of the unrestricted binary walk, up to an additive constant, even at sublinear entropy.

To prove the estimate, replace the dissociated sublist in the block argument by noise on all $`m=\lfloor n/58\rfloor`$ blocks. Conditional on the core boundary states, decompose each block law as a mixture: with the common probability $`\theta`$ it is a fair choice of the two designated variants, and with the remaining probability it follows the residual probability law. This is possible for each pair of states by the path count. Choose the mixture indicators independently. Given their active subset $`J`$ and the other contributions, the random endpoint is a translate of the fair sum on sites $`J`$ of the stride-$`29`$ list, times the fixed nonzero $`\Delta`$. The maximum atom of that fair sum is at most the square root of its collision probability $`c_J`$.

For any list of $`m`$ residues let $`p_z`$ be its ordinary fair-sum probabilities. Couple two fair input words by resampling exactly the random Bernoulli-$`\theta`$ subset $`J`$. Given $`J`$, they agree on the other sites and the probability of a common endpoint is $`c_J`$. The Boolean noise correlation is $`1-\theta`$. For each endpoint fiber $`A_z`$ the small-set expansion theorem of the noisy cube bounds its noise stability by $`p_z^{2/(2-\theta)}`$. Summing and applying concavity to $`u\mapsto u^{\theta/(2-\theta)}`$ with weights $`p_z`$ gives
```math
      {\mathbb E}_J c_J\le \sum_z p_z^{2/(2-\theta)}
                        \le \Big(\sum_z p_z^2\Big)^{\theta/(2-\theta)}.
```
Jensen's inequality therefore bounds the average maximal atom by $`c_m(y^{29})^{\theta/(2(2-\theta))}`$ on the stride list. [Boolean hypercontractivity and the small-set expansion theorem, §9.5](https://www.cs.cmu.edu/~odonnell/papers/Analysis-of-Boolean-Functions-by-Ryan-ODonnell.pdf)

Partition the first $`58m`$ original sites into 58 translated copies of that stride list. If independent full fair words collide separately on every copy and match on the leftover bits, they collide globally. Thus $`c_n(y)\ge 2^{-57}c_m(y^{29})^{58}`$. The early-exit probability $`O(\rho^{-n/2})`$ is absorbed since $`c_n(y)\ge2^{-n}`$ and $`a_0\ln2<(\ln\rho)/2`$. This proves the claim for every prime, with no field or dimension assumptions.

Exact enumeration of all 524,286 binary masks of widths one through eighteen checked the 13-state graph independently by reduction modulo the cubic $`T^3+T^2-1`$. There are 311 accepting words at width eighteen. Another 14,245 prime, width and multiplier cases verified (P) at widths eight through fourteen and primes below 146 off the switch roots.
