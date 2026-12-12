# When powers of two three-term sums reach the diameter of the ordinary endpoint graph

In $C_p$ put $n=\lfloor\log_2 p\rfloor$, $A=S_n(y)$ and use every element of $A-A$ as an additive Cayley-graph jump. Its radius-$`k`$ ball $B_k$ consists of the width-$`n`$ power sums with all integer coefficients between $-k$ and $k$. Form two subset sums from the first eleven power sites,
```math
             u=1+y^3+y^6,\qquad v=1+y^5+y^{10}.
```
Both are sums of exactly three powers. To a pair of binary tapes assign the endpoint $U(u)+V(v)$, where $U,V$ are their digit polynomials.

There is a density-one set of primes on which the following holds. Consider a sequence of multipliers of order above $p^{1/3}$ with $\ln|A|=o(n)$. Use the algebraic unit $\alpha$ reproducing its ordinary equality partition, of degree $d$ and log Mahler measure $H\to0$, from the short-collision construction below. Suppose that $d\ln n=o(\ln p)$. Then
```math
 \ln\mathop{\mathrm{diam}}(C_p,A-A)=(1+o(1))\frac{\ln p}{d}.
```
For **every pair of messages**, let $t$ be the largest position where either tape differs, counting from zero. All identical higher digits cancel. For $\ln n=o(t)$ and $t=o(n)$, their endpoints have distance $D$ satisfying
```math
                 \ln D=(1+o(1))\min\{t\ln3,\, (\ln p)/d\}.          \tag{1}
```
In particular the change of rate occurs at $t\sim (\ln p)/(d\ln3)$. After that point the logarithmic distance agrees to leading order with the logarithmic diameter. The positions of all other disagreements and their signs are unrestricted. This is a geometric necessity for the indicated class of slow multipliers; the conclusion does not assert that such multipliers exist.

## The diameter of the full graph

In a dyad apply the short-collision catalogue for $|A|\le e^{sn}$ with fixed small $s$, and then the density-one diagonalization as $s\downarrow0$. The label $P$ is a monic irreducible factor of a signed host $W$ of degree $w=O(sn+1)$, stripped of initial powers. We may require that it be the unique distinct irreducible factor of $W$ vanishing at $y$ modulo $p$. Indeed there are $X^{O(s)+o(1)}$ factors in the list and every nonzero pairwise resultant has log absolute value polynomial in $n$, by coefficient bounds and Hadamard's inequality. Removing their prime divisors has the same dyadic cost. Multiplicities of a factor within a host are harmless. [Catalogue and lift](which-short-ordinary-subset-sums-give-independent-power-lists-at-a-slow-prime.md#counting-nonnative-equalities-in-the-prime-field)

Set $Q=\lceil p^{1/d}\rceil$. Two distinct vectors in $`\{0,\ldots,Q\}^d`$ have the same prime endpoint, so there is a nonzero integral polynomial $F$ of degree $f<d$, coefficients at most $Q$ in modulus, and $F(y)=0$. The primitive gcd $J$ of $F$ and $W$ divides the monic unit host up to sign and satisfies $J(y)\ne0$. Indeed $P$ cannot divide $F$ by degree and the other factors of $W$ do not vanish at $y$. In the real vector space of polynomials of degree below $w+f$, the $w$ shifts of $F$ and $f$ shifts of $W$ span all multiples of $J$ there. On dividing by the gcd, all their linear dependencies are polynomial multiples of the pair $(W/J,-F/J)$ of multiplier degree less than $\deg J$, giving precisely the dimension of the multiples of $J$. For large slow marks $d$ grows, $F$ is nonconstant since $Q<p$, and $w+f\le n$.

For any target residue pick an integer $h$ so that $hJ(y)$ is the target. Express $hJ$ in a basis drawn from these shifts and round the real coefficients to integers. Subtracting the resulting integral combination of shifts leaves an integral polynomial with the same target and coefficient magnitudes at most $(wQ+f)/2$. Hence the diameter is at most $O(n(p^{1/d}+1))$. For its lower bound, all points in $B_k(y)$ are images of native points with conjugate coordinates at most $kn\max(1,|\sigma\alpha|)^{n-1}$. Partition real coordinates and complex components into intervals of length $1/3$. Two different points in the same box would give an algebraic integer of nonzero norm of absolute value below one. Thus
```math
                 |B_k(y)|\le [8n(2k+1)]^d e^{(n-1)H}.
```
Using $`|B_{\mathop{\mathrm{diam}}}|=p`$, $d\ln n=o(\ln p)$ and $H=o(1)$ gives the stated leading diameter. No estimate for roots of a random polynomial is needed.

## Ball volumes and the diameter at every reduction

Once a unit is specified, the ball volumes and the diameter admit estimates at every prime where its minimal polynomial vanishes at the chosen multiplier. Write $Q_0=\ln p$ in this section. Suppose $H=o(1)$, $d\ln n=o(Q_0)$ and $d\to\infty$. Uniformly over integer radii $k\ge0$,

```math
 \ln |B_k(y)|=\min\{d\ln(1+k),Q_0\}+o(Q_0).
```

For the lower bound take $`h=\min\{k,\lfloor p^{1/d}/(2d e^H)\rfloor\}`$. The first $d$ sites with independent digits in $`\{0,\ldots,h\}`$ give $(1+h)^d$ distinct residues. Indeed a nonzero difference $G$ has degree below $d$, so its norm at $\alpha$ is a nonzero integer of absolute value at most $(dh)^d e^{(d-1)H}<p$ when $h\ge1$. A coincidence modulo $p$ would make that norm divisible by $p$. Truncating at the displayed height loses at most $O(d\ln(2d)+dH)$ in log cardinality relative to the stated minimum. The upper bound follows from the conjugate box estimate above and $|B_k(y)|\le p$. Its additive error is $O(d\ln(2n)+nH)=o(Q_0)$ independently of $k$.

There is also an every-prime upper bound for the diameter. To see this, construct a short relation over the integers first. At width $2d$ allow digits from $0$ to $L=\lceil 500d\rceil$. For $H\le1$, the conjugate box estimate with $n$ replaced by $2d$ gives at most $[16d(2L+1)]^d e^{2dH}<(L+1)^{2d}$ native values. Two words agree, giving a relation $W(\alpha)=0$ of degree $w<2d$ and coefficient magnitudes at most $L$. Divide out its content. Parseval and Jensen give $M(W)\le L\sqrt{2d}$. The primitive squarefree part $W_0$ has $M(W_0)\le M(W)$. The discriminant bound $|\mathrm{disc}(W_0)|\le (2d)^{2d}M(W_0)^{4d}$ has logarithm $O(d\ln(2d))=o(Q_0)$. This bound follows by applying Hadamard's inequality to the Vandermonde determinant and including the leading coefficient. The discriminant is nonzero, so $p$ cannot divide the resultant of two distinct irreducible factors of $W$. The minimal polynomial of $\alpha$ is consequently the unique factor of $W$ that vanishes at $y$.

Apply the shift-and-round argument above to this $W$ and the pigeonhole polynomial $F$. Now the width is below $3d\le n$ eventually, and the coefficient remainder is bounded by $(w\lceil p^{1/d}\rceil+fL)/2$. This gives diameter $O(d p^{1/d}+d^2)$. The conjugate box lower bound then yields $`\ln\mathop{\mathrm{diam}}=(1+o(1))Q_0/d`$ at every such prime. The density-one sieve in the next section controls the individual distances between prescribed messages.

## Distances before and after the transition

Write $F_1(T)=1+T^3+T^6$ and $F_2(T)=1+T^5+T^{10}$. At $e^{2\pi i/3}$ the first has modulus three and the second is zero. At $e^{2\pi i/5}$ the second has modulus three and the first has modulus $(\sqrt5-1)/2<1$. Fix $0<\eta<1/2$. Using equidistribution and reciprocal conjugation as in the joint decoding proof, choose two conjugates of $\alpha$ of modulus at most one near these points. At each, the relevant base has modulus at least $R=3-\eta$ and the other has modulus at most a fixed $r<1$. A signed polynomial with leading coefficient of modulus one and degree $t$ at the dominant base has modulus at least $R^t(1-1/(R-1))$ by geometric domination. The other tape contributes at most $1/(1-r)$ there. Thus any such mixed native difference, with highest differing index $t$, has modulus at least $cR^t$ at one of the two conjugates for large $t$. Every native point of $B_k(\alpha)$ there has modulus at most $kn$. This gives the native metric lower bound.

There is also the deterministic finite upper bound $D\le 3^{t+1}$. When $10t<n$, expansion of the two signed tapes in their three-term digit polynomials gives width at most $n$. Every coefficient has magnitude at most $2\sum_{j=0}^t3^j<3^{t+1}$. Take the smaller of this bound and the diameter bound.

For the remaining prime lower bound fix a small $\epsilon>0$, put $N=\lceil\log_2(2X)\rceil$, and for each label and $t$ consider
```math
 k_t=\left\lfloor\min\{cR^t/(2N),\ X^{(1-\epsilon)/d}\}\right\rfloor .
```
Any native mixed difference of top index $t$ lies outside this ball. Its log ball cardinality is bounded by
```math
     d\ln[8N(2k_t+1)]+NH
                  \le (1-\epsilon)\ln X+O(d\ln N+NH).
```
For each native ball point select one polynomial representative with coefficients bounded by $k_t$. Comparing all of them with all mixed signed differences of top index $t$ uses at most $3^{2(t+1)}|B_{k_t}(\alpha)|$ nonzero algebraic integers. Their log norms are polynomial in $N$: $\ln(2+k_t)=O(\ln X)$, and each shifted polynomial has degree at most $10t$ and coefficient sum $O(3^{t+1})$. Hence each has at most polynomially many prime divisors in the dyad. For $d\ln N=o(\ln X)$, $H=o(1)$, and $t=o(N)$ this count, including all labels, excludes at most $X^{1-\epsilon+o(1)}$ primes in the usual shrinking-parameter formulation. Equivalently, for each fixed margin first impose small constant upper bounds on $s,H,d\ln N/\ln X,t/N$, small enough to retain a power saving, and enforce increasing finite families of margins on successive dyads. The two possible natural widths and $O(N)$ top indices cost only a polynomial factor. At surviving marks all the relevant prime distances exceed $k_t$. Because $t\gg\ln n$ and $(\ln p)/d\gg\ln n$, taking logs, then sending the fixed $\epsilon,\eta$ to zero, proves (1).

This degree regime retains the full counterexample question. If nontorsion units of log measure approaching zero exist, take each successive fixed unit first and then take arbitrarily large completely split primes in its normal closure. Fixed-source norm bounds give faithful ordinary reductions through $n$ when $n^d e^{(n-1)H}<p$, ensure $\ln|A|=o(n)$ along a sufficiently large diagonal choice, and permit $d\ln n=o(\ln p)$. High order follows outside a density-zero set for each fixed unit by summing the log norms of $\alpha^j-1$ through $(2X)^{1/3}$ in each dyad. For identification with the catalogue label at these chosen marks one may take the primes sufficiently large to avoid all coincidences of factors of the shortest signed native collision: for each fixed unit such a collision exists since $H<\ln2$, and no shorter prime collision persists once the native partition is faithful. Alternatively the prescribed unit itself belongs to the short catalogue for sufficiently large widths and can be used throughout the sieve. Thus any failure of Lehmer can be tested on sequences satisfying both the degree hypothesis and the metric profile. A contradiction to that profile under the assumption of slow growth is still needed.
