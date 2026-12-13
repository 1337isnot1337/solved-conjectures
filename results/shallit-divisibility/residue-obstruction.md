# The obstruction from a single pumped divisor

This proves the negative case of the [regular-divisor classification](regular-divisors.md). Suppose the finite test fails. Use the resulting family $`B_t=k^q[uv^t w]_k`$ from (3) there. Its canonical lengths $\ell$ form an infinite arithmetic progression with one member per length. Along that progression we write $B_\ell$ for the divisor, now indexed by length.

## Orders beyond every quadratic bound

We may discard an effective finite initial interval so that

```math
B_\ell=F M_\ell,\qquad
D F M_\ell=P k^\ell+C k^q,\qquad
\rho=-C k^q/P.
\tag{6}
```

Here $F$ is fixed, supported on primes of $k$, and $M_\ell>1$ is coprime to $k$. Indeed for each $p\mid k$, the valuation of $P k^\ell$ eventually exceeds the fixed valuation of $C k^q$, so the latter determines $v_p(D B_\ell)$. In particular $\log M_\ell=\ell\log k+O(1)$. The rationals $k,\rho$ are multiplicatively independent.

Put $`r_\ell=\mathop{\mathrm{ord}}_{M_\ell}(k)`$. We prove

```math
r_\ell/\ell^2\longrightarrow \infty .
\tag{7}
```

Let $g=\gcd(P,M_\ell)$ and $J=M_\ell/g$. Dividing (6) by $g$ shows that $k^\ell\equiv\rho\bmod J$, with the denominator invertible, because $P/g$ is coprime to $J$. Thus both $k$ and $\rho$ are units modulo $J$.

Suppose $r_\ell=O(\ell^2)$ on an infinite subsequence. For $a=\lfloor r_\ell/\ell\rfloor$ take

```math
u=k^\ell/\rho,\qquad
v=k^{r_\ell}u^{-a}=k^{r_\ell-a\ell}\rho^a .
```

Both are one modulo $J$. They are multiplicatively independent because the exponent vectors in the two generators have determinant $r_\ell\ne0$. Both logarithmic heights are $O(\ell)$, and that of $u$ tends to infinity. These pairs lie in a fixed finitely generated subgroup of the rational two-dimensional torus.

By [Corvaja and Zannier, Corollary 1 and (1.3)](https://arxiv.org/pdf/math/0311030#page=2), the sum over all places of the negative parts of $\log\max(\lvert u-1\rvert_v,\lvert v-1\rvert_v)$ is $o(\max(h(u),h(v)))$ in absolute value for such pairs. Here $h$ denotes logarithmic height and the subscript on the absolute value denotes a place. For each prime power dividing $J$, both differences vanish modulo that prime power. Just the primes of $J$ therefore contribute magnitude at least $\log J=\ell\log k+O(1)$, a contradiction. This proves (7).

Already the regular numerator language $`(k-1)^+0^*`$, with $k-1$ denoting one digit, gives a query with no quadratic bound on witness length. Restrict it to the regular divisor family (6). Its numerators have value $(k^n-1)k^j$ with $n>0$ and $j\ge0$. A witness exists for every divisor by taking $n=r_\ell$ and $F\mid k^j$. Every witness has $r_\ell\mid n$. This disproves properties 2 and 3 on the negative side.

## A query with many possible endings

Restrict the divisor to the same family. Ask for a numerator of the form

```math
A=F(k^n-R),\qquad n\ge\ell,\quad n\equiv0\pmod 2,\quad 0\lt FR\lt B_\ell .
\tag{8}
```

This is an automatic relation. Use extra tracks for $R$ and an even power of the base with more digits than $B_\ell$, impose the fixed linear relations and project. Auxiliary numbers may be padded by common leading zeros. The suffix of length $\ell$ represents $T=k^\ell-FR$, and the following condition is exact:

```math
(T,B_\ell)\text{ is a successful ending}
\quad\Longleftrightarrow\quad
T=k^\ell-FR,\quad 1\le R\lt M_\ell,\quad
R\bmod M_\ell\in\langle k^2\rangle .
\tag{9}
```

Indeed $B_\ell\mid A$ is just $k^n\equiv R\bmod M_\ell$, and the lower bound on $n$ discards no residue of an even power. Hence there are exactly $r_\ell/\gcd(r_\ell,2)$ endings. Requiring an even exponent will put the image in a proper subgroup at every odd prime. The quotient $A/B_\ell$ itself is unrestricted.

Let $\mathcal L$ be any regular sublanguage of the successful endings. By the linear relation in (9) it gives a regular language of pairs $(R,B_\ell)$ with $R$ written in $\ell$ digits, with the same counts at every length. We shall prove that this latter language has at most $`O_{\mathcal L}(\ell)`$ words per length. The proof uses a finite-field observation.

## A finite-field observation

Suppose $H\le G\lt\mathbb F_p^\times$ and $`[G:H]\le d`$, with $d$ fixed. Let $m=\lvert H\rvert$. For all sufficiently large $m$ there is no containment

```math
a+bH+cH\subseteq G
\tag{10}
```

with $b,c$ nonzero. The sum here allows two independent choices.

Otherwise $\lvert bH+cH\rvert\le dm$ by translation. The [Plünnecke–Ruzsa inequality, as stated in Petridis, Theorem 1.2](https://arxiv.org/pdf/1101.3507#page=2) applied to $bH,cH$ gives

```math
\lvert 3H-3H\rvert\le d^6 m,
```

where $3H$ denotes a threefold sum. Consider $Q=(H-H)/(H-H)$ omitting zero denominators. If $Q$ is a proper subset of the prime field, some $x\in Q$ has $x+1\notin Q$, since translation by one has a single orbit. Thus $H+(x+1)H$ has $m^2$ elements by injectivity on ordered pairs. Clearing the denominator of $x$ puts a nonzero dilate of this sum inside $3H-3H$ by multiplicative closure. This is impossible for large $m$.

If $Q$ is the whole field, the same denominator argument bounds $\lvert H+xH\rvert$ by $d^6 m$ for every $x$. Averaging the number of collisions $u+xv=u'+xv'$ over $x$ gives at most $m^2+m^4/p$, counting the identical pairs separately. Cauchy–Schwarz for a slope with at most that many collisions gives

```math
d^6 m\ge\frac{m^4}{m^2+m^4/p}\ge\tfrac12\min(m^2,p).
```

Consequently $p\le2d^6m$ for large $m$. At this density a sum of two nonzero dilates of $H$ cannot fit in a translate of the proper subgroup $G$. To see this let $r(x)$ count the representations of $x$ in $bH+cH$. For the unnormalized additive Fourier transform the transform of each dilate indicator has squared norm $pm$. The transform is constant on each nonzero multiplicative coset of $H$. Hence each nonzero Fourier coefficient has magnitude at most $\sqrt p$. By Parseval, taking the maximum for one factor and the squared norm for the other,

```math
\sum_{x\in\mathbb F_p}(r(x)-m^2/p)^2
=\frac1p\sum_{\xi\ne0}
\lvert\widehat{1_{bH}}(\xi)\rvert^2\lvert\widehat{1_{cH}}(\xi)\rvert^2
\le pm.
```

But (10) would make $r$ vanish at more than half the field elements, giving a lower bound $m^4/(2p)$. This contradicts $p\le2d^6m$ for large $m$.

## Independent repetitions in an accepted word

Consider any pattern of paired words

```math
U_0 V_1^{n_1} U_1\cdots V_s^{n_s} U_s
\qquad(n_1,\ldots,n_s\ge0)
\tag{11}
```

entirely in the language of $(R,B_\ell)$ just obtained. Suppose all repeat blocks have the same positive length $d$. Set $z_i=n_i+\cdots+n_s$. Then

```math
\ell=\ell_0+d z_1,\qquad
R=\gamma_0+\gamma_1 k^{d z_1}+\cdots+\gamma_s k^{d z_s}
\tag{12}
```

for fixed rational coefficients. Indeed each fixed block is shifted by a constant length and all its following repeats. Each repeated block contributes its value times $`(k^{d n_i}-1)/(k^d-1)`$ shifted by its following blocks. This also covers zero repetitions.

**At most one coefficient among $\gamma_2,\ldots,\gamma_s$ can be nonzero.** Suppose at least two are nonzero. The moduli $`M_{\ell_0+d j}`$ for $j\ge0$ have infinitely many distinct prime divisors. If there were finitely many, note that they are all prime to $k$. Take a positive step $w$ in $j$ so that $`k^{dw}`$ is one modulo each such prime to a power strictly larger than its valuation in $`DF M_{\ell_0}`$. Equation (6) preserves each of these valuations along multiples of the step. All those $M$ would then be equal, contradicting growth.

Choose from these primes arbitrarily large odd $p$, omitting primes of $DFk$, all coefficient denominators and all nonzero coefficient numerators. Fix a length $\ell_0+d j_0$ in the pattern with $`p\mid M_{\ell_0+d j_0}`$. Put

```math
G=\langle k^2\bmod p\rangle,\qquad H=\langle k^{2d}\bmod p\rangle.
```

Then $G$ is contained in the squares, $`[G:H]\le d`$, and $\lvert H\rvert$ tends to infinity, since bounded order would put $p$ among the prime divisors of finitely many nonzero integers $`k^{2d i}-1`$.

Keep $z_1\equiv j_0\bmod 2\lvert H\rvert$ and let each of $z_2,\ldots,z_s$ range independently through the even residues modulo $2\lvert H\rvert$. This makes each corresponding power $`k^{d z_i}`$ range over $H$ and fixes $`k^{d z_1}`$ modulo $p$. These choices can all be realized. Starting at the right, lift each residue to an integer at least as large as the next, ending with $z_1$. Take successive differences for the $n_i$, with $n_s=z_s$. The length may increase, but (6) still gives $p\mid M_\ell$. By (9) every value of $R$ obtained must reduce into $G$. Fixing all but two of the nonzero internal terms in (12) gives exactly the forbidden containment (10). This proves the assertion.

## Counting all words of a given length

Trim a deterministic automaton for the language of $(R,B_\ell)$ to states on accepting runs. If a state has two differently labeled outgoing edges within a strongly connected component, return from each to that state, giving loops $X,Y$ starting in different pair symbols. The loops $V=XY$ and $W=YX$ have equal length $d$ and differ on the $R$ track. Indeed a fixed accepting prefix and suffix around one traversal give the same divisor word at the same length.

Between this prefix and suffix repeat three blocks independently in the order $V,W,V$. In (12) both internal coefficients are nonzero. Up to a common nonzero factor they are the successive differences of the three block values on the $R$ track. This follows directly from the geometric sum, with no intervening fixed blocks. Such branching is therefore impossible.

Every strongly connected component containing a directed cycle is therefore a single directed cycle. The acyclic graph of components gives finitely many patterns of the form (11) by fixing entry and exit states, edges between components and the residual partial traversals. Within each pattern make the cycle lengths equal by using their least common multiple and splitting off each possible bounded remainder. At fixed length $z_1$ is fixed if a loop is present. At most one other exponent in (12) matters. It has at most $1+\ell$ possible values. Thus there are only $`O_{\mathcal L}(\ell)`$ possibilities for $R$, each determining one padded word because the divisor at that length is unique. The empty language and patterns without loops also satisfy the bound.

The linear bound is sharp. Restrict $R$ in (9) to the even powers of $k$ below $M_\ell$. This is a regular restriction, using $FR\lt B_\ell$ and the linear relation for $T$. It gives $\ell/2+O(1)$ different endings per length on this progression.

This proves the regular-sublanguage estimate. By (7) the whole language cannot be regular. The query (8) itself has solutions at every length in the chosen progression. The obstruction concerns the construction of a finite automaton listing the endings.
