# All odd prime-power division levels at a center

**Partial theorem for Erdős #364.** Keep $N=n^3-n=Dw^2$, $4\mid n$, and the primitive congruent-number point $P$ of the [first-level calculation](wild-ramification.md). Fix an odd $p\mid N$ and a positive level $r$. Set

```math
e=v_p(N),\quad d=\lfloor(e-1)/2\rfloor,\quad
s=\max(0,r-d),\quad q=\begin{cases}p&p\equiv1\pmod4,\\p^2&p\equiv3\pmod4.\end{cases}
```

Over a completion above $p$ of the $p^r$-torsion field, the $p^r$-division extension of $P$ is totally ramified of order $q^s$. It is trivial for $s=0$. Otherwise its group is $(\mathbb Z/p^s)^{\log_p q}$. **Every character of order $p^j$, $1\le j\le s$, has conductor exponent**

```math
c_j=q^{j-1}\begin{cases}2&e\text{ even},\\(q+3)/2&e\text{ odd}.\end{cases}
```

These formulas still hold on adjoining other odd torsion of order prime to $p$ and prime-to-$`p`$ division points of $P$ at levels supported on $N$. In particular the local divisibility threshold in the earlier theorem is sharp even after passage to every torsion layer.

## Local setup and full degree

We may enlarge the ground field unramifiedly throughout the proof of inertia and conductors. Write $B$ for the resulting unramified extension of $\mathbb Q_p$. For any finite diagram one can take a sufficiently large finite unramified extension, or compute over the completed maximal unramified extension. Write $B_j$ for the torsion field at exponent $p^j$ over this base. Let $B'=B(\sqrt D)$, choosing $B$ so this is trivial for $p\nmid D$ and ramified quadratic otherwise. The parameter on the good model $E_1$ of the translated point has valuation $e/2$ with $v(p)=1$. After the $d$ allowed local divisions by $p$ we get a primitive translated point $P'$ on the twist, with parameter valuation $1$ for even $e$ and $1/2$ for odd $e$. This follows from the valuation-preserving formal logarithms in the [local calculations](wild-ramification.md). In either case its parameter on $E_1$ is a uniformizer of $B'$ up to a unit.

The formal torsion at $p^j$ on $E_1$ is free of rank one over $O/p^j$, for $O=\mathbb Z_p$ in the ordinary case and $O=\mathbb Z_{p^2}$ (integers of the unramified quadratic extension) in the supersingular case. In the ordinary case this is the connected summand of the split complex multiplication action; in the supersingular case it is all geometric torsion. The residue field of $O$ has $q$ elements. A primitive formal parameter has valuation $1/E_j$ with $E_j=(q-1)q^{j-1}$. Start at $j=1$ with the [Newton polygon](wild-ramification.md); at each further division the valuation is divided by $q$, since the term of degree $q$ in formal multiplication has unit coefficient and all lower coefficients are multiples of $p$. Thus formal torsion inertia has order at least $E_j$. Complex multiplication gives the upper bound $|(O/p^j)^\times|=E_j$ for its action. The ordinary étale summand is unramified on $E_1$, so formal torsion generates the entire torsion field over $B$. A primitive parameter is a uniformizer of that totally ramified field.

Twisting by a ramified quadratic character leaves this local torsion field unchanged. Indeed it is the unique tame quadratic character on inertia, already read from $(O/p)^\times$. Multiplying each unit by that character is an automorphism on $(O/p^j)^\times$: its kernel could only contain $-1$, and $-1$ is a square in $\mathbb F_q^\times$ since $q\equiv1\pmod4$. This also shows that the possible twisted sign on the ordinary étale part adds no field. Prime-to-$`p`$ torsion adds at most the same quadratic character. Consequently $B_j/B$ is the abelian torsion extension for $E_1$, with group $(O/p^j)^\times$, also when working on the twist.

Over $B_1$, a formal $p$-division of $P'$ has full translation inertia $O/p$ by the first-level proof. Over $B$ the semidirect action on these translations by $(O/p)^\times$ gives the whole translation group in the commutator: choose any scalar different from one. Its division field over $B_1$ therefore intersects the abelian extension $B_r$ in exactly $B_1$. Thus the translations at level one are still full over $B_r$. At level $p^h$, $h\le r$, the Galois image on a formal division of $P'$ is a subgroup of $O/p^h$ whose reduction modulo $p$ is all of $O/p$. It must be the full additive group, by lifting a basis over $\mathbb Z_p$. This argument over the unramified base gives full inertia; even on the original local field the degree is bounded above by the size of the Galois-stable formal branch. For $P$ itself use $h=s$ since the first $d$ divisions were already rational locally and any torsion discrepancy is absorbed in $B_r$. This proves the local group and degree.

## Differents of fields of individual inverses

For $j\ge1$ let $F_j/B$ be the field of one formal $p^j$-inverse of $P'$ on the original twist, and $F_0=B$. Over $B'$ the good-model parameter $u_j$ of that inverse is a uniformizer of degree $q^j$: the distinguished polynomial of formal multiplication by $p^j$ minus the parameter of $P'$ is Eisenstein. Its constant term has valuation one over $B'$, and its reduction starts in degree $q^j$ with unit coefficient. Weierstrass preparation factors off a unit series. The invariant differential identity for multiplication gives derivative $p^j$ times a unit evaluated at $u_j$. Since an Eisenstein uniformizer generates the local integer ring, that derivative gives the different. The base field $F_j$ also has degree $q^j$: this is a lower bound after base change and the stable formal branch gives the matching upper bound.

Use local discriminant exponents, equivalently different exponents in the upper field since all residue degrees are one. Put $\epsilon=0$ for even $e$ and $\epsilon=1$ for odd $e$. In the even case $B'=B$ and the exponent is $jq^j$. In the odd case the exponent over $B'$ is $2jq^j$. Both $B'/B$ and $F_jB'/F_j$ are ramified quadratic, the latter because $F_j/B$ has odd degree, and both are tame. Transitivity of the different now gives

```math
d(F_j/B)=jq^j+\epsilon(q^j-1)/2.
```

For the torsion field itself the corresponding exponent is

```math
d(B_j/B)=jE_j-q^{j-1}.
```

Indeed a primitive parameter on the untwisted good curve is a uniformizer and its distinguished minimal polynomial comes, up to a unit series, from the quotient of the $p^j$ and $p^{j-1}$ formal multiplication series. Their quotient is a power series because the latter divides the former. Its derivative at the primitive parameter has valuation $jE_j-q^{j-1}$: the numerator derivative is $p^j$ times a unit and the denominator evaluated there is a primitive first-level torsion parameter. The distinguished degree is $E_j$ from reduction, as required.

## Conductors at the native level and after base change

The permutation representation on all $q^j$ formal inverses over $B$ has Artin conductor $d(F_j/B)$. The group acts by all translations and all linear units on $O/p^j$, hence by the full affine group. Decomposing functions on $O/p^j$ into additive characters gives one orbit for each exact order $p^i$ with $0\le i\le j$. Transitivity uses the perfect trace pairing on $O/p^j$, as $O$ is unramified over $\mathbb Z_p$. The lower orders give the permutation representation at level $j-1$. The remaining summand is induced from any primitive additive character over $B_j$: its stabilizer in the linear units is trivial. The induction formula for Artin conductors therefore gives, for every such character $\chi$,

```math
a_{B_j}(\chi)=d(F_j/B)-d(F_{j-1}/B)-d(B_j/B)
=q^{j-1}\big(2+\epsilon(q-1)/2\big).
```

Here the discriminant of $B_j/B$ enters with multiplicity one because $\chi$ is one-dimensional. These uses of the Artin conductor are the permutation conductor–discriminant formula and the induction formula for a totally ramified extension. [Brumer and Kramer, §2](https://www.numdam.org/item/CM_1994__92_2_227_0.pdf)

Passing from $B_j$ to $B_r$ for $r>j$ preserves this conductor. The first upper break of $B_r/B_j$ is $q^j-1$: on a primitive $p^r$-parameter a unit in $1+p^jO$ with exact depth $j$ changes the parameter by a unit times a primitive $p^{r-j}$-parameter. Its valuation upstairs is $q^j$, giving the first lower break and hence also the first upper break. The last upper break of $\chi$ is $a_{B_j}(\chi)-1<q^j-1$ since $(q+3)/2<q$. For completeness, at the break of $\chi$ choose an absolute upper ramification element on which $\chi$ is nontrivial. A strictly higher ramification group still surjects onto $`\mathop{\mathrm{Gal}}(B_r/B_j)`$ before its first break. Multiplying by an element from that group kills the image in $B_r$ while preserving the character value. Herbrand's change of numbering for the subgroup is the identity up to this first break. The restricted character thus has the same last break, proving the formula at every layer. Restriction gives all characters of the indicated order by the full-translation result.

## Global consequences and checks

For arbitrary odd $m$ supported on $N$, write $K_m=\mathbb Q(E[m])$. The maximal everywhere unramified intermediate field of $K_m(m^{-1}P)/K_m$ is

```math
K_m(m_0^{-1}P),\qquad
m_0=\gcd\big(m,(Dw/\mathop{\mathrm{rad}}(N))_{\rm odd}\big).
```

At $p^r\Vert m$ the inertia subgroup is contained in $p^{\min(d,r)}E[p^r]$. If $d<r$ its image in that group's reduction modulo $p$ is nonzero by the full formal translation calculation. The conjugate images span the reduction by rational irreducibility of $E[p]$, and thus generate the entire indicated group by lifting a basis. Only the $p$ component is ramified at $p$ because all prime-to-$`p`$ divisions split for a center. Two splits and all other primes are unramified, as in the first-level proof. Killing all inertia gives exactly the displayed fixed field. In particular the allowed unramified level is now necessary as well as sufficient inside this tower.

At $p^r\Vert m$ the exponent of $p$ in $`\mathop{\mathrm{rd}}(K_m(m^{-1}P))/\mathop{\mathrm{rd}}(K_m)`$ is zero for $s=0$ and otherwise equals
```math
\frac{c_1\,(q^s-q^{-s})}{(q^2-1)q^{r-1}}.
```
This follows by summing the conductors of the $q^j-q^{j-1}$ local characters of order $p^j$ and dividing by $q^s E_r$. It recovers the squarefree formula when $r=1$.

As independent second-level checks at $p=3$, taking the degree-81 equation for $x(9Q)=Dn$ and computing the three-maximal discriminant gives $202$ at $n=4$ and $162$ at $n=8$, as predicted for $F_2$. This uses the exact PARI calculation in the [first-level note](wild-ramification.md) with $p^2$ in place of $p$ in the multiplication polynomial and with the discriminant still taken at $p$. At $p=5$ I composed the quintic multiplication map for $2+i$ twice and took the norm of the degree-25 polynomial from $\mathbb Q(i)$ to $\mathbb Q$. The five-maximal discriminant exponents of the degree-50 fields were $74$ at $n=4$ and $50$ at $n=24$. At the connected prime the formula gives $62$ and $50$; the other prime contributes $12$ for the ramified quadratic twist (one fixed point and twelve transpositions) and zero for good reduction. The formulas measure the prime exponents of a center throughout the tower. They leave open the global assertion that at least one exponent must be one.
