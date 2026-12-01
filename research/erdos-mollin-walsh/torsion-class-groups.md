# An unramified division field forced by the ramified prime factors

**Partial theorem for Erdős #364.** Let $4\mid n$, $n>0$, and write $n^3-n=Dw^2$ with $D$ squarefree. Set $E:Y^2=X^3-D^2X$ and $P=(Dn,D^2w)$. Let $m>1$ be odd, with all its prime divisors in $D$ and $m\mid w$. Write $K=\mathbb Q(E[m])$ and choose any $U$ with $mU=P$. Then $K(U)/K$ is everywhere unramified, its Galois group is the full translation group $E[m]$, and **every prime above any odd divisor of $D$ splits completely**. In particular the ideal class group after inverting the odd prime divisors of $D$ has a quotient

```math
\mathrm{Cl}(\mathcal O_K[1/D_{\rm odd}])\twoheadrightarrow (\mathbb Z/m\mathbb Z)^2,
```

where $D_{\rm odd}$ is the odd part of $D$. Conjugation on the quotient is the usual Galois action on $E[m]$. For a powerful triple one can take $m=D_{\rm odd}$, since every odd prime of $D$ divides $w$. More generally the same theorem applies up to the full prime powers in $w$ supported on $D_{\rm odd}$.

The use of rational division points to produce unramified extensions of elliptic torsion fields is established in the literature. Dainobu's Theorem A treats prime-power division fields through everywhere unramified rational points. Prasad and Shekhar study the representation in the class group using Selmer groups. The calculation here uses the [global primitivity](elliptic-primitivity.md) and the [exact local depth](local-divisibility.md) of the point attached to a center. These also give complete splitting at the odd twist primes and a common field for mixed odd levels. [Dainobu](https://arxiv.org/abs/2304.05035) and [Prasad and Shekhar](https://arxiv.org/abs/1912.12928)

## Full degree, including at composite level

The translation map sends $`\sigma\in\mathop{\mathrm{Gal}}(\overline{\mathbb Q}/K)`$ to $\sigma U-U\in E[m]$. Its image $H$ is a subgroup, and the fixed field of its kernel is $K(U)$. This field is Galois over $\mathbb Q$, since all the division points differ by points of $E[m]$ and $P$ is rational. Thus $H$ is stable under $`G=\mathop{\mathrm{Gal}}(K/\mathbb Q)`$.

The group $G$ contains the central scalar $-I$. Indeed choose by Dirichlet a prime $\ell\nmid2mD$, congruent to three modulo four and to one modulo $m$. The Frobenius trace at $\ell$ is zero: the summands in the quadratic character sum for $x^3-D^2x$ cancel in pairs $x,-x$. The Frobenius polynomial is $Z^2+\ell$. Cayley–Hamilton therefore makes the square of this Frobenius equal to $-I$ on $E[m]$. For each $p\mid m$, $E[p]$ is irreducible under $G$. Choose instead $\ell\equiv3\pmod4$ with $-\ell$ a nonsquare modulo $p$ and $\ell\nmid2mD$. Its Frobenius polynomial is irreducible modulo $p$, ruling out an invariant line.

For $p\mid m$ the group $H^1(G,E[p])$ vanishes. Indeed, evaluating a cocycle at $(-I)g=g(-I)$ shows that twice the cocycle is a coboundary, and $p$ is odd. The Kummer class of $P$ modulo $p$ is nonzero over $\mathbb Q$ by primitivity. Inflation–restriction now implies that it stays nonzero over $K$. On the absolute Galois group of $K$ it is the translation homomorphism attached to $(m/p)U$, a $p$-division point of $P$. Hence $(m/p)H$ is a nonzero $G$-stable subgroup of $E[p]$. Irreducibility gives $(m/p)H=E[p]$.

Writing $p^j\Vert m$, this says that the $p$-primary part of $H$ maps onto both dimensions modulo $p$ in $E[p^j]$. A subgroup of $(\mathbb Z/p^j\mathbb Z)^2$ surjecting modulo $p$ is the whole group, for example by lifting a basis with invertible determinant. Taking all primary parts proves $H=E[m]$.

## Ramification and splitting

For every odd $q\mid D$, the local group modulo its two-torsion is $\mathbb Z_q$, and the coordinate of $P$ has valuation $v_q(w)$. Thus $P\in mE(\mathbb Q_q)$: the $q$-part of $m$ is allowed by $m\mid w$, and every other prime divisor of $m$ acts invertibly on the local group. This also covers $q\nmid m$. Over a completion of $K$ above $q$ the torsion is already rational, so all $m$-division points of $P$ are rational there. This proves complete splitting.

At a prime over $\ell\nmid m$, the curve has good reduction over $K$. To see this choose an odd $p\mid m$. The curve has potentially good reduction, since it has complex multiplication (equivalently here its $j$-invariant is $1728$). Thus inertia at $\ell$ has finite image on its $p$-adic Tate module. Over $K$ this image is congruent to the identity modulo $p$, and $1+pM_2(\mathbb Z_p)$ is torsion-free for odd $p$, by the $p$-adic matrix logarithm. The good-reduction criterion now applies. On the good model the map $[m]$ is finite étale as $\ell\nmid m$. Pulling it back at the section $P$ gives an unramified extension. Primes over $m$ already split by the preceding paragraph. The Weil pairing places $\mu_m$ in $K$, so $K$ has no real places. The claimed quotient now follows by Artin reciprocity, killing the classes of the completely split primes. [Serre and Tate, Theorem 1](https://annals.math.princeton.edu/1968/88-3/p05)

## Why a fixed set of class group requirements cannot finish the proof

For **each fixed odd $m>1$**, infinitely many distinct such torsion fields arise from centers that fail powerfulness. For every $p^j\Vert m$ prescribe $v_p(n)=2j+1$. At a fresh prime $q\nmid2m$ prescribe $v_q(n)=1$, and require $4\mid n$. The Chinese remainder theorem supplies positive centers. All $p\mid m$ and the new prime $q$ lie in $D$, while $m\mid w$. The new prime prevents a powerful middle term.

The torsion field at this center ramifies at $q$. The curve $E_1$ has good reduction there, so its $m$-torsion is unramified. The quadratic twist by $D$ multiplies that representation by a quadratic character ramified at $q$. An inertia element therefore acts as $-I$ on $E[m]$, nontrivial since $m$ is odd. Choose $q$ outside the ramification of all previously obtained torsion fields to produce a new field each time.

Thus even strong, completely split class group quotients at an arbitrarily prescribed fixed level can occur for nonexamples. The full conjecture requires a constraint on the varying level $D_{\rm odd}$ and its associated rational point.
