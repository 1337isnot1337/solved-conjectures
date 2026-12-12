# The integral contact index on every edge is at most twenty

[Conway tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1352) · [Edge notation and seven-primary result](EDGE.md) · [Finite check](small_edge.py) · [Comparison](SOURCES.md)

Suppose a strongly regular graph with parameters $`(99,14,1,2)`$ exists. Take any edge $pq$ and its triangle cap $x$. Retain the twelve other neighbors $Q,P$ of $q,p$ respectively, in cross-matched order, with mate involutions $`\pi,\tau`$. The half-lengths of their alternating cycles give a partition of six. Write $W$ for the twelve other neighbors of $x$, and $F$ for the remaining sixty sites. Let $H$ be the contact matrix from $Q,P$ into $W,F$ in this order. It has 24 rows and 72 columns.

## Statement

Write $`V=\mathbf1^\perp\cap\mathbb Z^{12}`$, $`L=\{(b,c)\in\mathbb Z^{24}:\sum b_i=\sum c_i\}`$, and $`V_0\subset\mathbb Z^{72}`$ for vectors summing to zero on each of $W,F$. Root at $p$, use $`K=\ker_{\mathbb Z}N`$ of rank 70, write $D,T$ for its integral eigenspaces of eigenvalues $-4,3$ and let $`\phi`$ restrict to $Q$. Then

```math
L/H\mathbb Z^{72}
\ \simeq\ V^2/HV_0
\ \simeq\ (V/\phi D)\oplus(V/\phi T).
```

The first map, in reverse, is inclusion. In particular there is an integral vector killed by $H$ with sum $-2$ on $W$ and $1$ on $F$.

| Factor | At two | At three | At five |
| --- | --- | --- | --- |
| $`V/\phi D`$ | Order at most four, trivial unless $(6)$ or $(3,3)$ | Trivial | Order at most five, requires two groups of parts each summing to three |
| $`V/\phi T`$ | Elementary of order at most four | Order at most three, requires $(3,1,1,1)$ | Order at most five, requires $(3,3)$ |

All other primes are absent. At most one factor is nontrivial at five. The **total order is at most twenty**, including when different primes occur together.

There are further necessary conditions in the proof, including a signed norm-28 field in the cyclic order-four case on $D$. These are restrictions on any completion. They do not establish the existence of even one completion.

## Integral reduction

We use [c9917's contact rank theorem](https://github.com/1337isnot1337/solved-conjectures/blob/232bc16038d21a2d99fa59ed958e6cb8f413d895/research/conway-99-residual-roots/EDGE.md) as input. It gives rank 23 at every prime above five. Its incidence description gives a bijection of the two wings on $W$, and a bijection of the two lists of nonmate pairs on $F$. For each $i,j$ there are exactly
$`2-[i=j]-[\pi i=j]-[\tau i=j]`$
columns touching $Q_i,P_j$ together.

Write $H_Q,H_P$ for the two blocks. For $`t\in V_0`$, placing $`-H_Pt`$ on $Q$ and $t$ on the exterior parametrizes $K$ bijectively, by the anchor equations. On this vector $`(\phi,\phi B)`$ takes the value
$`(-H_Pt,H_Qt-\pi H_Pt)`$.
This is an invertible integral change of the two outputs of $H$. Above five we may subtract the means in the domain on $W,F$ since 12 and 60 are units. The removed vectors map into the common constant direction. Hence $`HV_0=V^2`$ locally there. Also $`\phi D=\phi T=V`$ locally by applying the two maps $`\phi(B+\alpha I)`$, $`\alpha=-3,4`$, to $K$.

Away from seven these maps generate the respective images, acting by $-7,7$ on the chosen summand and zero on the other. The change from $`(\phi,\phi B)`$ to these two maps has determinant a unit there. This proves the second isomorphism.

The map from $`V^2/HV_0`$ onto $`L/H\mathbb Z^{72}`$ is surjective because a column on $W$ has common sum one. To prove injectivity it suffices to extend each prime-power character from either factor. Work modulo $`n=\ell^j`$, looking at a character of exact order $n$, represented by $`z\in(\mathbb Z/n)^{12}`$ nonconstant modulo $`\ell`$. By the parametrization it is a character of the required factor precisely when, with $`w=\alpha z+\pi z`$,

```math
H^\mathsf T (z,-w)=v\mathbf1_W+\eta\mathbf1_F .
```

Adding a constant $c$ to $z$ subtracts $`\alpha c,2\alpha c`$ from $`v,\eta`$. Put $`y=w+v\mathbf1`$. The matching on $W$ respects the labels $z,y$. It suffices that $`\eta=2v`$ to extend the character by $`(z,-y)`$ on $L$. We prove this condition for every possibility. Then the vector with the two specified sums follows by correcting any vector with those sums by a member of $V_0$.

## Three cases with unimodular rooted eigenspace

The [rooted determinants and projectors](../README.md) give $D$ unimodular at three and five, and $T$ unimodular at two. A character in one of these cases makes the projection of $z$, extended by zero, divisible by $n$ in that eigenspace. On $Q$ the corresponding principal matrices of seven times the projectors are

```math
Z_-/8=(21I-8\pi-\tau-J)/8,\qquad
Z_+/15=(56I+15\pi+\tau-6J)/15 .
```

### Negative at three

Modulo three $`\pi z-\tau z=s\mathbf1`$, with $`s=\sum z_i`$. If $s$ were nonzero the entries along every orbit of $`\pi\tau`$ would run through whole periods of all three values, implying $s=0$. Thus $`y=\pi z=\tau z`$ gives the matching, with identical pair sums on $F$, by the projector equations.

Translate so zero is most frequent and take representatives $`0,\pm1`$. Let $m$ be the number of nonzero entries of $z$, at most eight. Extend $`u=(z,-y)`$ by zero. The boundary adjacency
$`D_0=\left(\begin{smallmatrix}\pi&I\\ I&\tau\end{smallmatrix}\right)`$
kills $u$ on the 24 sites over the integers. Thus $`\|Au\|^2=24m`$. All entries of $Au$ are divisible by three, so $m=3$ or $6$. If the nonzeros of $z$ all have the same sign, $Au$ vanishes on $F$ as the differences there have magnitude at most two. The roots can supply only $`2m^2`$. Otherwise the sum condition gives three entries of each sign. Now sixteen sites of $F$ need magnitude three, each using a same-sign nonzero pair in some wing. Only twelve such pairs exist across both wings.

### Positive at two

Again $`\pi z=\tau z`$ modulo two. The projector gives matching labels $`z,\pi z+s`$ on $W$ and equal pair sums. An odd $s$ would require equal weights for a word and its complement, thus weight six, impossible. So $`v=\eta=0`$ and $`y=\pi z`$. After complementing take weight $`0\lt m\le6`$. Use zero-one lifts as in the preceding argument. The roots contribute $`2m^2`$ and $`m(12-m)/2`$ sites of $F$ must contribute squares of four. Each uses a selected pair. Comparing with $`2\binom m2`$ and using even weight gives $m=6$. For $d$ independent characters every nonzero linear combination has this weight, hence their joint binary patterns occur equally often by Fourier inversion. Thus $`2^d\mid12`$.

For a lift to four, $`Z_+ z=0`$ modulo four forces $`\pi z=\tau z`$ there. Use equal integer representatives for equal residues. Then

```math
z^\mathsf T Z_+z=56\|z\|^2+16z^\mathsf T\pi z-6s^2 .
```

The first term is 16 modulo 32, the second zero and the last zero or eight. Yet the projected vector divided by four belongs locally to the even lattice $T$, forcing divisibility by 32. Here evenness follows from coordinate sum zero.

### Negative at five

Center to $s=0$ modulo five. The projector gives $`v=\eta=0`$. On each cycle of length $4m$ of $D_0$, $`u=(z,-w)`$ satisfies $`D_0u=3u`$ modulo five by the graph equation or the projector. Hence consecutively $`u_i=(-1)^i(a+ib)`$. Only a part five permits $`b\ne0`$. But mate sums of $z,w$ on this cycle would be opposite nonzero constants. The multisets of mate sums must agree by subtracting the equal nonmate sums from the equal full pair-sum multisets. Thus $`w=z,\ \pi z=\tau z=-z`$.

Use integer representatives $`0,\pm1,\pm2`$. Write $t_j$ for the common multiplicity of $`j,-j`$ in $z$. Now $`D_0u=-2u`$ over the integers, so the part of $`\|Au\|^2`$ on $F$ is $`40(t_1+4t_2)`$. All nonzero contributions have magnitude five before squaring. Thus $`t_1=t_2=t`$ or only one pair of signs occurs. The latter is impossible after rescaling to $`\pm1`$. For $t=1$ eight columns need magnitude five, each using a pair $`1,2`$ or $`-1,-2`$ in one wing. Only four such pairs exist.

For $t=2$ take a $Q$ site labeled 1. On its ten sites of $F$ the available $P$ endpoint counts at residues $0,1,2,3,4$ are $`(8,2,4,4,2)`$ by the contact formula. Required pair-sum counts are $`(1,4,1,2,2)`$. At most three pairs avoid zero since there is at most one $00$. At least two pairs avoiding zero sum to 1. They use $24$ or $33$. If two $33$ are used, the two sums 3 would both have to avoid zero, impossible. Thus some $24$ is used and at least one sum 4 must avoid zero. The three pairs avoiding zero are now exhausted. Both 1 endpoints go into $01$, forcing the sum 4 to use $22$. Both $Q$ sites labeled 1 therefore need the unique $P$ pair $22$, but their own pair has sum 2.

Hence only $t=3$ remains. The alternating components split into two groups of total half-length three. Evaluation of the centered character at one coordinate is injective because none vanish. There is no lift to 25. Centering is still possible, and on a component of half-length $m=1,2,3$ the determinant of $`21I-8\pi-\tau`$ has five-adic valuation one. This follows directly or from the determinant formula below.

## Remaining characters

Here $`\alpha`$ is a unit. Let $`Z=(z,-w)`$, $`C=H^\mathsf T Z`$ and $A_0$ be the exterior adjacency. Summing over $W$ gives $`-\alpha s=12v`$. With $`h=z-\tau w-\alpha w`$ the exterior block of the graph equation gives

```math
H_P^\mathsf T h = H^\mathsf T(D_0+\alpha I)Z
=24v\mathbf1+(\alpha-1)C-A_0 C .
```

The quotient of $A_0$ on $W,F$ has rows $(1,10),(2,8)$. Thus $h$ is constant, of value $`(\alpha+22)v-10\eta`$, and twice this value equals $`22v+(\alpha-9)\eta`$.

### The initial binary character on the negative side

First work modulo two, without assuming $`\eta=0`$. The equations give

```math
y=z+\pi z+v\mathbf1,\qquad z=y+\tau y+v\mathbf1.
```

Complement if necessary so the common weight $m$ of $z,y$ is at most six. With $r$ mixed pairs in the first matching, $r\le m$ and $`r\equiv m\pmod 2`$. Either $v=0$ and $m=2r$, or $v=1$ and $m=12-2r$. Thus $m=4$ and the same equations hold with the wings exchanged.

Let $S$ be the eight selected vertices. With $v=0$ each selected vertex has one selected neighbor on the boundary, by parity and degree two. With $v=1$ there are four mixed pairs in each wing and the selected vertices are independent, occurring every third site of each cycle of $D_0$. In the latter case every part is divisible by three.

In both cases the 60 counts into $S$ from $F$ sum to 80 and all have parity $`\eta`$. The sum of squares on $F$ is 144 in the first case and 160 in the second. Indeed the total from $`A^2`$ is $`224-2e(S)`$. The roots account for 32, $W$ for 16, and the boundary for 24 or 16 respectively. In the first case the eight remaining boundary incidences come in doubles. Odd counts would give fifty ones and ten threes with square sum 140. Even counts give at least 160. Only $v=1$ survives, $`\eta=0`$, and all counts are zero or two.

Consequently $`S\cup\{p,q\}`$ induces two adjacent centers with four independent leaves each. Every other vertex sees zero or two selected vertices of this ten-set. Two distinct weight-four representatives for a fixed graph must be disjoint on $Q$. Otherwise their sum has weight four on $Q$ and $v=0$, since the two every-third patterns coincide on some cycles and differ on others. So there are at most three nonzero characters modulo two.

### Lifting and the odd characters on the positive side

Translate so that $`\eta=0`$. This is possible at odd primes and also at two by the preceding parity argument for every primitive lift. Comparing the two equations for $h$ gives $`h=-\alpha v`$. The search therefore starts with

```math
w=\alpha z+\pi z,\quad
z-\tau w-\alpha w+\alpha v\mathbf1=0,\quad
s=(1-\alpha)v.
```

For $`(n,\alpha)=(3,4),(5,4),(2,-3),(4,-3),(8,-3)`$ the integer $`\alpha^2-1`$ is divisible by $n$. Place
$`U=(\alpha v,0,-v,-w,z)`$
on $p,q,x,P,Q$ and zero elsewhere. The displayed system gives $`(A+\alpha I)U=0`$ modulo $n$ on these sites, and the matching and pair equations give it elsewhere. For any integer lifts the squared norm of $`(A+\alpha I)U`$ therefore satisfies

```math
(2\alpha-1)U^\mathsf T(A+\alpha I)U +2\left(\sum U_i\right)^2
\equiv n(14+\alpha)\sum U_i\pmod {2n^2}.
```

Indeed the left side is the norm by the graph identity. The entries after division by $n$ have squares congruent to themselves modulo two. Only known edges enter the left side since $U$ vanishes on the exterior.

The remaining short enumeration uses the endpoint pairing test of [c9917](https://github.com/1337isnot1337/solved-conjectures/blob/232bc16038d21a2d99fa59ed958e6cb8f413d895/research/conway-99-residual-roots/EDGE.md) in a product of residue groups, with possible offsets. The $Q,P$ labels $z,y$ must have the same multiset. For each $Q$ pair the required $P$ pair sum is the $Q$ sum plus $2v$. These multisets over the nonmate pairs must agree after the shift. At $Q_i$ take two copies of all $y$ labels, remove $`y_i,y_{\pi i},y_{\tau i},z_i`$ using the contact counts, and partition the remaining twenty endpoints into ten pairs with the required sums. Test both directions, negating the shift in reverse. Ignoring which actual endpoints are mates only enlarges the possibilities.

Run `python3 small_edge.py`. For every partition it eliminates columns of the 13-variable system modulo the prime, enumerates the kernel and tests the conditions just given. It lifts each surviving vector by the inhomogeneous system for the next digit. For the odd squares it needs only linear inconsistency. It retains all scalar multiples and all permitted translations. The nonempty rows are

| Half-lengths | $T$ mod three | $T$ mod five | $D$ mod two, weight four | $D$ mod four |
| --- | ---: | ---: | ---: | ---: |
| $(6)$ | 0 | 0 | 3 | 12 |
| $(3,3)$ | 0 | 72 | 9 | 72 |
| $(3,1,1,1)$ | 36 | 0 | 0 | 0 |

No primitive character survives at 9, 25 or 8 in the respective columns. In every surviving case $2v=0$, giving the extension promised earlier. At three, $v=0$ and $z$ takes three distinct constant values on the three components of half-length one. Thus a difference across two of these components is injective on the character space. At five, $v=0$ and all entries of $z$ are nonzero, so one coordinate suffices. For either odd prime the normalization $`\eta=0`$ is unique and linear. At four, no surviving character is compatible with an independent mod-two character on the negative side. Thus this factor at two has order at most four.

For the total bound, the same checker applies the endpoint test to simultaneous survivors. At $(3,3)$ and $(3,1,1,1)$ no negative character at five coexists with a positive binary character. At $(3,3)$ a positive character at five cannot coexist with a negative character at five, or with both a negative and a positive binary character. The checks may rescale a nonvanishing quinary coordinate to 1 and complement the positive binary word to start at zero. Thus in the presence of five the two-part has order at most four, and in the presence of both three and five it is trivial. With three alone as odd divisor the two-part is at most four. With no odd divisor it is at most sixteen. This proves the bound.

### A forced signed field in the order-four case

For every survivor of order four, after a common translation by zero or two, the labels $z,y$ lift to four copies each of $`0,1,-1`$ per wing, with $`u=(z,-y)`$ satisfying $`D_0 u=-u`$ over the integers. The checker verifies these facts. Extend $u$ by zero. Then $`b=(A+I)u/4`$ is integral and supported on $F$. All its nonzero entries are signs and $`\|b\|^2=12`$ by the graph equation. Moreover $`Ab=3u`$. Hence $`u-b`$ is a signed integral $-4$ eigenvector of squared norm 28 vanishing on the central triangle.

## Three-primary Gram factors of the negative section

Let $d$ be the number of parts, $j$ the number divisible by three, and $`\epsilon=[d=j]`$. The ordinary Gram matrix of $`D_e=D\cap\ker\phi`$ has
$`2(d-j)-2+2\epsilon`$ factors of valuation one and $`2j-\epsilon`$ of valuation two. All others are units at three.

Indeed $D$ is locally unimodular and $`\phi D=V`$ there. Thus the adjoint image of $`V^*`$ in $D$ is primitive and has the same nonunit factors as its orthogonal complement $D_e$, by unimodular gluing. Its Gram is a principal cofactor matrix of $`Z_-`$ divided by 56, using the first eleven coordinate functionals on $V$.

Put $`R=Z_-+J`$. For a component of half-length $m$, separating the two parities gives off-diagonal blocks $`-8I-S`$ and its transpose for a cyclic shift $S$ of length $m$. The determinant is
$`8^m\det(47I-S-S^{-1})`$.
For $m=1$ through six the valuations at three are $2,2,4,2,2,4$, obtained for instance by $`a_0=2,a_1=47,a_{k+2}=47a_{k+1}-a_k`$ with the inner determinant $`a_m-2`$. On each component the mod-three kernel consists of constants on each parity class. When $`3\mid m`$, both basis patterns lift to the kernel modulo nine. Indeed applying $R$ and dividing by three gives parity constants modulo three, in the image of $`\pi-\tau`$ because that image consists of words of sum zero on each parity class. Thus all factors of $R$ have valuation at most two.

The cofactor determinant is $`\det R/144`$ since $`R\mathbf1=12\mathbf1`$ and $`Z_-`$ kills constants. Its valuation is $`2d+2j-2`$. Modulo three the kernel of $`Z_-`$ imposes sum zero on the parity constants as shown above. Passing to the cofactor removes the global constant, giving nullity $`2d-2+\epsilon`$. Finally, for any sum-zero right side $b$, $`R^{-1}b`$ solves $`Z_-u=b`$ with denominator dividing nine locally. Subtracting a constant sets the last entry to zero without worsening this denominator. This proves the counts.
