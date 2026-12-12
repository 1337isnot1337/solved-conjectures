# An obstruction using the third fibre

**12 December 2026, conditional on a shortest marking of norm squared $178/9$.** Use the [33-point marking](README.md) on a triangle $`T=\{a,b,p\}`$, its first two fibres $F=S\cup U$ and the six-cycle $W=C\cup R$. Let $G$ be the third fibre, the twelve neighbours of $p$ outside the triangle. Let $h$ be the number of points of $G$ missing $W$.

**Claim.** Every such marking has $2\le h\le7$. At $h=2$ there is a binary matching octad with specified incidence to the third fibre. The obstruction at $h=0$ uses the signed information from the marking. It does not exclude an arbitrary binary kernel word with components of lengths three and six.

## The two fields

Write $Y$ for the 66 points off the marking, including $G$. Use indicators as column vectors. Set

```math
u=1_W-1_T,\qquad f=1_S-1_U,\qquad w=1_C-1_R.
```

On $Y$ define $q=c+r-g$ and $d=c-r$, where $c,r$ count neighbours in $C,R$ and $g=1_G$. Extend both vectors by zero on the marking. The fibre matchings and [column rules](README.md#constraints-on-all-66-columns) give

```math
Au=2u+q,\qquad Aw=f-2w+d,\qquad Af=-2f+4w+2d .
```

For the first identity each point of $F$ has one neighbour in $W$ and one in $T$. For the last identity each point of $Y$ sees $2-g+c-r$ in $S$ and $2-g+r-c$ in $U$. Apply $A^2+A=12I+2J$ to $u$ and $w$. Since their sums are three and zero,

```math
Aq=6u+6\mathbf1-3q,\qquad Ad=3f+6w-d .
```

In particular $q$ reduces to a binary word with $Aq=q$ modulo two. The possible values of $q$ on $Y$ are $-1,0,1,2$. The first occurs exactly on the $h$ points missing $W$ in $G$. We have $\sum q=36$ and $\lVert q\rVert^2=72$ by the first identity and $u^\mathsf T A u=18$. Hence the four multiplicities, in order, are

```math
h,\qquad 48-3h,\qquad 3h,\qquad 18-h .
```

## The binary and triple bounds

We use [Zhang's binary octad argument](https://github.com/mxym/math/blob/3dda7ecbdc9639507fc3509affe1b80912d5db46/research/conway-99/unpublished-neighbor-sieve/binary-octad-zero-layer.md). For a nonempty binary support $O$ with $A1_O=1_O$ modulo two, write $s=\lvert O\rvert$ and $e$ for its number of edges. The degrees into $O$ are even outside it and odd inside. Thus $2e\ge s$, and the number of pair witnesses is at least half the outgoing degree. This gives

```math
s(s-1)-e=\sum_i\binom{(A1_O)_i}{2}\ge(14s-2e)/2 .
```

Consequently $s\ge8$. At equality the degrees are one inside, zero or two outside. In particular $s=4h$ excludes $h=1$.

The total number of incidences from $G$ to $W$ is twelve since each point of $W$ is nonadjacent to $p$ and sees neither $a$ nor $b$. Write $k,n$ for the numbers of points in $G$ with two and three such contacts, respectively. Then $h=k+2n$ and $12-2h+n$ points have one. Each triple comprises two points from one side of $W$ and one from the other. It contains a pair $C_i,R_i$, since otherwise the singleton and the point of $G$ would share two neighbours despite being adjacent. Two points in $G$ cannot contain the same pair because they already share $p$. Thus $n\le3$ and $h\le7$.

## Excluding zero

Assume $h=0$. Every point of $G$ has one neighbour in $W$. The [binary nine-support classification](https://github.com/mxym/math/blob/3dda7ecbdc9639507fc3509affe1b80912d5db46/research/conway-99/unpublished-neighbor-sieve/binary-nine-support.md) applies to $T\cup W$, since $Au$ is even. Here we need more than its contact counts.

Put $`J_2=\{y\in Y:q_y=2\}`$ and $X=Y\setminus(G\cup J_2)$. They have sizes 18 and 36. The equation for $Aq$ shows that $J_2$ is independent and every point of $X$ has three neighbours there. Within $J_2$ let $Z_C,Z_R$ consist of the points seeing two members of $C,R$, respectively. Each triple has size three, one per pair, since each pair already has one common neighbour on the cycle. The other twelve points see one of each kind. Let

```math
z=1_{Z_C}-1_{Z_R},\qquad \beta=d\,1_G,
```

where the last product is pointwise. Then $d=\beta+2z$ and $\beta$ takes each sign six times on $G$. Indeed the six incidences to $C$ and the six to $R$ are all separate.

Every point in any one of the three fibres sees one point in each fibre, including its mate in its own fibre. For example a point of $F_a$ is nonadjacent to $p$ and already shares $a$ with it, so it sees exactly one member of $G$. A point of $G$ with $\beta=1$ sees two points of $S$ and one with $\beta=-1$ sees two of $U$. Thus on $F$ we have $A\beta=f$ and $Ad=3f$, so $Az=f$ there.

On $J_2$ the equation for $Ad$ gives $A\beta=-2z$ by independence. In particular all neighbours in $G$ of $Z_C$ have sign $-1$, and those of $Z_R$ have sign $1$. On $G$ the equation $A\beta+2Az=-\beta$ and the single mate imply $\lvert Az\rvert\le1$. The six points of $Z_C\cup Z_R$ each see two points of $G$, and the two signs cannot both be seen by any point of $G$. Thus every point of $G$ sees exactly one of the six, giving $Az=-\beta$ on $G$.

On $W$ we have $Az=2w$, and on $T$ and $J_2$ we have $Az=0$. Writing $v$ for the restriction of $Az$ to $X$, extended by zero, gives

```math
Az=2w+f-\beta+v .
```

At points of $X$, the equation $Ad=0$ says $A\beta=-2v$. Each such point sees two members of $G$, hence $v$ takes values $0,\pm1$. Its sum is zero. As $z$ is centred on six independent points, $\lVert Az\rVert^2=72$. Subtracting the contributions $24+24+12$ leaves $\lVert v\rVert^2=12$, or six points of each sign. Applying $A$ to the display and restricting to $X$ gives

```math
-v=(A^2z)|_X=2v+(Av)|_X ,
```

since $Aw$ and $Af$ both vanish there. Thus on the six negative points of $v$ there are at least three neighbours each in its six positive points $P$.

Count witnesses to pairs of $P$ in three disjoint sets.

1. The six negative points contribute at least $6\binom32=18$.
2. Each point of $P$ sees two negative points of $\beta$ by $A\beta=-2v$. These twelve contacts on six points contribute at least six witnesses by convexity.
3. A point of $X$ seeing two members of $Z_C$ sees at most one member of $Z_R$, because it has just three contacts with $J_2$. It therefore lies in $P$ and has exactly two neighbours in $Z_C$. Each pair of $Z_C$ already shares exactly one point of $W$. Its other witness lies in $X$. Indeed there is none in $T$ or $J_2$, and on $F$ or $G$ the absolute signed count is one with only one sign possible. On $F$ this follows because points of $Z_C$ see only $S$ in $F$, and points of $Z_R$ see only $U$. Hence there are three different points of $P$ with two contacts to $Z_C$. The other three have at least one each. At least nine contacts on three points contribute at least nine witnesses.

The total is at least 33, exceeding $2\binom62=30$. This proves the zero exclusion.

## The first remaining value

If $h=2$, the support $O$ of odd $q$ is a matching octad. Write $L$ for its two points in $G$ of value $-1$. The point $p$ sees $2+k$ members of $O$. Thus $k=0,n=1$ and all six value-one points lie off $G$.

At a point of value two the neighbour sum of $q$ is zero. If it sees both members of $L$, the octad bound leaves no value-one neighbour, so it must see a second point of value two. This second point would also have to see both members of $L$, impossible since they already share $p$. Thus every point of value two sees either no octad points or one of each sign.

If the two points of $L$ were matched together, each would see five points of value two by $Aq=9$ there. The other six octad points would each see one by $Aq=3$ there. The two totals must agree by the previous paragraph. Thus $L$ is independent and its members have different mates among the six value-one points. Each member of $L$ sees four points of value two, giving exactly eight points of value two with octad contacts.

The [matching octad extension test](OCTAD.md) excludes $h=2$ using these constraints. The cases $3\le h\le7$ remain open. All arguments are author checks and assume the first translated minimum, with no independent review or formal verification.
