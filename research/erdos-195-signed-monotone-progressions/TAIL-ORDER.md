# The order of two binary rays must stabilize

[Erdős 195](https://www.erdosproblems.com/195) · [Question and sources](README.md) · [Two-ray test](SPLIT-TAILS.md) · [Issue 810](https://github.com/1337isnot1337/solved-conjectures/issues/810)

Fix a cut between two successive integers. After a finite prefix of a signed enumeration, put all the unused terms on one side of the cut before all those on the other side. Sort each side by the binary residue tree, using opposite child preferences on the two sides at every node. Call this a certificate if the resulting linear order avoids all ordered four-term progressions of nonzero step. Only the initial enumeration has to be indexed by the natural numbers. The auxiliary order at a test need not have that order type.

**Theorem.** For any fixed integer $k\ge 0$, two sufficiently late certified prefixes of the same enumeration whose lengths differ by at most $k$ must put the same ray first. Thus along any sequence of certified prefixes with bounded gaps in their lengths, the choice of first ray is eventually constant. Preferences can be chosen afresh at each test. There is no ordering requirement on the intervening entries of the enumeration.

In particular, even if every sufficiently long prefix passes the test, one cannot alternate which ray goes first. The result permits a fixed choice of first ray or arbitrarily long gaps between tests. It leaves the unrestricted signed problem open.

## A bound on the first ray

Translate the origin to the cut, so the points have half-integer coordinates $`\mathbb Z+1/2`$. The two rays are the positive and negative points. A node of spacing $h=2^j$ consists of one congruence class modulo $h$, meaning that differences are multiples of $h$. Its children have spacing $2h$. In a progression whose step is an odd multiple of $h$, the four points alternate between the two children of one node. Within each unused ray the preferred child there comes first.

Allow the deletion of a set $E$ of $m$ unused points before testing the order. Throughout let

```math
 B=8(5m+1).
```

With a fixed first entry $x$, varying a second point $y$ in the other child gives the five expressions

```math
 y,\quad 2x-y,\quad 3x-2y,\quad 2y-x,\quad 3y-2x .
```

Avoiding $E$ in all five expressions removes at most $5m$ choices, by injectivity. An ordered pair of prefix entries with both following terms unused and undeleted requires the fourth term before the third in the certificate.

**Lemma.** At a node of spacing $h$ write $D$ for the largest listed magnitude on the second ray in the node, or zero if there is none. Every listed point on the first ray in its nonpreferred child has magnitude at most $D+4Bh$.

Reflect coordinates if necessary to put the positive ray first. Name the children $F,U$ in preferred order for this ray, repeating the naming rule at each node. For example $FUU$ is a class of spacing $8h$. Suppose the largest positive listed $x$ in $U$ exceeds $D+4Bh$.

Take $0\lt y\lt Bh$ with $2x-y$ in $FUU$. This selects one class modulo $8h$ and hence $5m+1$ possibilities, all in $F$ since $2x-y$ and $y$ differ by a multiple of $2h$. Choose one avoiding the five exclusions. Both $2y-x$ and $3y-2x$ lie on the negative ray beyond $D$. If $y$ follows $x$, including when $y$ is an unused positive, the progression starting at $x,y$ occurs in order. Indeed the last two terms are later than $y$ and the negative ray prefers $U$. Hence $y$ is listed before $x$. Now $3x-2y$ is an unlisted positive in $U$ by maximality. If $2x-y$ were also unlisted, the progression beginning $y,x$ would occur in order, since the positive ray prefers $F$. Therefore $2x-y$ is listed.

In the node $FU$ of spacing $4h$, take the largest listed positive $z$ in $FUU$. It is at least $2x-y$. Again choose a positive $w\lt Bh$ in the preferred child $FUF$ avoiding the five exclusions with $z$ in place of $x$. This time the preferred child itself has spacing $8h$. Since $z>D+2Bh$, the same argument forces $2z-w$ to be listed. It belongs to $FUF$ and is therefore in the nonpreferred child of $F$. Its value satisfies

```math
 2z-w>4x-3Bh>D+4B(2h).
```

The second-ray maximum inside $F$ is at most $D$. Thus the violation repeats at twice the spacing, with a strictly larger point. This contradicts finiteness of the prefix and proves the lemma.

## Opposite orders at the same prefix

Suppose both orders of the rays work with the same prefix and the same omitted set $E$. For now assume their binary preferences for each sign agree at all nodes of spacings $1,2,4,8,16,32,64$. At a node $V$, write $F_+(V),U_+(V)$ for the positive preferred and nonpreferred children. Use subscripts $-$ on the negative ray. In particular $F_+(V)=U_-(V)$. Write $F,U$ for the positive preferred and nonpreferred children of the root.

Let $X$ be the largest listed magnitude in $U$ on the positive ray or in $F$ on the negative ray, taking zero for an empty set. We claim

```math
 X\le 10^6(m+1).
```

Assume the contrary and reflect if necessary so that $X$ is positive and belongs to $U$. We will force a long stretch of listed negative points in one residue class inside $U$, then a large positive in the same class. Here and below, all the node bounds use the certificate putting the relevant ray first.

**First reflection.** Take $0\lt r\lt X/16$ such that $2X-r\in U_+(F)$. These $r$ form one class modulo four in $F$. Exclude at most $5m$ as above. The negative magnitudes listed in $F$ are at most $X$, so by the lemma the positive magnitudes listed in $U_+(F)$ are at most $X+8B$. Consequently $2X-r$ is unlisted. Also $3X-2r$ is unlisted since it is a positive in $U$ above $X$. If $r$ preceded $X$ the pair $r,X$ would give a forbidden progression. Thus $X$ precedes $r$.

Now $3r-2X$ is a negative in $F$ of magnitude above $X$. In the positive-first certificate the progression starting $X,r$ would occur in order if $2r-X$ were unlisted. Thus $2r-X$ is listed. As $r$ varies, these values fill one class $C$ modulo eight in

```math
 (-X,-7X/8)
```

with at most $5m$ exceptions. This class lies in $U$.

**Second reflection.** Take a listed $-t$ in $U_-(C)$ with

```math
 15X/16\lt t\lt31X/32 .
```

There are at least $X/512-1$ points in this range of the specified class before exceptions. Take $0\lt s\lt X/64$ with

```math
 -2t+s\in U_-(F_-(C)).
```

This puts $-s$ in $F_-(C)$ and selects one class of $s$ modulo 32. Then $b=t-2s$ lies in the same child of $C$ as $-t$, namely $U_-(C)$, since $b-(-t)=2(t-s)$. All these $b$ define one class $V$ modulo 64. Impose also $b\in U_+(V)$, which selects one of the two lifts of $s$ modulo 64. There are at least $X/4096-1$ choices, so take one avoiding the five exclusions at $x=-t,y=-s$.

The positive magnitudes listed in $C$ are at most $X$. By the lemma, the negative magnitudes listed in $U_-(C)$ and $U_-(F_-(C))$ are at most $X+32B$ and $X+64B$, respectively. Thus both $-2t+s$ and $-3t+2s$ are unlisted. The pair $-s,-t$ cannot occur in that order, since the negative ray would then put the two extrapolated terms in progression order. In the negative-first certificate, $-t$ therefore precedes $-s$. The fourth term $2t-3s$ for this pair is a positive in $C$ above $X$, so is unlisted. Its third term $b$ must be listed since the positive ray prefers the child containing $-t$. We have $b>29X/32$.

**Contradiction.** In $V$ choose a listed $a\in U_-(V)$ with $-X\lt a\lt-7X/8$. We can ensure that

```math
 2a-b,\quad 3a-2b,\quad 2b-a,\quad 3b-2a
```

all avoid $E$. Indeed $V\subseteq C$ and the class for $a$ has spacing 128, giving at least $X/1024-1$ possibilities before the $5m$ exceptions and the $4m$ new exclusions. All four expressions belong to $V\subseteq U_-(C)$ and have magnitude above $2X$. Hence they are all unlisted. If $a$ precedes $b$, the positive ray puts $2b-a$ before $3b-2a$, because $b\in U_+(V)$. If $b$ precedes $a$, the negative ray puts $2a-b$ before $3a-2b$, because $a\in U_-(V)$. Either way there is a forbidden progression, proving the claim.

## Passing from one prefix to the next

Take two prefixes $P\subseteq Q$ as in the theorem, and suppose opposite choices of first ray are possible. Remove the $m\le k$ entries of $Q$ after $P$ from both orders. This gives the same prefix $P$ and the same omitted set $E$ in the two certificates. Deletion preserves avoidance.

At each node of spacing at most 64 choose $2k+1$ fixed positive anchors in each child. For all sufficiently late $P$, these anchors are listed and the largest positive $x$ in the node has been listed after all of them. Indeed only finitely many terms precede the end of this fixed anchor set, and the positive part of the node is unbounded. Take the anchors $a$ from the child opposite $x$. Both $2x-a$ and $3x-2a$ lie above $x$ in the node, and at most $2m$ anchors lose one of these two terms to $E$. A surviving pair forces the positive ray to prefer the child of $x$. This proves agreement of preferences in the first seven levels for both certificates.

Both positive parity classes eventually contain listed terms of magnitude above $10^6(k+1)$. Whichever is nonpreferred gives a contradiction to the bound on $X$. This proves the theorem. The same argument applies if the cuts at the successful tests vary but all points between each such cut and a fixed cut have already been listed, since then the two unused rays are unchanged.

## Scope and checks

The [concentration argument](CONCENTRATION.md) bounds the counts at a single test even for interleaved rays. Here the comparison of a listed point with an **unused** point on the same ray needs the ordering of the two rays. The proof does not require a bound on how far the enumeration can jump, or that its newly listed blocks use the binary order.

The [residue checker](check_tail_order.py) tests the congruences used in the two reflections and the quantitative slack in the estimates. The argument above is a written author check, without independent review or Lean verification. The original question is on [pp. 337–338 of Erdős and Graham](https://fanchung.ucsd.edu/ron/papers/79_09_combinatorial_number_theory.pdf#page=13). For the earlier binary-order approach see [Thompson](https://arxiv.org/abs/2609.13350), [Ho](https://arxiv.org/abs/2609.12780), [Kohlmeyer and Kruer](https://hexagonmath.org/2611.00785v1) and the [source survey](README.md).
