# An adaptive upper bound in uniformity eight

For $`n^5\le e\le n^6`$, put
```math
 N=n^8/e,\qquad K_j=(e/n^j)^{1/(8-j)},\qquad X=K_5.
```
We prove
```math
 \mathrm{un}_8(n,e)\ll
 L=\max\{\min\{K_4\sqrt X,K_3\},X K_4^{2/3}\}.
 \tag{1}
```
The last expression inside the maximum is $`e^{1/2}/n^{7/3}`$. The key to a constant-factor estimate is to choose the test hosts **after counting the possible third vertices** of the ordered pattern. We use just two tests with nested triples, even when that count ranges over many scales.

Write $`H=\log_N n`$, $`d=H-1/3`$, $`B=H-1/4`$, $`A=H-1/5`$. Then $`0\le d\le1/6`$, and X, $`K_4`$, $`K_3`$ have respective exponents d, B, A in base N. Thus $`\log_N L`$ equals $`B+d/2`$, A, $`d+2B/3`$ on the successive intervals cut at $`d=1/10,7/60`$. In particular, with $`R=\max\{1,\sqrt{X^3/L}\}`$ we have
```math
 L\ge X^2,\qquad R\le\sqrt X,\qquad R K_4\le L,\qquad L=o(n).
 \tag{2}
```
The first inequality follows from $`2B/3\ge d`$, the third from $`L^3\ge X^3 K_4^2`$ and $`L\ge K_4`$. The last follows, for instance, from $`L\le K_2\le n^{2/3}`$.

## Fix the pattern before choosing the triples

As in the [fixed tests](eight-upper.md), retain a constant fraction of the pattern with two common vertices. Order these first and bound the number of earlier neighbours of each vertex by a constant. Let F be this subpattern. Write m for the number of third vertices of its ordered edges. A vertex in any specified position leaves at most D possibilities for the ordered list through that position, for a fixed D. We have $`m\ll X`$ by the host with three special vertices in an $`O(X)`$-set per edge, completed in all ways by five ordinary vertices. Every third vertex lies in a prefix ending at a special vertex or is itself special.

If m is bounded, fix a third vertex and apply the [common-triple bound](eight-upper.md#when-x-vanishes) to each subpattern. It gives $`O(\min\{K_4\sqrt X,K_3\})`$ per choice. Thus assume m exceeds a sufficiently large absolute constant. Our estimates do not require a regular tree inside F.

Test hosts below have special triples with all five-set completions outside their vertices. With at most $`n/2`$ special vertices and at least $`C X^3`$ triples, for a large enough constant C, they have at least e edges. This uses $`X^3=e/n^5`$. Embed **all** of F in each host. Given the embeddings, partition the edges of F by the positions and roles of the special vertices in each test. There are boundedly many parts. Use a largest part and write $`p_i`$ for its number of prefixes of length i and h for its edge count. Thus
```math
 p_3\le m,\qquad h\ll p_4 K_4,\qquad h\ll p_5 X,\qquad p_6\asymp h.
 \tag{3}
```
The [polynomial degree bounds](prefix.md) give these inequalities. All restrictions on which vertices can be common use the original m before the partition. If the last special vertex is in position at least six and the special vertex set has size $`O(L)`$, (3) gives $`h\ll L`$.

## Symmetric triples

Use three classes with g disjoint groups of size b in each. Inside corresponding groups put the triples with sum in a fixed c-element set modulo b. Take
```math
 1\le c\le b,\qquad g=\lceil C X^3/(b^2c)\rceil .
```
This gives at least $`C X^3`$ triples, using $`O(b+X^3/(bc))`$ vertices. One special vertex leaves at most b choices per other class, two special vertices at most c choices for the third.

Fix a small constant $`\eta>0`$, depending only on D. If $`b\le\eta m`$, neither common vertex can be special. Indeed one would limit every special vertex outside the common pair to a set of size at most $`2b`$, giving $`m\le16Db`$ even allowing all positions. Likewise, if $`c\le\eta m`$, the two common vertices cannot both be special. Take $`16D\eta\lt1`$.

1. Use $`b=c=\lfloor\eta m\rfloor`$. The number of special vertices is $`O(X^3/m^2)`$ since $`m\ll X`$. It is at most $`n/2`$ for m above a fixed constant since $`X^3\le n`$. The three special vertices all occur after the common pair, so the last occurs at position at least five. Thus
```math
 p_5\ll X^3/m^2 .
 \tag{4}
```
2. Use $`b=\lceil R^2\rceil`$, $`c=1`$. This and all the following symmetric tests use $`O(L)`$ vertices by (2). Unless we have the required bound, the last special position is four or five. The possibility three is excluded by the common pair observation. If four, then $`p_4\ll p_3`$. If five, then $`p_5\ll p_4`$, since the first two special positions determine the last.
3. If $`m\le M R`$ for a sufficiently large fixed M, the case $`p_4\ll p_3`$ is finished by $`h\ll m K_4\ll L`$. Otherwise in this same range take $`c=\lfloor\eta m\rfloor`$ and $`b=\max\{c,\lceil R^2/c\rceil\}`$. Here $`b\ll R^2/m`$ with the constant allowed to depend on M. The last special position is at least four, and the first special vertex occurs by position three if the last is at most five. Hence $`p_4\ll m b`$. Since $`p_5\ll p_4`$ in this case, $`h\ll R^2 X\le L`$.
4. For $`m>M R`$ take $`b=\lfloor\eta m\rfloor`$ and $`c=\lceil R^2/b\rceil`$. We have $`c\le b`$ by the choice of M. Unless done, the special positions must be three, four and five. Then $`p_5\ll p_4 c`$, so if $`p_4\ll p_3`$ we have $`h\ll m c X\ll X^2`$. Thus only $`p_5\ll p_4`$ remains. Using also $`b=c=\lceil R\rceil`$, with special positions again three, four and five, gives
```math
 p_5\ll p_4\ll mR.
 \tag{5}
```

## Nested triples

We need an asymmetric test in the remaining case. For parameters $`1\le b\le c`$ with $`R^2\le bc\ll X`$ and $`c\ll m`$, it gives at least one of
```math
 h\ll L,\qquad p_4\ll m b,\qquad h\ll p_5 c.
 \tag{6}
```
All constants in the parameter assumptions below are absolute.

Take integers $`b',c'`$ comparable to b and c but both at most $`\eta m`$, by scaling down and rounding up. Put $`a=\lceil X^3/(100 b' c')\rceil`$. Thus $`a\ll L`$, and $`ab'c'\le n/100+O(X)`$. There are a labels at the first level, each has $`b'`$ different children at the second, and each child has $`c'`$ different children at the third. Use separate vertices for all labels, making a fixed number $`J\ge100C`$ of copies of each first-level vertex. A special triple consists of one copy and a child and grandchild on its path. This gives at least $`C X^3`$ triples and fewer than $`n/2`$ special vertices for large n, since $`Ja=O(L)=o(n)`$.

No special role is common. If a first-level vertex is common, the second-level vertex ranges over at most $`b'`$ choices, or is itself common and leaves at most $`c'`$ choices for the third. If a second- or third-level vertex is common it limits its ancestor to J copies, and if the first two levels are common the third has at most $`c'`$ choices. Each possibility contradicts the definition of m as before, taking m sufficiently large.

If the first-level vertex occurs at position six or later, its $`O(L)`$ choices suffice. Otherwise, if the second level occurs at position six or later, given the first five vertices there are only $`b'`$ choices for it. This gives the third bound in (6) by (3). If only the third level occurs that late, use its $`c'`$ choices instead. Finally, if all three positions are three through five, a first-level vertex at position three gives at most $`b'`$ choices for the second-level vertex at a later position. If a different role occurs at position three it determines the first-level vertex up to J choices. In both cases $`p_4\ll m b`$, proving (6).

Apply (6) first with
```math
 c=m,\qquad b=\max\{1,R^2/m\}.
```
The second option gives $`h\ll m b X\ll X^2`$ by (5) and (3). Only $`h\ll p_5 m`$ remains. For $`m\le X^{3/4}`$ use (5) and $`R\le\sqrt X`$ to conclude $`h\ll m^2 R\le X^2`$. For larger m apply (6) again with
```math
 c=m^2/X,\qquad b=\max\{1,X^2/m^2\}.
```
Here $`b\le c`$, $`R^2\le X\le bc\ll X`$ and $`c\ll m`$. If $`p_4\ll m b`$, then $`h\ll p_5 m\ll m^2 b\ll X^2`$. If $`h\ll p_5 c`$, (4) gives $`h\ll X^2`$. This completes the upper bound.
