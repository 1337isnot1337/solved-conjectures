# Constructing the set

Throughout this proof logarithms are to base two. Write $`\|u\|`$ for distance to the nearest integer. A phase is measured in turns, so $u$ corresponds to $\exp(2\pi i u)$.

A **separating list** for a group is a list of elements on which each nontrivial character has phase of distance at least $1/16$ on at least a fixed positive fraction of the positions. The successful positions can depend on the character. Repetitions are allowed until the final step.

## Scalar tests

Given an integer $Q\ge2$, construct a list of $O(\log Q)$ rationals $u\in[-1/2,1/2]$ such that
```math
 \|K u\|\ge3/8 \quad\text{on at least }1/64\text{ of the list}
 \qquad(0<|K|\le Q/2,\ K\in\mathbb Z).
```
We recall the argument from [the scalar construction for essential components](https://github.com/1337isnot1337/solved-conjectures/blob/6a6cc6c8c9f65a5525914b0d9d9fd228116a6e82/research/ge-le-essential-components/deterministic.md#a-finite-list-of-shifts).

Take consecutive primes starting at five until the product first reaches $2^{4b}$, where $b=\lceil\log Q\rceil$. The last prime is $O(b)$. Indeed $\binom{2h}{h}$ divides the least common multiple of the first $2h$ integers by the factorial valuation formula and is at least $2^{2h}/(2h+1)$. The logarithmic contribution of higher prime powers is at most $\sqrt{2h}\log(2h)$. Thus the log of the prime product up to $2h$ is at least $2h-o(h)$. In particular the sum of $\lceil\log p\rceil$ over the chosen primes is $O(b)$.

For each $p$ choose $M_p=32\lceil\log p\rceil$ fractions $u=t/p$ with $t$ a centered nonzero residue. For each nonzero residue $j$ track the number $g_j$ of choices so far with $`\|jt/p\|\ge3/8`$. Choose each next $t$ to minimize $\sum_{j\ne0}2^{-g_j}$ after the choice, breaking ties by the least $t$. For uniform $t$ each $j$ succeeds with probability at least $1/8$ by counting residues in $[3p/8,5p/8]$ (check $p=5,7$ directly). Thus the potential contracts by a factor at most $15/16$. At the end it is at most
```math
 (p-1)(15/16)^{M_p}<2^{-M_p/32}.
```
Every $j$ therefore succeeds on at least $1/32$ of these choices. Primes dividing $K$ have total rounded logarithm at most $2\log |K|\le2b$ out of at least $4b$. Concatenating the lists proves the test. Trial division and comparisons of dyadic potentials suffice.

We will also use a list of $O(\log(1/\beta))$ **integer** multipliers $s$ for $0<\beta<1/16$. It satisfies
```math
 \|s\theta\|\ge1/16\quad\text{on at least }1/128\text{ of the list}
 \qquad(\|\theta\|\ge\beta).
```
Use $Q=\lceil 2/\beta\rceil$ and round each $Qu$ to an integer. Append as many copies of $1$ as there were rounded choices. The ones suffice when $`\|\theta\|\ge1/16`$. Otherwise take the centered representative and let $K$ be the nearest integer to $Q\theta$. It is nonzero and $|K|\le Q/2$. Rounding costs at most
```math
 |s\theta-Ku|\le|\theta|/2+|u|/2\le 1/32+1/4.
```
The first test now gives the second. All ties in rounding may be broken upwards.

## Splitting the group

Write $L=\lceil\log N\rceil$. Use invariant factors $m_i\ge2$ with each dividing the next. One can obtain these from any list of cyclic factors using adjacent comparators replacing $a,b$ by their gcd and lcm. A fixed sorting network, or the successive full passes of bubble sort, sorts every prime valuation simultaneously. If $a=gu,b=gv$ with $g=\gcd(a,b)$ and $ru+sv=1$, the map
```math
 \mathbb Z_{g}\times\mathbb Z_{guv}\longrightarrow
 \mathbb Z_{gu}\times\mathbb Z_{gv},\qquad
 (x,y)\longmapsto (ru x+y, -sv x+y)
```
is well defined. An element in the kernel has $x=0\bmod g$ by subtraction, and then $y=0\bmod guv$. Thus this is an isomorphism. Keep these maps to transfer the final set back to the original coordinates. There is no need to factor the orders.

Split the factors into those of order greater than $L$ and those of order at most $L$. Ignore empty parts. Within any part with moduli $m_1,\ldots,m_a$ a character has phase $\sum_i\theta_i g_i$ on an element $g$, where $\theta_i=k_i/m_i$ with integers $-m_i/2<k_i\le m_i/2$.

## Large cyclic factors

Here $a\log(2a)=O(L)$ since $a\le L$ and $m_i>L$. We use two lists. Both are chosen without knowing the character.

**Small total phase.** Write $M=\prod_i m_i$ and $w_i=\prod_{j<i}m_j$. Take the scalar test with $Q=2M$. For each $u$ output the element with coordinates
```math
 g_i=\mathop{\mathrm{round}}(m_i w_i u)\pmod{m_i}.
```
For a nontrivial character the integer $K=\sum_i k_i w_i$ is nonzero by considering the first nonzero digit, dividing by its place value and reducing modulo its radix. Moreover
```math
 |K|\le\sum_i (m_i-1) w_i=M-1.
```
Keep this integer without reducing it modulo $M$. If $\sum_i|\theta_i|\le1/4$, the phase differs from $Ku$ modulo one by at most $\sum_i|\theta_i|/2\le1/8$. Hence it has distance at least $1/4$ on at least $1/64$ of the positions. This list has length $O(\log M)$.

**Large total phase.** When $\sum_i|\theta_i|>1/4$, some $|\theta_i|\ge1/(4a)$. Apply the [encoder lemma](encoder.md) to $a$ circle entries. On at least a fraction $\delta$ of the $T(a)$ rows $j$ we have
```math
 \left\|\sum_i(C_a)_{ji}\theta_i\right\|\ge\beta,\qquad
 \beta=\frac{1}{32a(2D)^{2\lceil\log a\rceil}}.
```
For every row $j$ and every integer multiplier $s$ of the second scalar test at this $\beta$, output $g_i=s(C_a)_{ji}\bmod m_i$. These elements succeed on at least a fraction $\delta/128$ of the positions. The length is $O(a\log(2a))$ because $D$ is an absolute constant.

To combine two lists, repeat the shorter a whole number of times until it reaches the longer one's length. Each then accounts for at least a third of the total. This gives a separating list of length $O(L)$ on the large factors.

## Small cyclic factors

Set $b=\lceil\log(2L)\rceil$ and $m=\lceil L/b\rceil$. Assign a modulus $m_i$ to bucket $j$ when $2^j$ is the least power of two at least $\lceil\log m_i\rceil$. For each occupied bucket of $a_j$ factors, put $\lceil a_j/m\rceil$ copies of its largest cyclic factor in a group $B$, taking the direct product over all buckets. The small part is a quotient of $B^m$. Indeed, in each bucket there are now enough coordinates, and by divisibility one may allocate a different coordinate to every factor and reduce it modulo that factor. Unused coordinates can be discarded.

The rounding overhead is just one geometric sum,
```math
 \log |B|\le \frac1m\sum_j a_j 2^j
       +\sum_{j=0}^{\lceil\log b\rceil}2^j
 \le \frac{4L}{m}+4b=O(b).
```
Here $\sum_i\lceil\log m_i\rceil\le2L$. Thus $|B|$ is polynomial in $L$ and $m\log|B|=O(L)$.

Enumerate all elements and characters of $B$. For each nontrivial character a uniform element has phase distance at least $1/8$ with probability at least $1/4$, since the image is uniform on the roots of unity of some order at least two. The scalar potential argument with $32\lceil\log|B|\rceil$ choices, now minimizing over elements of $B$ and counting this success event, gives a list $V$ succeeding on at least $1/32$ of its entries for every such character.

For each row $j$ of $C_m$ and $v\in V$, take the element
```math
 ((C_m)_{j1}v,\ldots,(C_m)_{jm}v)\in B^m
```
and project it to the small part. Any nontrivial character pulls back to a nonzero tuple in the dual group $\widehat B^m$. By the encoder with discrete length, on at least $\delta T(m)$ rows the induced character of $v$ is nontrivial. Thus we succeed on at least a fraction $\delta/32$ of the list, whose length is $O(m\log |B|)$.

## From lists to a symmetric subset

Extend each part's list by zero in the other part and balance their lengths as before. Every nontrivial character is nontrivial on at least one part. If both lists were used, two balancing steps in all cost a factor at most nine. We get a separating list of length $O(L)$ with success fraction at least $\sigma=\delta/1152$. Delete zero entries, which never succeed. Let $q$ be the remaining length.

If $N\le4q+2$, take the whole group. Otherwise replace each entry $g$ by a pair $a,a+g$ disjoint from all earlier pairs. Each previously used point excludes at most two possible $a$, so one can always use one of the first $4q+1$ elements in coordinate order. The two new points are distinct. For every character the absolute value of the sum on this pair is $|1+\chi(g)|$, at most $2\cos(\pi/16)$ on successful entries. The set $U$ of all $2q$ points therefore has bias at most $1-\sigma(1-\cos(\pi/16))$.

Take $S=U\cup(-U)$. The extra elements have total count at most $|U|$, so the triangle inequality gives bias at most
```math
 \rho=1-\tfrac12\sigma(1-\cos(\pi/16))<1 .
```
All stages are deterministic with polynomial bit cost in $L$. Only the small group $B$, polynomially short lists, and groups of size $O(L)$ have been enumerated. This proves the theorem.
