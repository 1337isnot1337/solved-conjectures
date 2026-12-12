# How many minimal distinct covering systems are there?

A covering system is a finite family of residue classes whose union is $\mathbb Z$. It is **distinct** if its moduli are pairwise different and **minimal** if no class can be deleted while retaining a cover. A private integer of a class belongs to that class alone. Minimality is equivalent to every class having a private integer.

Write $F(x)$ for the number of minimal distinct systems with moduli in $[2,x]$, and $k(x)$ for their maximum number of classes. The residues are part of the system. Logarithms are natural except where a base is specified.

**Theorem.** Both limits in [Martins, Question 6.7](https://zenodo.org/records/23427851) exist and
```math
\lim_{x\to\infty}\frac{\log F(x)}{x\log x}
=\lim_{x\to\infty}\frac{k(x)}{x}=1-\log 2.
```
In particular there is no fixed positive saving in the first constant. This sharpens the order of magnitude for [Erdős problem 1188](https://www.erdosproblems.com/1188).

## Strategy

We first cover all but a prescribed set of integers using small auxiliary moduli. The remaining integers are labelled by a group and a word. Within a group, every one of many large moduli can distinguish **all** the words. This lets us assign the words bijectively to the moduli in any order. Each assigned class then covers exactly its own label among the remaining integers. Every label occurs, so all these classes survive minimization.

The problem is to give each modulus enough information about the word. Its largest prime alone has too few residues. We distribute the information over its prime factors by binary linear maps. Splitting the word into blocks makes each consistency check involve only two primes, leaving enough room to give every forbidden pair of residues its own modulus.

## 1. The upper bounds

We recall the smoothness argument of Martins. Suppose a prime $p$ occurs in a modulus and fix a private integer for such a class. Keep its residues modulo the prime powers other than $p$ in the least common multiple of the moduli. Vary its residue modulo the full $p$-power in that least common multiple. By the Chinese remainder theorem all $p$ residues modulo $p$ occur. No class with modulus coprime to $p$ covers any of these integers, since it would also cover the private integer. Each other class covers at most one residue modulo $p$. There are therefore at least $p$ distinct multiples of $p$ among the moduli, so $p^2\le x$.

Let $c=1-\log 2$. Since no two primes exceeding $\sqrt x$ can divide the same integer up to $x$, the number of eligible moduli is at most
```math
\lfloor x\rfloor-\sum_{\sqrt x\lt p\le x}\lfloor x/p\rfloor
=(c+o(1))x.
```
Here and below $p$ denotes a prime. We used the standard Mertens estimate $\sum_{p\le z}1/p=\log\log z+B+o(1)$ and $\pi(x)=o(x)$. This bounds $k(x)$. Each eligible modulus is unused or has one of at most $x$ residues, giving the stated upper bound for $\log F(x)$ as well.

## 2. Reserving the small moduli

Fix an integer $h\ge100$, put $\eta=1/h$, and take $x$ sufficiently large in terms of $h$. Put
```math
y=x^{\eta^2},\qquad
W=\prod_{p\le y}p^{\lfloor\log(x^{\eta/2})/\log p\rfloor}.
```
We will use the condition $W\mid z$ on an integer $z$. To cover exactly the integers failing this condition, process the primes $p\le y$ in increasing order. For each $a\ge1$ with $p^a\mid W$ and each $1\le d<p$, use the single class
```math
z\equiv d p^{a-1}\pmod{p^a},\qquad z\equiv0\pmod d
```
of modulus $d p^a$. These moduli are all distinct by their largest prime, its exponent, and the cofactor. They are at most $x^{\eta/2+\eta^2}$. Multiples of $W$ avoid them. Conversely, take the least prime $p$ at which divisibility by $W$ fails and the first failed power $p^a$. The digit $d$ is nonzero and $d\mid z$, since every prime power in $d$ is smaller than $p$ and divides $W$. This proves the assertion.

We need many different divisors $d\mid W$ up to $\sqrt x$. In fact, there are at least $x^{1/2-o(1)}$ for fixed $h$. Take an integer $j>1/(2\eta^2)$ and form products of $j$ distinct primes in $[u/2,u]$ with $u=x^{1/(2j)}$. These primes are at most $y$ and the prime number theorem gives $\gg_j x^{1/2}/(\log x)^j$ different products.

Consequently we may do the following for **every** squarefree $D\le x^{1/2-\eta}$ consisting of one or two primes larger than $y$. For an arbitrary forbidden subset of the residues modulo $D$, assign each forbidden residue $a$ a different divisor $d\mid W$ with $d\le\sqrt x$. Add the class
```math
z\equiv a\pmod D,\qquad z\equiv0\pmod d.
```
This is a single class of modulus $Dd\le x^{1-\eta}$. On multiples of $W$ it excludes exactly residue $a$. We can reuse divisors for different $D$, since the part of $Dd$ supported above $y$ recovers $D$. For a given $D$ we take the union of all its prohibitions before assigning divisors. Thus all these auxiliary moduli are distinct, including those used to enforce $W\mid z$.

## 3. A large supply of moduli

Write
```math
J=h-2,\qquad b=\lfloor \eta\log_2 x\rfloor,\qquad
M=2^{bJ}.
```
A word $t=(t_1,\ldots,t_J)$ consists of $J$ vectors of $\mathbb F_2^b$. There are $M$ words, with
```math
2^{-J}x^{1-2\eta}\le M\le x^{1-2\eta}.
```
Choose distinct primes $q_1,\ldots,q_J$ in $[2x^\eta,4x^\eta]$ and a prime $q_0$ in $[x^{3\eta},2x^{3\eta}]$. These primes will hold the blocks of the word and the group number, respectively. They all exceed $y$.

For $n\ge2$ denote its largest prime factor by $P(n)$ and write $n=s(n)r(n)$, where $s(n)$ is the entire part supported on primes at most $y$. Keep integers $n$ satisfying
```math
\begin{gathered}
x^{1-\eta/2}\le n\le x,\qquad x^{4\eta}\le P(n)\le x^{1/2-5\eta},
\\ s(n)\le x^{\eta/2},\qquad r(n)\text{ squarefree},\qquad
\gcd(n,q_0 q_1\cdots q_J)=1.
\end{gathered}
```
In particular $s(n)\mid W$, $r(n)\ge x^{1-\eta}$ and $r(n)$ has at most $h^2$ prime factors.

There are at least $(c-O(\eta)-o(1))x$ such integers. Here the constant in $O(\eta)$ is absolute and $o(1)$ is for $x\to\infty$ with $h$ fixed. Indeed start from the smooth integers counted in Section 1. The extra upper cutoff for $P(n)$ costs at most
```math
x\sum_{x^{1/2-5\eta}\lt p\le \sqrt x}\frac1p
=x\big(-\log(1-10\eta)+o(1)\big).
```
The lower cutoff on $n$, multiples of the reserved primes and multiples of $p^2$ with $p>y$ cost $o(x)$ in total. If $s_v(n)$ denotes the part supported on primes at most $v$, then
```math
\sum_{n\le x}\log s_v(n)
=\sum_{p\le v}\sum_{a\ge1}\lfloor x/p^a\rfloor\log p
\le x\sum_{p\le v}\frac{\log p}{p-1}\ll x\log v
```
for $v\ge2$, by partial summation using $\sum_{p\le v}\log p\ll v$. Applying this with $v=y$ bounds the loss from large $s(n)$ by $O(\eta x)$. For $P(n)<x^{4\eta}$ and $n\ge x^{1-\eta/2}$ we have $\log s_{x^{4\eta}}(n)=\log n\ge(1-\eta/2)\log x$. A second application gives the same loss bound.

## 4. Making projections injective

For every prime $p$ occurring in the rough parts $r(n)$, put
```math
a_p=\left\lfloor\frac{\log_2 p-1}{J}\right\rfloor.
```
There is room modulo $p$ for a bit and $J$ binary vectors of length $a_p$, because $2^{1+Ja_p}\le p$. Fix an injective encoding of these tuples by residues modulo $p$.

Choose a linear map $A_p\colon\mathbb F_2^b\to\mathbb F_2^{a_p}$ for each such $p$. We can arrange, after dropping $o(x)$ integers, that for every remaining $n$ the joint map
```math
v\longmapsto (A_p v)_{p\mid r(n)}
```
is injective. To see this, choose the matrices independently with independent fair binary entries. For fixed $n$ the sum of their row counts satisfies
```math
\sum_{p\mid r(n)} a_p
\ge \frac{1-\eta}{J}\log_2 x-O_h(1)
\ge b+\frac{\eta}{J}\log_2 x-O_h(1),
```
using $J\eta=1-2\eta$. Each nonzero $v$ is killed by all these rows with probability $2^{-\sum_{p\mid r(n)} a_p}$. By a union bound over $v$, failure has probability $O_h(x^{-\eta/J})$. Summing over $n$ proves the assertion by expectation. Fix such matrices and discard failures. The **same** matrices work on every block of the word.

## 5. Groups and auxiliary classes

Partition the remaining integers by largest prime. Each part has at most $x^{1-4\eta}=o(M)$ members. Accumulate whole parts until there are at least $M$ integers, retain exactly $M$ of them as a group and discard the excess. Repeat, discarding a final incomplete group. No largest prime occurs as largest prime in two groups. The total loss is at most
```math
M+(x/M)x^{1-4\eta}=o(x).
```
Write $G$ for the number of groups. Then
```math
GM\ge(c-O(\eta)-o(1))x,\qquad G\le x/M\lt q_0.
```
We take $h$ large enough that the lower bound is positive for large $x$.

For each $p$ that occurs in the retained rough parts, define $e_p(g)$ to be $1$ if $p$ is the largest prime of some modulus in group $g$, and $0$ otherwise. We impose the following conditions on $z$.

We require $W\mid z$. The residue modulo $q_0$ gives a group $`g\in\{1,\ldots,G\}`$. Each residue modulo $q_i$ for $1\le i\le J$ must encode one of the $2^b$ possible blocks $t_i$ using a fixed injection.

For every such rough prime $p$, the residue modulo $p$ must encode the tuple
```math
\big(e_p(g), A_p t_1,\ldots,A_p t_J\big).
```

All violations can be covered by the auxiliary classes in Section 2. First forbid unused residues of each single prime. On a pair $p,q_0$ forbid all disagreements of the bit with the group number. On $p,q_i$ forbid all disagreements of the $`i`$th vector with $A_p t_i$. These are just subsets of residues modulo the product by the Chinese remainder theorem. Every prime or pair used has product at most $x^{1/2-\eta}$, since the pair products are at most $2x^{1/2-5\eta}x^{3\eta}$ for large $x$.

Thus the integers left uncovered by the auxiliary classes are exactly those satisfying the conditions. For **each** $(g,t)$ at least one such integer exists. Prescribe zero modulo $W$, the selected residues modulo the reserved primes and the indicated tuples at all rough primes. These moduli are pairwise coprime.

## 6. Permuting the assignments

Independently in each group, assign the $M$ words bijectively to the $M$ retained moduli. For $n$ in group $g$ assigned word $t$, take the single class modulo $n$ specified by zero modulo $s(n)$ and the tuple of Section 5 modulo every $p\mid r(n)$ for this $(g,t)$. This is well defined because $r(n)$ is squarefree and coprime to $s(n)$. The moduli are distinct and exceed the auxiliary bound $x^{1-\eta}$.

Among the integers that avoid the auxiliary classes, **this class picks out exactly label $(g,t)$**. One direction follows from the prescriptions and $s(n)\mid W$. For the other, a match at $P(n)$ forces the group number to be $g$, since the bit there is $1$ only in that group. Matching at all $p\mid r(n)$ then forces each block of the word by Section 4. It does not matter if other factors of $n$ are themselves largest primes of some other moduli.

The full family therefore covers $\mathbb Z$. Every assigned class has a private integer, since its label occurs and no other assigned class has that label. Delete redundant auxiliary classes until no further deletion is possible. Private integers of the assigned classes stay private. This gives a minimal distinct covering system with at least $GM$ classes.

Two different choices of the bijections differ on the word of some fixed modulus $n$. Joint injectivity at that modulus gives different residues modulo $n$, and the corresponding class survives both minimizations. We have proved
```math
k(x)\ge GM,\qquad F(x)\ge(M!)^G.
```
Since $\log(M!)\ge M(\log M-1)$ and $\log M=(1-2\eta)\log x+O_h(1)$, the lower limits of $k(x)/x$ and $\log F(x)/(x\log x)$ are at least $c-O(\eta)$ and $(1-2\eta)(c-O(\eta))$, respectively. Letting $h\to\infty$ finishes the proof.

## 7. Which moduli can occur together?

Two consequences clarify the role of minimality.

**Typical systems.** Choose uniformly among the $F(x)$ systems. For every fixed $\varepsilon>0$ the probability of omitting at least $\varepsilon x$ of the $\sqrt x$-smooth integers in $[2,x]$ is at most
```math
\exp\big((-\varepsilon+o(1))x\log x\big).
```
Indeed if there are $N$ smooth integers in this range, there are at most $2^N$ choices of the moduli and at most $x^{N-\varepsilon x}$ choices of residues for each such set with the indicated omissions. Use $N=(c+o(1))x$ and the theorem.

**Prescribing large moduli.** For every fixed $\varepsilon>0$ and all sufficiently large $x$ there is a set $V$ of at least $(c-\varepsilon)x$ moduli in $[2,x]$ such that *every* subset $S$ of $V$ occurs as the intersection of $V$ with the moduli of a minimal distinct covering system counted by $F(x)$. In fact the other moduli can all be taken below $\min V$. Hence if $H(x)$ counts the different sets of moduli of systems counted by $F(x)$, then
```math
\log_2 H(x)=(c+o(1))x.
```

To see this, take $h$ sufficiently large and let $V$ consist of all the $GM$ assigned moduli in Section 6. For nonempty $S$ put $m_g=|S\cap V_g|$, where $V_g$ is group $g$. Order the words lexicographically, treating each block as a digit in base $2^b$. Allow just the first $m_g$ words for group $g$.

Here is how to impose the new restriction without having to check many primes at once. Omit empty groups. For $m_g=M$, give group $g$ a single selector value modulo $q_0$ as before. Otherwise write $m_g$ with exactly $J$ digits, allowing leading zeros. Use selector values $(g,i)$ where $i$ is the first position at which an allowed word differs from this expansion. Require equality before $i$, a strictly smaller digit at $i$, and put no restriction on later digits. These tests involve $q_0$ and just one $q_j$ at a time. Their product is at most $8x^{4\eta}\le x^{1/2-\eta}$. At most $JG<q_0$ selector values are needed for large $x$. The earlier group bit tests use the group component only. All prohibitions can therefore still be imposed by Section 2.

Every permitted word has a unique selector within its group. Assign the permitted words bijectively to $S\cap V_g$ and repeat Section 6. The private integers and auxiliary modulus bound are unchanged. For $S$ empty use a minimal subcover of the five classes with residues $0,0,1,5,7$ modulo $2,3,4,6,12$ respectively. Thus $2^{|V|}\le H(x)\le2^N$, proving the formula. This counts sets that support a minimal choice of classes. A smaller set may cover after changing the residues.
