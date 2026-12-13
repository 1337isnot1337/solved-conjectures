# When does divisibility admit a finite automaton for the possible endings?

**Partial result for [Shallit's Problem 14](https://cs.uwaterloo.ca/~shallit/Talks/bc4.pdf#page=40).** The input to the original question is a synchronous automaton reading two numbers $A,B$ written in base $k$. It asks whether an accepted pair has $B>0$ and $B\mid A$. We classify the regular sets of allowed divisors for which a stronger problem always has an effective finite-state solution. The unrestricted yes-or-no question remains open.

## The classification

Fix $k\ge2$. Use canonical positive numerals for a regular language $\mathcal D$ of divisors. Let $L(B)$ be the digit length of $B$. For any automatic relation $\mathcal R(A,B)$ on nonnegative integers, consider the language

```math
\mathcal E_{\mathcal R}(\mathcal D)
=\{(T,B):B\in\mathcal D,\ 0\le T\lt k^{L(B)},\ \exists A\ge0\ [\mathcal R(A,B)\land B\mid A\land A\equiv T\bmod k^{L(B)}]\}.
\tag{1}
```

Here $(T,B)$ is a word of exactly $L(B)$ digit pairs with leading zeros on $T$ as needed. It records precisely the possible endings of successful inputs, starting at the first nonzero divisor digit. Thus recognizing the entire language gives the answer by an emptiness test. In the original input relation we can freely allow common leading zeros and strip them by taking a left quotient and then adding arbitrary common zero pairs. This preserves the represented numbers.

Let $B_{\star}$ denote the largest divisor of $B$ coprime to $k$, and $r(B)$ the multiplicative order of $k$ modulo $B_{\star}$, with order one at modulus one. Write $k=h^e$ where $h$ is not a perfect power. The **core** of $B$ is what remains on deleting all trailing zero digits. Its value may share primes with $k$.

**Theorem.** The following properties of $\mathcal D$ are equivalent.

1. For every automatic relation $\mathcal R$, the language (1) is regular.
2. For every automatic relation, every successful $B\in\mathcal D$ has a successful numerator of at most $O_{\mathcal R,\mathcal D}(L(B)^2)$ digits, with zero counted as one digit.
3. $r(B)=O_{\mathcal D}(L(B)^2)$ on $\mathcal D$.
4. With finitely many exceptions, the cores $b$ are covered by finitely many equations of the form (2) below.
5. $r(B)=O_{\mathcal D}(L(B))$ on $\mathcal D$.

The equations in property 4 use positive integers $D,P$, a nonzero integer $C$ and an integer $z$.

```math
D b=P k^{L(b)}+C,\qquad \lvert C\rvert/P=h^z.
\tag{2}
```

These equivalent properties are decidable from a DFA for $\mathcal D$. In the positive case (1) is effectively regular and each of its words is realized by a numerator with only $O_{\mathcal R,\mathcal D}(L(B))$ digits. In the negative case we can effectively give a regular subfamily with one divisor at each length in an infinite arithmetic progression and an automatic query for which, on that progression,

* the number of words of length $L$ in (1), divided by $L^2$, tends to infinity,
* every regular sublanguage of (1) has only $O(L)$ words of length $L$, and a regular sublanguage attains linear growth.

The constant in the second bound may depend on the sublanguage. Thus a finite automaton accepting only correct endings must miss a fraction tending to one along those lengths. This does not exclude other decision methods.

For example the cores $k^m-1$ and $k^m+1$ satisfy the test. In base two the cores $2^m+3$ for $m\ge2$ fail it. They are the numerals `1` followed by $m-2$ zero digits and then `11`. On this family the obstruction is the multiplicative independence of 2 and 3.

## An effective test by pumping the divisor

Take a DFA with $N$ states for the cores, keeping the original divisor state in the product. This language is regular by right quotient by zero strings and requiring a nonzero last digit. If a canonical core has length $L>N$, its first $N$ digits include a loop. Write the word as $uvw$, with $d=\lvert v\rvert\ge1$, $\lvert u\rvert+d\le N$, and $w$ nonempty. Put $U=[u]_k,V=[v]_k,W=[w]_k$, with the empty word of value zero. Define

```math
D_0=k^d-1,\quad P=D_0 U+V,\quad c=D_0W-Vk^{\lvert w\rvert},
\qquad D=k^{\lvert u\rvert}D_0,\quad C=k^{\lvert u\rvert}c.
```

Summing the geometric series gives, for $t\ge1$,

```math
b_t=[uv^tw]_k,\qquad L_t=\lvert u\rvert+dt+\lvert w\rvert,
\qquad D b_t=P k^{L_t}+C.
\tag{3}
```

The canonical first digit gives $P>0$ and the final core digit gives $k\nmid c$, in particular $c\ne0$.

A positive rational multiplicatively dependent with $k$ must be $h^z$ for an integer $z$, by comparing prime exponents and using that their gcd in $h$ is one. Consequently if $\lvert C\rvert/P$ is dependent with $k$, so is $\lvert c\rvert/P$. Write $P=P_0h^f$ with $h\nmid P_0$. Integrality and $k\nmid c$ then force

```math
c=\pm P_0h^j,\qquad 0\le j\lt e.
\tag{4}
```

Enumerate all $u,v$ within the state bound with $P>0$ and all choices (4). The resulting finite cover test is regular. To check (2) recognize the power $k^{L(b)}$ by its one followed by exactly the digit positions of the canonical core, and use fixed integer linear arithmetic on synchronized tracks. Test containment for all cores longer than $N$ by regular-language difference and emptiness.

If the test succeeds, property 4 holds. If it fails, take one uncovered core and its loop. In (3) the numbers $k$ and $-C/P$ are multiplicatively independent, since a dependence up to a sign can be squared. Since the loop also returns to the same original divisor state, a single suffix of $q$ zero digits completes **every** $uv^t w$ to a word of $\mathcal D$. We will use $B_t=k^q b_t$.

## The positive case

Suppose we have a cover (2), and put $L=L(b)$. Except at bounded lengths, $m=eL-z$ is positive. There is a fixed positive integer $a$ such that

```math
D b=a(h^m\pm1).
```

Indeed $a=\lvert C\rvert$. The part of $b$ supported on primes of $k$ therefore divides $a$. Writing $a_{\star}$ for the factor of $a$ coprime to $k$, we have $b_{\star}\mid a_{\star}(h^{2m}-1)$. With $\varphi(1)=1$, put $j=\varphi(a_{\star})$. Then $h^{2mj}$ is one modulo $a_{\star}$. The geometric sum of $a_{\star}$ terms in this last base is divisible by $a_{\star}$. Hence

```math
b_{\star}\mid h^{2mja_{\star}}-1,\qquad r(b)\le 2mja_{\star}.
```

Trailing zeros do not change $r$, so this proves property 5. In particular property 5 implies 3.

For now take $B=b$. In any successful word retain the whole suffix of $L$ digit pairs starting at the first significant digit of $b$. In the prefix only the numerator digits can vary. In this graph the [short representative lemma](residue-length.md) replaces the prefix by a path with the same endpoints and the same residue modulo $b_{\star}$ of length $O_{\mathcal R,k}(r(b))$. This preserves the final numerator modulo $b_{\star}$ and all its last $L$ digits. It also preserves it modulo $b/b_{\star}$ for large $L$, as $b/b_{\star}$ divides $k^L$ then. At the finitely many small cores one can test each possible ending by intersection with a fixed-modulus automaton and find a shortest realization if one exists.

It follows that a computable fixed integer $H$ suffices to realize all successful endings in exactly $HL$ digit pairs, padding on the left. We explain why linear length here gives a regular language of endings. It is important to check the remaining divisibility test, since both numbers are varying.

### Reading a bounded number of rows

Write $Y=k^L$ and split the padded input into $H$ rows of $L$ digit pairs. Guess the entry and exit states of each row in the original automaton, respecting their joins, then read all rows at once, one column per step. Check that the divisor is confined to its last row and has length exactly $L$ there. The last row on the numerator track is the desired $T$. Index the numerator rows from the least significant end by $A_0,\ldots,A_{H-1}$, so $A=\sum_i A_iY^i$.

Test $Db=P Y+C$ for the chosen family. For $s=H-1$, the identity

```math
P^s D A=(P Y+C)U+V
```

holds with

```math
\begin{aligned}
V&=D\sum_{i=0}^s A_i P^{s-i}(-C)^i,
\\ U&=D\sum_{i=1}^s A_i P^{s-i}
\sum_{j=0}^{i-1}(P Y)^{i-1-j}(-C)^j .
\end{aligned}
```

This follows by subtracting $(-C)^i$ from $(P Y)^i$. Thus $b\mid A$ is equivalent to the existence of an integer $t$ with

```math
V=t(P Y+C),\qquad U+t\equiv0\pmod{P^s}.
\tag{5}
```

Since $\lvert V\rvert=O(Y)$ with an explicit coefficient sum and $P Y+C=Db\ge DY/k$, only boundedly many values of $t$ are needed. For fixed $t$ the first test is linear in the row values and $Y$, and the second uses just their residues modulo a fixed integer. Both are finite-state. In these linear tests one can prepend a column of zeros, writing a one there and zeros elsewhere for the $Y$ track. Project to the final row. This constructs (1) for the cores, keeping arbitrary correlations of the input tracks.

For general $B=k^q b$, any successful numerator ends in $q$ zero digits. Split the padded accepting run at the start of these final common zero pairs. Take the product with the divisor-language automaton, so the split state handles acceptance on both tracks. For each possible split state apply the core construction with that state as final, requiring the divisor prefix to end in a nonzero digit. Append the regular set of common zero strings taking that state to acceptance. The resulting suffix has length $L(b)+q$, and the realizing numerator has length at most $H L(b)+q$. Taking the finite union proves properties 1 and 2.

## The negative case

The [obstruction proof](residue-obstruction.md) starts with (3) for the uncovered word. It gives orders growing faster than the square of the length along the entire pumped family, a query with no quadratic bound on the shortest witnesses there, and the stated bound on all regular sublanguages of endings for another query. This excludes properties 1, 2 and 3 and completes the equivalence, including the effectiveness of the classification.

Given just a query, one can project its accepted words to their positive divisors, strip leading zeros and run this test. In the positive case it decides Shallit's question for the query. Failure of the test concerns **some** queries on those divisors. It gives no answer about whether the given query has a witness.

[Sources, comparison and checks](source-and-checks.md) · [Exact checker](check_regular_divisors.py)
