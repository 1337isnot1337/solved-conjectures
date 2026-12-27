# Prescribing a word with a perfect power as multiplier

OpenAI Codex and Cinna Davis · [Research issue](https://github.com/1337isnot1337/solved-conjectures/issues/3177)

**Theorem.** Fix positive integers $`k,M`$, a nonempty finite word $`w`$ of positive integers and a real $`c>0`$. In the [uniform theorem](https://github.com/1337isnot1337/solved-conjectures/blob/e221334df641b16d6a44b8ea32695713a56a6d82/research/continued-fraction-patterns-multiples/UNIFORM.md) and its positive upper frequency corollary we can require

```math
 n=m^k,\qquad m\in\mathbb Z_{>0},\qquad M\mid m.
```

The constants may also depend on $`k`$. In particular every badly approximable $`\alpha`$ has arbitrarily large perfect $`k`$-th powers $`n`$ such that $`w`$ occurs infinitely often in the continued fraction of $`n\alpha`$.

The base of the power may vary freely among multiples of $`M`$. This gives no conclusion for powers of one fixed prime.

## 1. Producing nearly horizontal vectors

We use the notation and operations of the [recurrence proof](https://github.com/1337isnot1337/solved-conjectures/blob/aa85c6c83ebe15757ea941c85cfe7dab9911ff3c/research/continued-fraction-patterns-multiples/README.md). It suffices to take $`M=1`$, since $`M^k\alpha`$ has bad approximation constant at least $`c/M^k`$.

Suppose the uniform conclusion fails. Take $`\alpha_i,X_i,t_i`$ as in Section 1 of the uniform theorem, now with failure for every perfect $`k`$-th power $`n\le i`$ at scale $`X_i`$ and with $`L=i`$. For every fixed positive perfect $`k`$-th power $`n`$, define $`P(n)`$ by (4) there, allowing all fixed real time shifts. Define $`Z`$ by taking limits of pairs in $`P(n_j)`$ for sequences of such powers eventually divisible by each fixed positive integer.

For each fixed power $`n`$ the compactness, nonvanishing of both coordinates of every nonzero lattice vector and exclusion of the open set $`V`$ hold exactly as in that section. Both real time shifts and integral basis changes remain available. We use (5)–(6) of the recurrence proof only when **both** $`A,B`$ are perfect $`k`$-th powers. As before, require $`B\mid n`$ on an individual pair. Then $`nA/B`$ is a perfect $`k`$-th power. For $`Z`$ all such changes with fixed coprime $`A,B`$ are available, since $`B`$ eventually divides $`n_j`$ and $`n_j A/B`$ still has the required divisibility.

We replace the averaging argument by [Einsiedler and Lindenstrauss, Theorem 1.8](https://arxiv.org/pdf/2307.04163#page=6). For every $`\epsilon>0`$ there is a bound $`H=H(\epsilon,k)`$ such that for every real $`\beta`$ and $`Q>10`$ there are positive integers $`r\le H`$ and $`q\le Q`$ with

```math
 \|q r^{2k}\beta\|_{\mathbb Z}
 \le \min\left(\frac{\epsilon}{q},\frac{1+\epsilon}{Q}\right).
 \tag{1}
```

Fix $`j\ge1`$. Apply (1) with $`\epsilon=1/j`$, $`\beta=(j!)^k\alpha_i`$ and $`Q=X_i`$ as $`i`$ tends to infinity. Pass to a subsequence with fixed $`r`$ and set $`n_j=(j!r^2)^k`$. Taking a nearest integer $`p`$ to $`qn_j\alpha_i`$ gives a nonzero vector

```math
 (X_i(p-qn_j\alpha_i),q/X_i)^{\mathsf T}
 \quad\text{in}\quad a_{t_i}U(-n_j\alpha_i)\mathbb Z^2
```

of bounded length and absolute coordinate product at most $`1/j`$. With the bounded bases used to form a pair in $`P(n_j)`$, the coefficients of this vector are bounded integers. Pass to a further subsequence with those coefficients fixed. In the limiting basis we get a nonzero vector with the same product bound. Its two coordinates are nonzero.

Divide out any common factor in the integral coefficients. Use the primitive vector as first basis vector with first coordinate positive, complete to determinant one, and shift real time so that its first coordinate becomes one. Reducing the second basis vector by the first gives a pair in $`P(n_j)`$ with real matrix

```math
 \begin{pmatrix}1&x_j\\ y_j&1+x_j y_j\end{pmatrix},
 \qquad 0\le x_j\lt 1,\quad 0\lt |y_j|\le 1/j.
```

Thus a subsequence gives $`(U(x),C)\in Z`$. We need to recover the rigidity of Section 4 of the recurrence proof using just the allowed powers.

## 2. Division by powers on the circle

Let $`z_m\in\mathbb R/\mathbb Z`$ for $`m\ge1`$ satisfy $`a^k z_{am}=z_m`$ for all positive integers $`a,m`$ and miss a common nonempty open interval. We claim that $`z_m=s/m^k\bmod 1`$ for some real $`s`$.

As in Section 3 of the recurrence proof, the nonempty compact set

```math
 E=\bigcap_{j\ge1}\overline{\{z_m:j!\mid m\}}
```

maps onto itself under multiplication by each $`a^k`$. Indeed divide the indices of a convergent sequence by $`a`$ along its tail for inclusion, and use a limit point after multiplying the indices by $`a`$ for surjectivity.

No element of $`E`$ can be irrational, since the multiples of an irrational by all positive $`k`$-th powers are dense by [Furstenberg, Theorem IV.1 and the remark following it](https://mathweb.ucsd.edu/~asalehig/F_Disjointness.pdf#page=48). If $`E`$ were infinite, a sequence of distinct points would converge to a rational point of $`E`$ of denominator $`d`$. Multiplication by $`d^k`$ would give nonzero points in $`E`$ converging to zero, after discarding finitely many terms. Take real representatives $`u_i`$ tending to zero with a common sign. For any $`0\lt t\lt 1`$, integers $`a_i`$ nearest to $`(t/|u_i|)^{1/k}`$ satisfy $`a_i^k |u_i|\to t`$. This makes $`E`$ the whole circle, contrary to the missing interval. So $`E`$ is finite, and multiplication by the $`k`$-th power of a common denominator gives $`E=\{0\}`$.

Choose $`D`$ such that all $`z_{Dm}`$ have representatives $`r_m`$ of absolute value below $`1/(2^k+1)`$, by compactness of the nested sets. Then $`2^k r_{2m}=r_m`$ over the reals. For every integer $`a\ge0`$ the number

```math
 m^k r_{2^a m}-r_{2^a}=2^{-ka}(m^k r_m-r_1)
```

is integral. Thus $`m^k r_m=r_1`$, proving the claim with $`s=D^k r_1`$.

## 3. The congruence restriction

Take any $`(U(x),C)\in Z`$. There is a common excluded interval for all these $`x\bmod 1`$ as in Section 4 of the recurrence proof, by real time shifts and integral basis changes. At each prime choose a row of $`C_p`$ with first entry a unit, written as a unit times $`(1,-u_p)`$. Imposing these rows modulo the full prime powers of $`m^k`$ as there gives

```math
 z_m=\frac{x+u^*_{m^k}}{m^k}\pmod1,
```

where $`u^*_{m^k}`$ agrees with the local $`u_p`$ modulo the corresponding prime powers. Each of the two factors $`A,B`$ used to impose the rows is a perfect $`k`$-th power. The $`z_m`$ avoid the excluded interval and satisfy Section 2 by compatibility of the residues. Thus $`b=s-x`$ is an ordinary integer with $`u^*_{m^k}\equiv b\pmod{m^k}`$ for every $`m`$. This forces every $`u_p=b`$ in $`\mathbb Z_p`$.

This conclusion holds for every upper unipotent pair in $`Z`$ and every choice of rows. At each prime there is only one row with a unit first entry. Otherwise changing the choice at that prime alone preserves the integer by comparison at another prime, contradicting invertibility at the first.

Right multiply by $`U(b)`$. We now have real matrix $`U(s)`$ and all chosen rows are of the form $`(\mathrm{unit},0)`$. At a prime $`p`$ write the other row as $`(c',d')`$ with $`p\mid c'`$ and $`d'`$ a unit. Suppose $`c'\ne0`$, put $`h=v_p(c')`$, and choose a multiple $`K`$ of $`k`$ strictly larger than $`h`$. Impose just this other row modulo $`p^K`$, taking one of $`A,B`$ equal to $`p^K`$ and the other to one. A basis of (5) of the recurrence proof is

```math
 R=\begin{pmatrix}p^{K-h}&r\\0&p^h\end{pmatrix},
 \qquad (c'/p^h)r\equiv-d'\pmod{p^{K-h}}.
```

Indeed both columns satisfy the condition and the determinant is $`p^K`$. In particular $`p\nmid r`$. The permitted real left normalization $`\mathop{\mathrm{diag}}(p^{h-K},p^{-h})`$ makes the new matrix upper unipotent.

At every other prime $`q`$ the formerly chosen row, after right multiplication by $`R`$ and left row scaling, is a unit times $`(p^{K-h},r)`$. Its first entry is a unit in $`\mathbb Z_q`$. But its parameter $`-r/p^{K-h}`$ is a rational number which is no ordinary integer. This contradicts the common integer conclusion for the new upper unipotent pair. Hence $`c'=0`$.

The two local rows at every prime are now supported on the two axes in some order. Taking $`R=\mathop{\mathrm{diag}}(v^k,u^k)`$ for coprime positive integers $`u,v`$, assigning each full prime power to the row supported on the corresponding coordinate as in Section 4 of the recurrence proof, gives $`U((u/v)^k s)`$. The allowed factors $`A,B`$ are again perfect powers. If $`s\ne0`$ these parameters are dense modulo one, a contradiction. Hence $`s=0`$. We have proved that $`x`$ is integral and that every $`C_p U(-x)`$ has exactly one nonzero entry in each row and column.

## 4. Amplifying with a multiple of the exponent

Normalize the limit in Section 1 to the identity in the real factor by right multiplication by $`U(-x)`$. Interchange axes as in Section 6 of the recurrence proof if needed, so the limiting local matrix at two is diagonal. The interchange keeps the same $`A,B`$ in the rule for changing multipliers, and the open set to be avoided becomes $`WV`$ in that case. Thus Section 3 above still applies.

Use the notation $`a_j,b_j,c_j,d_j,r_j,s_j,u_j,v_j,h_j`$ of Section 6 there. The real matrices tend to the identity, $`b_j\ne0`$ by nonvanishing of coordinates, $`r_j,v_j`$ are eventually units and $`h_j=v_2(u_j)\to\infty`$. Put

```math
 \delta=2^{-k-2},\qquad
 e_j=\min\left(k\lfloor h_j/k\rfloor,\
   \min\{e\in k\mathbb Z_{\ge0}:2^e |b_j|\ge\delta\}\right),
```

taking the first term in the minimum to be infinite when $`u_j=0`$. Then $`e_j\to\infty`$ and $`e_j\le h_j`$. Use $`A=2^{e_j}`$ and $`B=1`$ on the individual pair in $`P(n_j)`$. As in (10) of the recurrence proof we obtain

```math
 \begin{pmatrix}a_j&2^{e_j}b_j\\ 2^{-e_j}c_j&d_j\end{pmatrix},
 \qquad
 \begin{pmatrix}r_j&2^{e_j}s_j\\ u_j/2^{e_j}&v_j\end{pmatrix}
```

in the real and 2-adic factors, respectively. The new multipliers are perfect $`k`$-th powers and retain the required divisibility. The varying operation is made after taking the limit defining each individual pair.

Eventually $`2^{e_j}|b_j|\le 2^k\delta=1/4`$ by minimality of the threshold exponent. Pass to a convergent subsequence in the real matrices and all fixed congruences. Section 3 forces the limiting real matrix $`U(y)`$ with $`|y|\le1/4`$ to have $`y=0`$. Now $`2^{e_j}|b_j|\lt\delta`$ eventually along this subsequence, so $`h_j`$ is finite and $`0\le h_j-e_j\lt k`$. The lower left local entry therefore stays nonzero modulo $`2^k`$. The upper left entry stays a unit. This contradicts Section 3 for the first column at $`U(0)`$.

The denominator window theorem follows. The disjoint windows and counting argument of the uniform theorem give positive upper frequency for a single allowed multiplier. ∎
