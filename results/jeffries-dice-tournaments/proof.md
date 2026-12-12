# Prescribing a tournament at every roll count in a finite list

For dice $D_i,D_j$, let $S_i(t),S_j(t)$ be independent sums of $t$ independent rolls of the indicated dice. Define the margin

```math
 W_{ij}(t)=\Pr(S_i(t)>S_j(t))-\Pr(S_i(t)\lt S_j(t)).
```

A **tie in the tournament** means $W_{ij}(t)=0$. Individual plays can end in a draw even when the tournament has a winner.

**Theorem.** Fix $n,m\ge1$. For each $1\le t\le m$ prescribe a direction or a tie independently on every pair of $n$ vertices. There are $n$ fair dice with equally many faces labeled by positive integers that realize all the prescriptions. The same dice are used for every $t$. Every directed edge has win probability strictly greater than $1/2$ at the prescribed time.

In fact, for fixed $n,m$, **every sufficiently small rational array of margins** for $i\lt j$ and $1\le t\le m$ can be realized exactly. An entry equal to zero can be imposed without taking a limit.

The strict case answers [Jeffries's question](prior-art.md) for an arbitrary sequence. Listing all $3^{\binom n2}$ partial tournaments gives one set of fair dice realizing each at a specified time, as requested in the occurrence question of Buhler, Graham and Hales. See [the separate theorem on recurrence](ties.md) for why infinitely many occurrences are different.

## Idea

We compare sums one digit at a time, most significant first. All the high digits together have a symmetric distribution. Their contribution to the margin cancels, so it is only when their sums agree that the low digits matter.

For each pair $i\lt j$ and each time $r$, we arrange a high-digit equality that needs at least $r$ rolls on **each** side. At exactly $r$ rolls this equality uses every roll. A low digit then decides that comparison with adjustable bias. An auxiliary outcome of opposite bias makes the adjustment invisible at every earlier time.

## Construction

Assume $n\ge2$, as there is nothing to impose for $n=1$. Work first with finite distributions on integer vectors compared in lexicographic order. For each index $g=(i,j,r)$ with $i\lt j$ and $1\le r\le m$, allocate three private high coordinates with unit vectors $a_g,d_g,c_g$ and one private low coordinate. Put **all** high coordinates before **all** low coordinates. Order low coordinates by increasing $r$, breaking ties arbitrarily. Write $a,d,c$ for this index's unit vectors and put

```math
 b=r d-(r-1)a.
```

Set $p=1/(8m(n-1))$. The following table gives the part of each die belonging to $g$. In every row, each of the two high signs individually has probability $p$. All unmentioned coordinates are zero. The low sign is sampled independently of the high sign, conditional on the row.

| Die | Row | High vector | Low coordinate at $g$ |
| --- | --- | --- | --- |
| $i$ | A | $\pm a$ | zero |
| $i$ | B | $\pm b$ | sign with mean $x_g$ |
| $i$ | C | $\pm c$ | sign with mean $-x_g$ |
| $j$ | D | $\pm d$ | zero |

Here $-1\le x_g\le1$, and a sign with mean $x$ has probability $(1+x)/2$ of being $+1$. These rows are alternatives in **one** roll. Each die occurs in $m(n-1)$ indices, each assigning it at most $6p$ probability. Assign the remaining probability to the zero vector. In particular the high-coordinate law is independent of every parameter. There is no problem at $r=1$, where $b=d$ on different dice.

## The triangular identity

Fix a comparison between $i$ and $j$ at time $t$ with $i\lt j$. We prove

```math
 W_{ij}(t)=P_{ij,t}\big((x_{uvs})_{s\lt t}\big)+2t p^{2t} x_{ijt}, \qquad (1)
```

where $P_{ij,t}$ is a polynomial with rational coefficients and zero constant term. The notation $x_{ijt}$ abbreviates $x_{(i,j,t)}$.

First, the high vector of the difference of the two totals has the same law as its negative. The contributions from all nonzero high differences therefore cancel. Restrict attention to outcomes in which the high vectors agree.

Consider an index $g=(u,v,r)$. Let $A,B,C,D$ denote the signed counts of the corresponding rows in the rolls of their owners. A positive high sign adds one and a negative sign subtracts one. Set a count to zero when its owner is absent. Equality in the three private coordinates requires

```math
 A=(r-1)B,\qquad D=rB,\qquad C=0. \qquad (2)
```

Indeed the first owner contributes $Aa+Bb+Cc$ and the second contributes $Dd$. If only one owner is present its contribution has to vanish, so (2) still holds.

When $B\ne0$, both owners must be present. The first needs at least $|A|+|B|=r|B|$ rolls and the second at least $|D|=r|B|$. Thus for $r\ge t$ the only possibility with $B\ne0$ is $g=(i,j,t)$ and $B=\pm1$. In that case every one of the $2t$ rolls is determined up to the common high sign and the position of the single B roll among the first owner's $t$ rolls. The first owner uses $t-1$ A rolls and one B roll, the second uses $t$ D rolls, all with that same high sign. The total probability is $2t p^{2t}$. The only nonzero low digit is the sign in row B. This event contributes exactly $2t p^{2t} x_{ijt}$.

In every remaining high equality the signed counts at **each** index with $r\ge t$ are all zero by (2). If any earlier low digit of the difference is nonzero, it already decides the result, independently of the later parameters. Indeed the distribution of all row choices, high signs and earlier low digits does not involve those parameters.

Otherwise interchange rows B and C at **every** index with $r\ge t$, keeping each high sign and negating its low sign. The operation preserves the high equality because the signed counts of B and C were separately zero. It preserves the probability of every outcome because the two rows have the same mass per high sign and opposite low means. It reverses the entire remaining low difference. The corresponding contributions cancel, including when some of the rows occur many times.

This proves (1). The earlier contribution is a finite sum of products of probabilities affine in the earlier parameters. At the all-zero parameter choice each die is symmetric under negating the whole vector, so every margin is zero.

## Solving for the parameters

Given a desired array $w$, solve (1) successively for times $t=1,\ldots,m$ by subtracting $P_{ij,t}$ and dividing by $2t p^{2t}$. The constant divisor is nonzero. Each resulting $x_g$ is a rational-coefficient polynomial in $w$ vanishing at zero. Finitely many continuous functions are involved, so all parameters lie strictly between $-1$ and $1$ on some neighborhood of zero. For rational $w$ the face probabilities are rational.

For a schedule of signs choose a common positive rational margin on all wins, its negative on losses and zero on ties. Repeatedly halving the common margin until every computed parameter is admissible terminates by the preceding argument. To compute $P_{ij,t}$ one can simply evaluate the comparison with the previously chosen parameters and every parameter of time at least $t$ set to zero.

## Ordinary dice and strict majorities

Write the coordinates as successive digits in base $Q=4m^2+2$, with the first coordinate most significant. The digits may be signed. In the difference of two totals of at most $m$ rolls per side each digit has magnitude at most $2m^2$. The entire tail below a first nonzero digit has magnitude strictly less than one unit of that digit, by the geometric series. Thus this integer encoding preserves all comparisons and equalities. A common integer addition makes the labels positive. Clearing a common denominator realizes the laws by equally likely faces, with repetitions allowed.

Finally let $L$ exceed the reciprocal of the smallest nonzero absolute prescribed margin, or take $L=2$ if all margins are zero. Replace each integer face $z$ by $L$ equally likely faces

```math
 (mL+1)z+h,\qquad 0\le h\lt L.
```

Strict comparisons are unchanged. Conditional on equal old totals, the two extra sums are independent and identically distributed, so the margin is unchanged there too. The probability of an actual draw is at most $1/L$, by exposing every extra summand but one. Thus on every prescribed win the positive margin exceeds the draw probability. The identity

```math
 2\Pr(S_i(t)>S_j(t))=1+W_{ij}(t)-\Pr(S_i(t)=S_j(t))
```

gives a strict majority. All the dice still have a common finite number of equiprobable faces. This is an existence construction, with no small-face bound claimed.
