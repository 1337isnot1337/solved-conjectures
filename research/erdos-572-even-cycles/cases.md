# Five cases for the common final run

This note replaces the [theorem on maximal point digits](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-572-even-cycles/maximal.md) in the proof that every first-coordinate lift over a proper extension of characteristic $`p\ge5`$ [contains a simple eight-cycle](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-572-even-cycles/parameters.md). With it, that proof no longer uses the degree bound for planar functions or any ternary calculation.

Assume there is no simple eight-cycle. Put $`d=(p-1)/2`$, $`L=(q-1)/2`$. As in the [one-position reduction](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-572-even-cycles/overlap.md), rotate by an output Frobenius so that the largest ordinary point exponent $`N`$ has top digit greater than $`d`$, and let $`D`$ be the largest ordinary exponent of its coefficient. The [direction argument](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-572-even-cycles/dual.md) gives $`L\lt D\lt q-1`$.

The common final run consists of the $`s\ge1`$ highest positions, up to but excluding the first at which either exponent has digit below $`d`$. Put $`P=p^s`$, $`Q=q/P`$, $`f=(P-1)/2`$, $`e=(Q-1)/2`$, $`\varepsilon=(-1)^f`$ and

```math
N=nQ+N_0,\qquad D=BQ+D_0,\qquad 0\le N_0,D_0\lt Q .
```

All digits of $`n`$ and $`B`$ are at least $`d`$. We have $`n\gt f`$ because the top digit of $`N`$ exceeds $`d`$. If $`N_0\gt e`$ then the top digit of $`N_0`$ is at least $`d`$, so that of $`D_0`$ is below $`d`$, by the end of the run. The same holds with the exponents exchanged. Thus at most one of $`N_0,D_0`$ exceeds $`e`$, and one of the following applies.

1. $`n=P-1`$ and $`N_0\le e`$, with $`B\lt P-1`$ or $`D_0\le e`$.
2. $`B=P-1`$ and $`D_0\le e`$, with $`n\lt P-1`$.
3. $`n=P-1`$ and $`N_0\gt e`$.
4. $`B=P-1`$ and $`D_0\gt e`$.
5. $`n\lt P-1`$ and $`B\lt P-1`$.

Case 5 is excluded by the one-position reduction and the [elimination of its two parameters](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-572-even-cycles/parameters.md). Those arguments assume only $`n,B\lt P-1`$ and the choices above. We exclude the other four.

## 1. Both remainders small

In cases 1 and 2 use the odd coincidence identity (3) of the one-position reduction with $`K=(P-1)Q=q-Q`$, so $`K/2=fQ`$. Its condition (2) reads

```math
2(n-P+1)Q+2N_0\le Q-1,\qquad 2(B-P+1)Q+2D_0\le Q-1,
```

and holds here. The two coincident indices add to a multiple of $`Q`$. Their low blocks are digitwise at most that of an exponent whose remainder is at most $`e`$, so these blocks add to at most $`2e\lt Q`$ and both vanish. Hence the indices are $`iQ`$ and $`(P-1-i)Q`$. The integer $`Q`$ is odd, so $`iQ`$ is odd exactly when $`i`$ is.

In case 1 the point weights are one. The left side of the identity is

```math
\sum_{i\ \mathrm{odd}}\binom Bi\binom B{P-1-i}
=\tfrac12\left(\binom{2B}{P-1}-\varepsilon\binom Bf\right)
```

and the right side is $`\varepsilon\binom Bf\ne0`$. If $`B\gt f`$ then $`2B=P+x`$ with $`0\le x\lt P-1`$, so $`\binom{2B}{P-1}=0`$ and $`3=0`$ in the field. If $`B=f`$ then $`1-\varepsilon=2\varepsilon`$. Both are impossible for $`p\ge5`$.

In case 2 the direction weights are one and the left side is $`-\tfrac12\varepsilon\binom nf\ne0`$ in the same way, because $`n\gt f`$. The right side has the factor $`\binom n{P-1}=0`$. This is a contradiction.

## 2. The point exponent maximal on the run

In case 3 the top digit of $`D_0`$ is below $`d`$. Therefore $`B\gt f`$, since $`D\gt L`$. The final run of $`D`$ is the common run, and $`N`$ is maximal there. The run of digits of $`N`$ at least $`d`$ continues into $`N_0`$. Write its further digits as $`d+a_i`$. Some $`a_i`$ is positive because $`N_0\gt e`$.

If $`0\lt a_i\lt d`$ for some $`i`$, the [comparison for a covered direction run](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-572-even-cycles/covered.md) applies as written. That is the only use it makes of the earlier theorem.

Otherwise every $`a_i`$ is zero or $`d`$, and at least one is $`d`$. Take the least totals $`K_i=2a_i`$ in Section 1 of that comparison. Then $`K\gt0`$ and its identity (1) holds, since the derivation uses only $`K\gt0`$, $`Q\ge5`$ and the separation of the blocks. A position with $`a_i=0`$ contributes the factor one everywhere. At a position with $`a_i=d`$ all weights are one, and the three local sums are

```math
\sum_i(-1)^i\binom di=0,\qquad
\sum_i\binom di\binom d{2d-i}=1,\qquad
\binom d{2d}=0 .
```

Hence $`w_0=G=1`$, $`V=0`$ and $`\binom eK=0`$. The identity becomes $`0=-2\beta(1+2[h\ \mathrm{even}])`$ with $`\beta\ne0`$, impossible for $`p\ge5`$.

## 3. The direction exponent maximal on the run

In case 4 the top digit of $`N_0`$ is below $`d`$. Use the notation of the [reverse comparison](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-572-even-cycles/reverse.md), Sections 2–4. Write the digits of $`n`$ as $`d+a_i`$. The retained part of $`D_0`$ has digits between $`d`$ and $`2d`$, at least one of them greater than $`d`$. Call its value $`R`$, to avoid a conflict with $`B`$ here. For digits $`b_i`$ with $`\max(0,R_i-d)\le b_i\le\min(R_i,d)`$ and $`b=\sum b_ip^i`$ put

```math
T=(-1)^b\binom Rb\ne0,\qquad g_0=\binom R{2b}.
```

### Some point digit is not maximal

Let $`n\lt P-1`$. Sections 5–7 of the reverse comparison apply after one change. Its equation (7) needs a choice of totals whose weights vanish at both endpoints. Raising the total from $`2a_i`$ to $`2d`$ at any position with $`a_i\lt d`$ gives this, including a position with $`a_i=0`$. Such a position exists. Equation (7) then gives $`2a_i\le d`$ throughout. Some $`a_i`$ is positive as $`n\gt f`$, and the rest of those sections uses nothing more about the digits.

### All point digits are maximal

Let $`n=P-1`$. The point totals are forced to be $`K=P-1`$ and every weight $`w_j`$ is one. Their sum is $`P=0`$, so equation (3) of the reverse comparison holds. We evaluate it. There $`\rho_j=(-1)^j\binom fj`$, so $`\rho_K=0`$ and $`\sum_{0\lt j\lt K}\rho_j=(1-1)^f-1=-1`$. Equation (4) there with $`A=0`$, $`X=P-1`$ gives $`\sum_jF_{j,K-j}=-2\varepsilon`$. There are $`P-2=-2`$ interior indices. Dividing by two we obtain

```math
T^2-\varepsilon T+4g_0=0
\tag{1}
```

for every permitted choice of the $`b_i`$.

Suppose first that every retained digit of $`R`$ is $`d`$ or $`2d`$. The least choice $`b_i=R_i-d`$ gives $`T=g_0=1`$, and (1) reads $`5=\varepsilon`$. This is impossible for $`p\ge5`$.

Now let $`R_i=2d-k`$ with $`1\le k\lt d`$ at some position $`i`$. Choosing $`b_i=d`$ makes $`g_0=0`$, so $`T=\varepsilon`$ for every choice at the other positions. At another retained position with $`R_j\lt2d`$ there would be two consecutive choices $`b_j,b_j+1`$, and $`T`$ would change by the factor $`-(R_j-b_j)/(b_j+1)\ne1`$. So every other retained digit is $`2d`$, contributing the factor one to $`T`$ and $`g_0`$. If $`k\ge3`$ then $`b_i=d-1`$ is also permitted and still gives $`g_0=0`$, contradicting the same ratio. In the remaining cases $`b_i=d`$ gives

```math
T=(-1)^d\binom{2d-1}d=\tfrac12\quad(k=1),\qquad
T=(-1)^d\binom{2d-2}d=\tfrac38\quad(k=2).
```

The first is not $`\pm1`$. In the second $`d\ge3`$, and $`3/8=\pm1`$ only for $`p=11`$, where $`\varepsilon=T=-1`$. There $`b_i=4`$ is permitted, with $`T=\binom84=4`$ and $`g_0=1`$. The left side of (1) is $`16+4+4=2`$ in $`\mathbb F_{11}`$, a contradiction.

This excludes all five cases.

## 4. Corroboration

The [direct comparison](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-572-even-cycles/cases_check.py) evaluates the original moments at the totals used here, for $`q=5^2,7^2,11^2,13^2,17^2,5^3`$. Run `python3 cases_check.py` with numpy installed, beside `leading_pairs_check.py`. Both sides of the identity in Section 1 agree with the stated values in 1,431 cases. The moment in Section 2 equals $`-2\beta(1+2[h\ \mathrm{even}])`$ in all 38 cases without a middle digit. In Section 3 it equals $`2(T^2-\varepsilon T+4g_0)`$ for all 104 choices with maximal point digits. The proof does not use this calculation.
