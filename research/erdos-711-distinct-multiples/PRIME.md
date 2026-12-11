# Sums forced by a small union of prime rows

**Research note for [Erdős 711(i)](https://www.erdosproblems.com/711), 11 December 2026.** A set carrying almost the full exponent of the incidences in a near-extremal example must have a large sumset. This necessary condition leaves the worst-case matching exponent open. Author's check only, with no independent review or Lean verification.

## Result

Take $`s`$ distinct primes $`p\in(Q,2Q]`$, where $`Q\ge 7`$. In a common integer interval of diameter less than $`Q^2`$, choose one row

```math
 R_p=\{b_p+jp:0\le j\lt L\}
```

for each prime, with arbitrary integer starts. Write $`U=\bigcup_p R_p`$ and $`m=|U|`$. Suppose $`m\le s`$, as would hold in a failure of Hall's condition on these rows. For $`A\subseteq U`$ define its share of the incidences by

```math
 \rho=\frac{1}{sL}\sum_p |A\cap R_p|.
```

**Theorem.** If $`L\ge 28`$ and $`\rho s L\ge 28m`$, then for any integers $`a,b`$ with $`a\ne 0`$ and $`b`$ coprime to every selected prime,

```math
 |aA+bA|
 \ \ge\ mL\left(\frac{\rho^2sL^3}{3136m^2}\right)^8
 \ \ge\ sL\left(\frac{\rho^2L^3}{3136s}\right)^8.
 \tag{1}
```

Here $`aA+bA=\{ay+bz:y,z\in A\}`$. In particular, if $`s\to\infty`$, $`L=s^{1/3+o(1)}`$ and $`\rho=s^{-o(1)}`$, then for **every fixed** pair of nonzero integers $`a,b`$,

```math
 |aA+bA|\ge s^{4/3-o(1)}.
```

Indeed $`Q\to\infty`$, so the coprimality condition eventually holds. When $`Q=s^{1+o(1)}`$ and the interval has length $`O(QL)`$, the exponent matches the upper bound from its length. The difference set has a direct lower bound by counting nonzero differences within single rows. The statement for $`A+A`$ needs more than that count.

For example, suppose a sequence of such obstructions has $`\rho=s^{-o(1)}`$ and $`|A+A|\le s^{4/3-\delta}`$ for fixed $`0<\delta\le 1/3`$. Then $`L\le s^{1/3-\delta/25+o(1)}`$. This follows from the last bound of (1), which is a constant times $`\rho^{16} L^{25}/s^7`$. If either size hypothesis on $`L`$ fails then $`L=s^{o(1)}`$ already.

## What is used from earlier work

The problem concerns the **maximum** over starts in [Erdős (1992), equation (5)](https://hrj.episciences.org/125/pdf#page=3). The [transfer result](transfer.md) explains why prime rows matter. [Chen and Korsky, Lemma 2.1](https://arxiv.org/pdf/2607.26450v2) count paths that start with a prime row, pass through a common point of two rows and end at another point of the second row. [Shin, prime-row deletion lemma, especially the projection estimate](https://github.com/La5u/erdos-711/blob/2fb09395ff8c05374229210a0979ffa41f727a47/paper/erdos711.tex#L180-L220) bounds the number in a residue class with a sum-difference exponent below two. Both ideas are used here.

We keep a separate list of permitted **integer outputs** for each first prime. We extend the path in the first row too. For each second-row step, the extra endpoint has distinct outputs in one residue class. This allows a bound in terms of the number of permitted integers, even when the lists and linear forms vary with the prime. We use just the four projections of [Katz and Tao, Theorem 1.1, inequality (6)](https://arxiv.org/pdf/math/9906097v3#page=1), so all the positions and constants below are explicit.

## A bound for lists

Use ordered distinct primes $`p,q`$ and points

```math
 x\in R_p\cap R_q,\qquad
 y\in R_p\setminus\{x\},\qquad z\in R_q\setminus\{x\}.
```

Require $`y-x\in 7p\mathbb Z`$ and $`z-x\in 7q\mathbb Z`$. For each $`p`$, allow a finite list $`H_p\subset\mathbb Z`$ and an output

```math
 w=a_p y+d_p z+e_p x+f_p,\qquad
 a_p\ne 0,\quad p\nmid d_p,
```

with integer coefficients. Write $`W`$ for the number of tuples $`(p,q,x,y,z)`$ satisfying $`w\in H_p`$. There is no restriction to $`A`$ in this upper bound. Then

```math
 W\le \left(\sum_p|H_p|\right)^{1/8}
         \big(4L(sm+m^2)\big)^{7/8}.
 \tag{2}
```

To see this, put $`t=(z-x)/7`$. For fixed $`p`$, the nonzero integer $`t`$ determines $`q`$, since $`q\mid t`$ and $`|t|<Q^2`$. It also determines $`x`$, since two common points of $`R_p,R_q`$ would differ by a nonzero multiple of $`pq`$. Finally $`z=x+7t`$. For $`c\bmod p`$ let $`N_{p,c}`$ count these distinct steps $`t\equiv c\pmod p`$ before choosing $`y`$ or imposing the output list.

Write $`m_p(r)=|\{u\in U:u\equiv r\pmod p\}|`$ and

```math
 M_{p,c}=\max_{j\in\{1,4,5,7\}} m_p(b_p+jc).
```

For the given $`p,c`$, take the graph of pairs $`(u,v)=(x+t,x+7t)`$ arising from the steps. The four projections $`u,v,u+v,u+2v`$ have at most $`M_{p,c}`$ values each. Indeed $`u+v=2(x+4t)`$ and $`u+2v=3(x+5t)`$, and all four intermediate points belong to the second row, even for negative $`t`$. The differences $`u-v=-6t`$ are distinct. Katz and Tao's inequality gives

```math
 N_{p,c}\le M_{p,c}^{7/4}.
 \tag{3}
```

The coefficient of $`c`$ in $`w\bmod p`$ is $`7d_p`$, a unit. Thus the residues

```math
 r_{p,c}=(a_p+d_p+e_p)b_p+7d_pc+f_p\bmod p
```

run once through the classes as $`c`$ varies. Let $`h_{p,c}`$ be the smaller of $`L`$ and the number of members of $`H_p`$ in this class. For a fixed step the outputs as $`y`$ varies are distinct since $`a_p\ne 0`$. Consequently at most $`h_{p,c}`$ choices survive.

For each of the four positions $`j`$, the residues $`b_p+jc`$ also run through all classes. Every nonzero difference in $`U`$ is divisible by at most one of our primes. Counting the diagonal separately gives

```math
 \sum_{p,c} M_{p,c}^2
 \le 4\sum_{p,r}m_p(r)^2
 \le 4(sm+m(m-1)).
```

Since $`\sum_{p,c}h_{p,c}\le\sum_p|H_p|`$ and $`h_{p,c}\le L`$, (2) follows from Hölder's inequality,

```math
 \begin{aligned}
 W&\le\sum_{p,c}h_{p,c} M_{p,c}^{7/4}
 \\ &\le\left(\sum_{p,c}h_{p,c}\right)^{1/8}
      \left(\sum_{p,c}h_{p,c}M_{p,c}^2\right)^{7/8}.
 \end{aligned}
```

## Lower count and proof of (1)

For $`x\in R_p`$ let $`k_p(x)`$ be the number of $`y\in A\cap R_p`$ other than $`x`$ with $`y-x\in 7p\mathbb Z`$. Set it to zero off the row. Write $`k(x)=\sum_p k_p(x)`$ and $`D=\sum_{x\in U}k(x)`$. Each incidence at $`y\in A`$ has at least $`\lfloor L/7\rfloor-1\ge L/14`$ choices of $`x`$. Thus

```math
 D\ge \rho sL^2/14\ge 2mL.
```

Use the same list $`H_p=aA+bA`$ for every $`p`$, with output $`ay+bz`$. Every tuple with $`y,z\in A`$ qualifies. Subtracting pairs on the same row and applying Cauchy–Schwarz yields

```math
 W\ge\sum_x k(x)^2-\sum_{x,p} k_p(x)^2
 \ge D^2/m-LD
 \ge \rho^2s^2L^4/(392m).
```

Since $`sm+m^2\le 2sm`$, dividing (2) by $`smL`$ now gives

```math
 \frac{\rho^2sL^3}{392m^2}
 \le 8^{7/8}\left(\frac{|aA+bA|}{mL}\right)^{1/8}.
```

Bounding $`8^{7/8}`$ by eight proves the first inequality in (1). Its right side decreases as $`m`$ increases to $`s`$, giving the second one.

## Checks and remaining question

The [integer check](check_prime.py) enumerates paths in small examples. It compares direct enumeration with the count by residues, verifies the four projections and both Hölder inputs, and checks the lower count before its last size simplification. Running `python3 check_prime.py` on 80 families tested 52,516 paths, 320 choices of output lists and 16,485 occupied classes, including 1,609 classes with multiple steps. These checks of the counting argument use $`m>s`$. They do not exhibit a near-extremal Hall obstruction.

The [open step](https://github.com/1337isnot1337/solved-conjectures/issues/1367) is to handle arbitrary choices of residues even when all the sumsets in (1) are large. Nothing here rules out that possibility.
