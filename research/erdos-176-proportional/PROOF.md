# A divergent exponential rate for the proportional discrepancy threshold

For $`0<c<1`$ let $`N(k,ck)`$ be the least length that forces, in every signing of the interval, a $`k`$-term arithmetic progression with absolute sum at least $`ck`$. All steps in this proof are positive. All logarithms are natural.

**Theorem.** For each fixed $`0<c<1`$,

```math
\liminf_{k\to\infty}\frac{\log N(k,ck)}{k}
\ge
\frac12\sup_{t\ge0}
\left(ct-\frac12\log(1+(1-c^2)\sinh^2 t)\right).
\tag{1}
```

In particular this lower bound is at least

```math
\frac14\log\frac1{1-c}+\frac14\log 2-o(1)
\qquad(c\uparrow 1).
\tag{2}
```

For (2) take $`t=\log(1/(1-c))`$. Then $`(1-c)t=o(1)`$ and $`(1-c^2)\sinh^2 t`$ tends to infinity. For example $`c=99/100`$ and $`t=\log 100`$ give $`N(k,0.99k)>(7/2)^k`$ for all sufficiently large $`k`$. This follows on raising the rate comparison to the power 200 after exponentiating, as checked by [the verifier](verify.py). The elementary local-lemma rate on the [problem page](https://www.erdosproblems.com/176) tends to $`\log 2`$. We give no upper bound in (1), and do not decide if the rate is infinite at a fixed interior threshold.

## Method

The outer signs and changes indexed by boxes and squared norms build on [OpenAI's van der Waerden construction](https://github.com/openai/math/tree/main/preprints/Quantitative-Superexponential-Bounds-for-van-der-Waerden-Numbers-September-23-2026), especially Sections 3–6. We use a short-return test related to [the Cohen construction](https://github.com/1337isnot1337/solved-conjectures/blob/3c3d871f990cfa93f375fec7f19d0cd84b02cb1a/research/erdos-187-cohen/PROOF.md). The idea of paying for a list of repeated keys by the reduction in the number of progressions comes from the [digit rank argument](https://github.com/rohanarun/van-der-waerden-refinement/blob/42f4c8a9b7b372f12b67318ef7300c34db6b8d55/digit-rank-proof.md) for the monochromatic problem.

We use a random real rotation. The rank here is an ordinary real matrix rank. A volume estimate replaces the digit count. We retain the full exponential moment at a fixed tilt. In particular the number of possible lists of repeated keys must be counted to within a factor $`\exp(o(k))`$. Paying an arbitrary exponential factor for subsets of positions would lose the rate in (1).

Fix a number $`b\in(0,c)`$, and choose $`t>0`$ and $`L>0`$ with

```math
2L \lt ct-\tfrac12\log(1+(1-b^2)\sinh^2 t).
\tag{3}
```

We construct a signing of $`[N]=\{1,\ldots,N\}`$ for $`N=\lfloor e^{Lk}\rfloor`$, for every sufficiently large $`k`$. We will let $`b`$ increase to $`c`$ only after taking the lower limit in $`k`$. Constants in asymptotic bounds may depend on these fixed choices.

## 1. Rotation, labels and keys

Use

```math
D=\lceil\log k\rceil,\quad H=\lfloor k^{1/3}\rfloor,\quad
M=H!,\quad U=k^6,\quad Q=\lceil256 N^{2/D}\rceil .
```

Thus $`\log Q=o(k)`$, $`D^2\log k=o(k)`$ and $`D\log M=o(k)`$. Take a uniform random $`\alpha\in[0,1)^D`$. Write $`\{\cdot\}`$ for coordinatewise reduction to this cube. Put $`y(n)=\{Mn\alpha\}`$. With probability tending to one the following two conditions hold.

1. For every $`1\le d\le N`$, the distance of $`Md\alpha`$ from $`\mathbb Z^D`$ in sup norm exceeds $`4/\sqrt Q`$.
2. Each coordinate of every $`y(n)`$ for $`1\le n\le N`$ is at distance at least $`N^{-2}`$ from both ends of $`[0,1]`$.

Indeed multiplication by any positive integer preserves uniform measure modulo one. The failure probabilities are at most $`N(8/\sqrt Q)^D\le 2^{-D}`$ and $`2D/N`$. We will impose one more high probability condition in Section 3.

The label $`W(n)`$ contains two entries per coordinate $`j`$.

- The first is $`\lfloor MU\{n\alpha_j\}\rfloor`$.
- The second is a refined interval index of $`y_j(n)`$. On each half of $`[0,1)`$ use distance from the adjacent endpoint, separate the endpoints and midpoint, and divide each dyadic band of distances $`[2^{-s-1},2^{-s})`$ into $`U`$ equal intervals. Stop below $`N^{-2}`$, keeping the leftover as a separate cell. Use fixed half-open boundary conventions.

On the allowed inputs, two values in a common refined interval differ by at most the smaller endpoint distance divided by $`U`$. Each coordinate has $`O(U\log N)`$ refined cells. Equal labels imply that the two vectors $`y`$ differ by less than $`1/U`$ in sup norm, also directly from the first entries. The **key** at $`n`$ is

```math
F(n)=\big(W(n),\lfloor Q|y(n)|^2\rfloor\big),
```

with Euclidean norm $`|\cdot|`$.

Write $`n_i=a+id`$ for a progression in $`[N]`$, $`0\le i<k`$. Call it short-return if a label occurs twice at distance at most $`H`$ in the index. Call the other progressions long-return, including those with no repeated label.

### Short returns

All the vectors $`y_i=y(n_i)`$ of a short-return progression lie on an affine path $`y_i=x+i w`$ in the cube, with no reductions needed. Indeed at an equal pair of gap $`h\le H`$, the first entries give

```math
|hMd\alpha_j-m_jM|<1/U
```

for integers $`m_j`$. Since $`h`$ divides $`M`$, take as $`w_j`$ the difference of $`Md\alpha_j`$ and $`m_jM/h`$. Then $`|w_j|<1/(hU)`$. If the lift starting at $`y_j(a)`$ crossed an integer, every representative would be within $`k|w_j|`$ of an endpoint. The refined labels at the equal pair would force $`h|w_j|\le k|w_j|/U`$, since the lift has range below $`1/2`$ and both representatives are on the same half. This precludes a crossing.

### Number of words

We use that $`s`$ affine functions in $`m`$ real variables have at most $`(C(s+1))^{O(m+1)}`$ sign patterns, including zero. For strict signs, adding a hyperplane increases the number of regions by at most the number of regions on it, giving the binomial sum through $`m`$. For zeros choose at most $`m`$ independent defining equations for the common flat and apply the strict bound there.

For any partition of a circle into $`B`$ intervals and points, the index words on $`\{u+i v\}`$, $`0\le u,v<1`$, number $`(kB)^{O(1)}`$ by using all $`O(k^2 B)`$ lifted boundaries. Consequently all label words together number

```math
\exp(O(D(\log M+\log k)))=\exp(o(k)).
\tag{4}
```

In the short-return case the norm entries are floors of one real quadratic in the index with values between zero and $`QD`$. The $`O(k(QD+1))`$ comparisons in three coefficients cost $`O(\log Q+\log k)`$ in logarithmic count. Thus even the full short-return key words number $`\exp(o(k))`$.

There is a better count for words with **any** repeated label through a prescribed label. For one uniform partition into $`B=MU`$ bins, if positions $`i,i+h`$ agree, then $`|hv-l|<1/B`$ for one of $`O(k)`$ integers $`l`$. Subtract the initial bin modulo $`B`$. The relative entries are floors of $`\{Bu\}+j B v`$ modulo $`B`$. On that interval for $`v`$ the expression for each $`j`$ has range of length at most $`1+2k/h`$. Hence only $`k^{O(1)}`$ relative words are possible even after summing over pairs and $`l`$. A prescribed bin at a given position recovers the absolute word. The refined entries already have polynomial alphabets. Thus at most $`\exp(O(D\log k))`$ such repeated-label words contain any specified label, allowing any position for it.


## 2. Balancing the outer signs

Fix any small constant $`\epsilon>0`$. For any rotation satisfying Section 1 one can choose signs $`\xi(W)`$ so that every long-return progression satisfies

```math
\left|\sum_{i=0}^{k-1}\xi(W(n_i))\right|\le\epsilon k.
\tag{5}
```

Choose independent fair signs. For a fixed word, write $`m_W`$ for label multiplicities. In the long-return case $`\sum m_W^2\le k\lceil k/H\rceil`$, and for a word without repeats the sum equals $`k`$. The probability of violating (5) is bounded by

```math
2\exp\left(-\frac{\epsilon^2 k^2}{2\sum m_W^2}\right).
```

This follows by multiplying the inequalities $`\cosh(u m_W)\le e^{u^2m_W^2/2}`$ and optimizing the exponential bound.

Use one bad event per long-return label word. Give it weight $`e^{-\epsilon^2 H/8}`$ if there is a repeat and $`e^{-\epsilon^2 k/8}`$ otherwise. Through any label, the sum of weights is at most

```math
\exp(O(D\log k)-\epsilon^2 H/8)
+\exp(o(k)-\epsilon^2 k/8)=o(1/k).
```

Join events sharing a label. Each event therefore has neighboring weight sum $`o(1)`$. The product of one minus each neighboring weight tends to one uniformly, and the displayed probability is little-oh of the event's weight. This proves (5) by the finite asymmetric Lovász local lemma, for instance [Lemma 4.1 in the September paper](https://github.com/openai/math/tree/main/preprints/Quantitative-Superexponential-Bounds-for-van-der-Waerden-Numbers-September-23-2026). Disjoint sets of labels use independent variables.

## 3. Two counts for repeated keys

For a path let

```math
x=y(a),\qquad v=\{Md\alpha\},\qquad
m_i=\lfloor x+i v\rfloor,\qquad y_i=x+i v-m_i .
```

Here the floors are coordinatewise. Form the set of candidate pairs

```math
\mathcal P=\{(i,j): 0\le i\lt j\lt k,\ W(n_i)=W(n_j),
\quad Q\,\big||y_j|^2-|y_i|^2\big|<1\}.
```

This contains every pair with equal keys. If any two labels agree, all equal-label pairs give the same rational vector

```math
z=\frac{m_j-m_i}{j-i}.
```

Indeed each is within $`1/U`$ of $`v`$ in sup norm and distinct fractions with denominators at most $`k`$ differ by at least $`1/k^2`$ in a differing coordinate. Set

```math
w=v-z,\qquad c_i=i z-m_i,\qquad y_i=x+c_i+i w.
```

At equal labels we have $`c_i=c_j`$. Thus all visits to one label lie on a line and any two have Euclidean separation greater than $`4/\sqrt Q`$ by Section 1. On a line parametrized by distance from the foot of the perpendicular from zero, squared norm is a constant plus the square of that parameter. A squared-norm interval of length $`2/Q`$ meets either half-line in length at most $`\sqrt{2/Q}`$. So $`\mathcal P`$ is a matching, and **each key occurs at most twice**.

Let $`r`$ be the dimension of the span over $`\mathbb R`$ of the $`c_i`$ from the first endpoints of pairs in $`\mathcal P`$. Take $`r=0`$ for the empty set. We prove the following for a suitable choice of the rotation.

- The number of progressions of rank $`r`$ is at most $`N^2 Q^{-r}\exp(o(k))`$.
- The number of possible lists of repeated keys of rank-$`r`$ progressions is at most $`Q^r\exp(o(k))`$. A list includes each repeated key once, in first-occurrence order.

The errors are uniform in $`0\le r\le D`$. The first assertion is a count for one chosen rotation. The second is valid even over all rotations satisfying Section 1.

### Discrete data

The joint choices of the label word, the array $`(m_i)`$ and $`\mathcal P`$ number $`\exp(o(k))`$. Indeed (4) covers the labels. The array costs $`O(D\log k)`$ in logarithm by the two-variable floor count per coordinate. Given these, testing the norm differences against $`\pm1/Q`$ uses $`O(k^2)`$ affine comparisons in the entries of $`x,v`$ and the two extra scalars $`x\cdot v, |v|^2`$. Use the sign-pattern bound from Section 1. For nonempty $`\mathcal P`$ these data fix $`z`$, all $`c_i`$ and $`r`$. They have a common denominator $`h\le k`$ in the sense that $`h z`$ and all $`h c_i`$ are integral.

### Counting progressions

At each candidate pair $`(i,j)`$,

```math
\left|2x\cdot w+2c_i\cdot w+(i+j)|w|^2\right|<1/Q .
\tag{6}
```

This follows by dividing the squared-norm difference by $`j-i`$. Specify the two scalars $`x\cdot w`$ and $`|w|^2`$ to mesh $`1/(kQ)`$. Their ranges are bounded by $`O(D)`$, so this uses $`\exp(o(k))`$ choices. For a basis of $`r`$ of the rows $`c_i`$, each scalar $`c_i\cdot w`$ must lie in a specified interval of length $`O(1/Q)`$.

For any fixed $`a,d`$, $`v`$ is uniform in the cube. For fixed data and scalar bins, these $`r`$ slabs on $`w=v-z`$ have joint probability at most $`(Ck/Q)^r`$. Indeed choose $`r`$ columns with a nonzero minor. Its absolute determinant is at least $`h^{-r}`$. Hold the other coordinates fixed and use the linear change of variables on the chosen coordinates. This only bounds the probability of the necessary slab conditions. We do not condition $`v`$ on the discrete data or assume it independent of $`x`$.

Summing the bounds and allowing the empty case gives expected count at most $`N^2Q^{-r}\exp(o(k))`$ for progressions satisfying the conditions used above. More precisely one may count zero for all rotations failing Section 1. Markov's inequality with multiplier $`k^2`$ for each rank gives the first assertion simultaneously with Section 1. Fix such a rotation and choose the outer signs by Section 2.

### Counting lists

Again fix the discrete data and scalar bins for nonempty $`\mathcal P`$. Also specify $`|x|^2`$ to mesh $`1/Q`$, another $`\exp(o(k))`$ possibilities. For each of the $`r`$ basis rows specify $`c_i\cdot x`$ to mesh $`1/Q`$. The entries of $`c_i`$ have size at most $`2k`$. Thus the extra count for these rows is at most $`(Ck D Q)^r=Q^r\exp(o(k))`$.

Every other candidate row is a linear combination of these basis rows with coefficients bounded by $`k^{O(D)}`$. To see this, use the same minor, multiply all rows by $`h`$ and apply Cramer's rule. The denominator is a nonzero integer and the numerators are bounded by $`r!(2k^2)^r`$. If $`r=0`$ the rows are zero. Hence $`Q c_i\cdot x`$ at either endpoint is known up to $`k^{O(D)}`$. By (6), $`Q c_i\cdot w`$ at both endpoints is known up to an absolute constant.

Consequently the expression

```math
Q|y_i|^2
=Q(|x|^2+2i x\cdot w+i^2|w|^2
   +2c_i\cdot x+2i c_i\cdot w+|c_i|^2)
```

at each candidate endpoint has only $`k^{O(D)}`$ possible integer boundaries to test. These tests are affine in $`2D+3`$ variables, taking $`x,w`$ and the three scalars as separate variables. The joint sign-pattern count uses logarithmic cost $`O(D^2\log k)=o(k)`$. The floors determine exactly which candidate pairs have equal keys and give those keys since the labels are known. This proves the list assertion, including the empty list.


## 4. Random changes

Independently for each key $`F`$ choose $`Z_F\in\{-1,1\}`$ with mean $`b`$. Write $`\sigma_F`$ for the outer sign of the label in $`F`$. The final color at $`n`$ is $`X_{F(n)}`$, where $`X_F=\sigma_F Z_F`$.

On each short-return word the expected sum is between $`-bk`$ and $`bk`$. Since multiplicities are at most two, the sum of their squares is at most $`2k`$. For a sign $`X`$ the log moment function $`\log\mathbb E e^{u X}`$ has second derivative at most one, being a variance under exponential tilting. Thus its centered log moment is at most $`u^2/2`$. Multiplication for distinct keys and optimization bound the probability of absolute sum at least $`ck`$ by $`2e^{-(c-b)^2 k/4}`$. The number of short-return key words is $`\exp(o(k))`$, so with probability tending to one all are safe.

For the long-return paths take either $`s=1`$ or $`s=-1`$. Define

```math
\psi_s(\sigma)=\log(\cosh t+s b\sigma\sinh t),\qquad
Y_F=s t X_F-\psi_s(\sigma_F).
```

For every fixed set of distinct keys the expectation of $`\exp(\sum_F Y_F)`$ is one. For each progression let $`A`$ be its set of distinct keys and $`B`$ the subset of keys occurring twice. By Section 3 and Markov's inequality, with probability tending to one the following hold simultaneously for both signs, all ranks and every long-return progression, for any fixed $`\gamma>0`$.

```math
\begin{aligned}
\sum_{F\in A}Y_F &\le 2\log N-r\log Q+\gamma k,
\\ \sum_{F\in B}Y_F &\le r\log Q+\gamma k.
\end{aligned}
```

Indeed, for the first bound union over the progressions of each rank. For the second union only over the lists of repeated keys of that rank. Each failure bound after its union is $`\exp(-\gamma k+o(k))`$. Neither independence between the two bounds nor any unconditional independence of the repeated positions is used.

Add the two inequalities. Every position is now counted with its correct multiplicity. By (5) and the identity

```math
\frac{\psi_s(1)+\psi_s(-1)}2
=\frac12\log(1+(1-b^2)\sinh^2 t)
```

we obtain

```math
\frac{s t}k\sum_{i=0}^{k-1} X_{F(n_i)}
\le 2L+2\gamma+\tfrac12\log(1+(1-b^2)\sinh^2 t)+\epsilon t.
```

Here $`|\psi_s(\pm1)|\le t`$. Choose $`\epsilon,\gamma>0`$ sufficiently small in terms of (3). The right side is strictly below $`ct`$. Both signs of the test hold simultaneously with the short-return condition for some assignment, proving $`N(k,ck)>N`$. Let $`b\uparrow c`$ and use all fixed $`t>0`$ to conclude (1).
