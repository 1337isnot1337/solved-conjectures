# A finite comparison at the two intermediate widths

This note describes a reproducible check for the local step of [quantum Laurent positivity](https://github.com/1337isnot1337/solved-conjectures/issues/3042). It assumes the transport, character, duality and numerical hard Lefschetz inputs listed in the [earlier estimate](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/quantum-laurent-positivity/small-hooks.md). The exact coefficient calculation used in the remaining cases needs only the algebraic [two-alphabet formula and its proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/quantum-laurent-positivity/shuffle.md).

## Reduction to a finite list

The objective here is nonnegativity of all coefficients through total frozen degree 100 for compatibility integers 1 and 6, including their common positive scalings. In the [sorting argument](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/quantum-laurent-positivity/six.md) it suffices that a new single letter at width two costs total degree at least 46, and one at width three costs at least 55. Two such letters are needed for the exceptional crossing, and $`46+55=101`$.

Write $`2A,3B`$ for the multiplicities of $`[2]_v,[3]_v`$, $`k`$ for the positive number of arrows per pair and $`p`$ for the intermediate width. The local condition is
```math
 (v^2-1+v^{-2})W\in\mathbb N[v^{\pm1}]
```
for output $`W`$. By the previous results only two sign twists with $`A,B\ge2`$ need checking. The degree bounds at the two crossings are
```math
 \begin{array}{c|c|c|c}
 p &\text{necessary condition}&\text{cost at least}&\text{check when}\\
 2 & 3\nmid A & 2A+9B & 2A+9B\lt46\\
 3 & 2\nmid B & 8A+3B & 8A+3B\lt55 .
 \end{array}
```
Indeed at width two the first input has width one and multiplicity $`2A`$, while the second is a group of cost at least three repeated $`3B`$ times. At width three the order reverses and the group costs at least four. If the necessary condition fails one can use width six directly.

In [the case check](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/quantum-laurent-positivity/hundred.py), `cases` enumerates just the displayed list and `threshold` takes the first integer for which inequality (4) of the [hook extension](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/quantum-laurent-positivity/hook-extension.md) applies. That inequality covers all larger $`k`$. Below the cutoff, `reflection` decreases one count whenever possible. On reaching a count at most one the earlier boundary cases or the zero rule apply.

For the reduced pair, `needed` computes which $`k`$ still require an exact check. It uses the cutoff at that pair, the [hook-length estimate](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/quantum-laurent-positivity/hooks.md) and the extension. The loss and split lengths are computed for every allowed five-tuple of selected counts. When $`C\ge1`$ the free estimate covers through $`C`$. The program then bounds $`\gamma_{\delta+t}`$ from below by (2) of the extension through a cutoff between $`C`$ and $`n`$. Specifically, take the larger of $`C+60`$ and the first index $`j`$ with $`V_j\ge2U_n`$, then cap the result at $`n`$. The series $`V`$ is nondecreasing by the spare unit hook. If the precomputed list through $`3KAB`$ never reaches this threshold the code uses $`n`$. It takes the running maximum and holds the bound fixed from the endpoint to $`n`$. This is valid by monotonicity. The choice of cutoff changes only how many cases are left for the exact calculation. For (3) of the extension, at $`t=n`$ the code uses the value at $`n`$ or $`n-1`$ by the parity of $`D`$. No insufficient bound is counted as a success.

## Exact calculation

The [coefficient code](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/quantum-laurent-positivity/hn.py) uses $`Q=v^{-2}`$, $`z=Q^p`$, $`a=2A,b=3B`$ and $`D=kab-a-b+1`$. Shift the alphabets to $`(1,Q)`$ and $`(1,Q,Q^2)`$. Use the series $`R,S,H`$ of the algebraic formula before removing translation, evaluated in these alphabets after both sign twists. Thus
```math
 R_{i,j}=e_i\left(\frac{1+Q}{1-z}\right)
          e_j\left(\frac{1+Q+Q^2}{1-z}\right).
```
The fractions denote lists of letters, one copy of each numerator letter times $`z^\ell`$ for every $`\ell\ge0`$. This follows from the exterior powers on the polynomial ring of each vertex. The routine `color` uses $`e_i(1,z,z^2,\ldots)=z^{\binom i2}/(z)_i`$ on each letter separately.

For $`(x,y)`$ along the target ray, `semistable` computes
```math
 S_{x,y}=\sum (-1)^{s-1} z^{k\sum_{i\lt j}a_i b_j}
                     \prod_{i=1}^s R_{a_i,b_i}.                      \tag{1}
```
The sum ranges over ordered lists of nonzero nonnegative pairs with total $`(x,y)`$, every nonempty proper prefix having strictly larger slope than the total. Here slope is first coordinate divided by the sum of coordinates.

For a proof expand each $`R`$ by (4) of the algebraic formula. The shifts within and between blocks combine to the displayed shift on the refined list. Among the internal boundaries of the refined list, cuts are compulsory at any nondecrease of consecutive slopes. They are permitted only at prefixes of strictly larger slope than the total. Every admissible optional cut cancels by toggling it. If the refined list of length at least two admits any grouping, its first slope must be strictly above the total, since the first group is strictly decreasing and its average is at least the total. At the end of the initial run of equal or increasing slopes the prefix is therefore still above the total. The run must end before the list ends and this descent gives an optional cut. Hence only the one-term list survives, proving (1).

The code sums (1) over the grid of permitted prefixes. An edge from $`(i,j)`$ adding $`(l,m)`$ contributes $`-z^{kim}R_{l,m}`$, with starting value $`-1`$. The degree cost of an edge is its lowest exponent. The forward minimum `lo` and backward maximum `hi` discard terms whose total degree would exceed the final truncation even with the cheapest continuation. At each node the stored series starts at its forward minimum.

To remove the equal-slope products, write $`(a,b)=n(u,v_0)`$ with $`\gcd(u,v_0)=1`$, $`c=kuv_0`$, and abbreviate $`S_{mu,mv_0},H_{mu,mv_0}`$ by $`S_m,H_m`$. With $`S_0=1`$ one has
```math
 L_m=mS_m-\sum_{j=1}^{m-1}z^{cj(m-j)}L_j S_{m-j},
```
```math
 L_m=\sum_{j\mid m} j(-1)^{(m/j-1)(cj^2+(u+v_0)j)}
             z^{cm(m-j)/2} H_j(Q^{m/j}).
```
Indeed, multiply $`S_m`$ by $`z^{-c\binom m2}`$ and use the exponential cycle formula of (3) of the algebraic proof. The factor for a cycle of length $`m/j`$ on blocks of size $`j`$ has the indicated sign, exponent $`-c(m/j)\binom j2`$ and Adams substitution. The logarithmic derivative with respect to the ray variable, multiplied by that variable, gives the factor $`j`$. Undoing the rescaling gives the second identity for its coefficients. Multiplying by the original series gives the first. Thus only division of $`mH_m`$ by $`m`$ is required, and the program checks each divisibility.

After removing the mean, the local test is nonnegativity of
```math
 (1-Q+Q^2)(1-z)H_n .
```
The monomial removed from the original test is $`v^{pD+a+2b+2}`$, by the normalization of the two alphabets and the grading shift. By duality and inversion symmetry the coefficients are symmetric around $`(pD+a+2b+2)/2`$. The calculation includes every coefficient through the floor of that number.

## Exact integer packing

Let $`h`$ be the truncation degree and take a power of two $`B_*`$ strictly greater than
```math
 n\,2^a3^b\binom{h+a+b}{a+b}.
```
All coefficients of $`mH_m`$ through degree $`h`$, for $`1\le m\le n`$, are smaller than $`B_*`$. Indeed the positive graded decompositions (3) and (4) give $`H_m\le S_m\le R_{mu,mv_0}`$ coefficientwise, and the polynomial ring with colors through degree $`h`$ has dimension bounded by the displayed quantity without $`n`$. The same bound works for the raw series at all prefix increments.

The substitution $`Q=B_*`$ modulo $`B_*^{h+1}`$ is a ring map from the truncated series ring. The signed recurrences use addition, multiplication and nonnegative shifts only, until decoding the nonnegative coefficients of $`mH_m`$. The same argument applies at each shorter truncation after removing a common monomial by the degree costs. Thus no digit assumption is required on intermediate signed expressions. Assertions check divisibility and nonnegativity of the final translated character before applying the three-term test.
