# Triangular growth factors for geometric subset sums in a prime field

Let $`x\in\mathbb F_p^\times`$ have multiplicative order $`r`$. Write $`S_m=\{\sum_{i=0}^{m-1}\epsilon_i x^i:\epsilon_i\in\{0,1\}\}`$, $`s_m=|S_m|`$, and $`S_0=\{0\}`$. All logarithms below are natural. We consider growth from one width to a fixed multiple of that width and multiply the resulting factors over successive scales.

## Counting lines between two sets of binary sums

Suppose $`m\ge1`$, $`1\le h\le r`$ and $`h s_m^2\le p^2`$. An absolute constant $`c>0`$ gives
```math
                 s_{2m+h-1}\ge c\sqrt h\,s_m .                         \tag{1}
```
Take $`A=S_m`$, $`B=S_{2m+h-1}`$ and the $`h|A|`$ distinct lines $`v=x^i u+b`$ with $`m\le i<m+h`$ and $`b\in A`$. For each $`u\in A`$ the output lies in $`B`$. The intercept uses sites below $`m`$, and the shifted word uses sites from $`i`$ through $`i+m-1`$. Thus these lines have exactly $`h|A|^2`$ incidences with $`A\times B`$.

Write $`a=|A|`$, $`b'=|B|`$ and $`L=ha`$. If $`a(b')^2>L^3`$ then $`b'>h^{3/2}a`$. Otherwise the Cartesian incidence theorem bounds the count by $`C(a^{3/4}(b')^{1/2}L^{3/4}+L)`$. Its characteristic hypothesis holds because $`aL=ha^2\le p^2`$. For $`a\ge 2C`$ absorb the last term and rearrange to get (1). For bounded $`a`$, the set $`B`$ contains all the $`h`$ slopes by taking $`u=1`$ and intercept zero, which gives (1) upon reducing the absolute constant. [Stevens and de Zeeuw, Theorem 4](https://doi.org/10.1112/blms.12077)

For every prime and every $`3\le n\le\min(r,\lceil\log_2p\rceil)`$ this gives
```math
       \log s_n\ge \frac{(\log n)^2}{4\log 2}
                       -O\bigl(\log n\log(2+\log n)\bigr).            \tag{2}
```
Start at an absolute integer $`m_0\ge4`$ and use $`h_j=\lceil m_j/\log m_j\rceil`$, $`m_{j+1}=2m_j+h_j-1`$, stopping at the last $`m_t\le n`$. Every executed step has $`2m_j\le n`$, so $`h_js_{m_j}^2\le n2^n\le 2np\le p^2`$ for large $`p`$. Also $`h_j\le r`$. The sequence satisfies $`m_j\ge2^j m_0`$ and $`\log(m_{j+1}/m_j)=\log2+O(1/(j+1))`$. Hence $`\log m_j=j\log2+O(\log(j+2))`$ and $`\log h_j=j\log2+O(\log(j+2))`$. Multiplying (1) across these widths yields $`\log s_{m_t}\ge(\log2)t^2/4-O(t\log(t+2))`$. Since $`m_t\le n<m_{t+1}`$, monotonicity proves (2) after covering bounded cases by the absolute error.

## Independent choices within disjoint rows

For any fixed $`0<\kappa<(\log2)/4`$ there is an integer $`J=J(\kappa)`$ with the following property. Give row $`j`$ exactly $`2^{J+j}`$ consecutive sites for $`j=1,\ldots,t`$. Suppose the total width is at most $`\min(r,\lceil\log_2p\rceil)`$. In row $`j`$ one can select $`q_j=\lceil e^{\kappa j}\rceil`$ binary words such that the sums of all concatenations are distinct. Their number is at least
```math
                 \prod_{j=1}^t e^{\kappa j}
                      =\exp\!\left(\kappa\,\frac{t(t+1)}2\right).      \tag{3}
```

Suppose the preceding rows have given a set $`P`$ of $`\prod_{i<j}q_i`$ distinct sums. The new row's sumset $`U`$ is a nonzero scalar multiple of $`S_{2^{J+j}}`$. Each time a row value $`y`$ is selected, discard the values in $`y+P-P`$. This removes at most $`|P|^2`$ possibilities and makes the selected translates of $`P`$ pairwise disjoint. It suffices that $`|U|\ge q_j |P|^2`$. The log of the right side is at most $`\kappa j^2+O_\kappa(1)`$, since $`\sum_{i\ge1}\log(1+e^{-\kappa i})`$ converges. By (2) the log of the left side is at least $`(\log2)(J+j)^2/4-O((J+j)\log(2+J+j))`$. A fixed sufficiently large $`J`$ therefore works for every row. Retain one witnessing word per selected row value. The induction proves joint injectivity.

The physical width in (3) is $`2^{J+1}(2^t-1)`$. At the logarithmic prime-field width, the product gives an exponent of order $`(\log\log p)^2`$. An absolute positive exponent times $`\log p`$ for the required high-order multipliers remains open.

## An elementary affine-group proof

Let $`u(y)=xy`$, $`v(y)=xy+1`$, and let $`A_m`$ contain the affine maps obtained by composing at most $`m`$ maps from $`\{u,v\}`$, including the identity. Put $`a_m=|A_m|`$. A word of exactly $`i`$ letters has slope $`x^i`$ and its possible translations are exactly $`S_i`$. Thus $`A_iA_j=A_{i+j}`$, $`a_m\le(m+1)s_m`$, and the number of slopes occurring in $`A_m`$ is $`\min(m+1,r)`$. For $`2\le m<r`$,
```math
 \left(\frac{a_{2m}}{a_m}\right)^2
 \left(\frac{a_{3m}}{a_m}\right)^3
 \ge \frac{m+1}{6}\min(1,p/a_m).                                      \tag{A}
```
Affine-group results for symmetric sets with small tripling give another route to a projection bound. Here a direct proof keeps the two positive-word growth ratios. [Rudnev and Shkredov, Theorem 5](https://arxiv.org/pdf/1812.01671#page=5)

**Distinct values of affine maps at one point.** Set $`C=A_{m-1}`$ and $`A=A_m`$, so $`|A|\le3|C|`$. Let $`D`$ consist of the points $`z`$ at which two distinct maps in $`C`$ agree. The identity and $`u`$ agree at zero and are distinct, so $`0\in D`$. For $`z\in D`$ choose distinct $`a,b\in C`$ with $`a(z)=b(z)`$. The map $`g=a^{-1}b`$ has slope different from one and has unique fixed point $`z`$.

If $`D\ne\mathbb F_p`$, some $`c\in\{u,v\}`$ sends a point $`z\in D`$ outside $`D`$. Otherwise both permutations preserve $`D`$, so $`vu^{-1}`$, translation by one, preserves this nonempty proper subset of the prime field. At $`cz`$ the $`|C|`$ values $`h(cz)`$, $`h\in C`$, are distinct.

If $`D=\mathbb F_p`$, take $`c`$ to be the identity. Summing over $`z`$ counts at most $`p|C|+|C|(|C|-1)`$ ordered pairs of maps agreeing at $`z`$, since distinct affine maps agree at most once. At some $`z`$ Cauchy–Schwarz therefore gives at least $`|C|/(1+|C|/p)\ge\min(|C|,p)/2`$ distinct values $`h(z)`$.

In either case, the conjugates $`(hc)g(hc)^{-1}`$ have a common slope and at least $`\min(|C|,p)/2`$ distinct fixed points $`h(cz)`$. These are distinct maps contained in $`AA^{-1}AA^{-1}`$ since $`hc,a,b\in A`$. Right multiplication by one representative of each of the $`m+1`$ slopes in $`A`$ gives disjoint sets. Consequently
```math
     |AA^{-1}AA^{-1}A|\ge \tfrac12(m+1)\min(|C|,p)
                        \ge \tfrac16(m+1)\min(|A|,p).
```

**Upper bound for the mixed product.** For finite nonempty sets in a group, $`|XZ||Y|\le|XY^{-1}|\,|YZ|`$. Indeed choose one representation $`w=x_wz_w`$ per $`w\in XZ`$. The pair $`(w,y)`$ maps injectively to $`(x_wy^{-1},yz_w)`$, whose product recovers $`w`$. Write $`M=|A|`$, $`K_2=|A^2|/M`$ and $`K_3=|A^3|/M`$. Applying the inequality first to $`(X,Y,Z)=(A^2,A^{-1},A^{-1})`$ and then to $`(A^{-2},A,A)`$ gives
```math
              |AA^{-2}|=|A^2A^{-1}|\le K_2K_3M,
              \qquad |A^{-2}A|\le K_2K_3M .
```
Using $`(A^2,A^{-1},A^{-1}A)`$ bounds $`|A^2A^{-1}A|\le K_2K_3^2M`$. Finally $`(AA^{-1},A,AA^{-1}A)`$ bounds $`|AA^{-1}AA^{-1}A|\le K_2^2K_3^3M`$. Comparison proves (A).

**Accumulation across scales.** Suppose $`2\le n\le r`$. Until $`a_m`$ exceeds $`p`$, (A) gives $`a_{3m}/a_m\ge((m+1)/6)^{1/5}`$. For $`m=3^j`$, the logarithm of this factor grows at least as $`(j\log3-\log6)/5`$. Summing over $`j`$ gives the sum of successive integers. Keeping both scales in (A) yields the explicit bound
```math
 \log s_n\ge
  \min\!\left(\log p,\frac{(\log n)^2}{2(2\log2+3\log3)}
                        -O(\log(2n))\right)-\log(n+1).                 \tag{B}
```
Indeed, if $`a_n>p`$ the conclusion follows from $`a_n\le(n+1)s_n`$. Otherwise put $`F(t)=\log a_{\lfloor e^t\rfloor}`$. For $`\log2\le t\le\log(n/3)`$, (A) and monotonicity show that
```math
   2[F(t+\log2)-F(t)]+3[F(t+\log3)-F(t)]\ge t-\log6 .
```
Integrating a difference $`F(t+h)-F(t)`$ on this interval gives at most $`hF(\log n)`$ for $`h=\log2,\log3`$, by cancellation and nonnegativity. The integral on the right is $`(\log n)^2/2-O(\log(2n))`$. This proves (B), with an absolute constant also covering small $`n`$.

In particular $`n=\lceil\log_2p\rceil`$, $`r\ge n`$ gives $`s_n\ge\exp(c(\log n)^2)`$ for some absolute $`c>0`$. This counts elements of the actual geometric subset-sum set. The factors in (A) measure affine-word growth, so (B) alone does not provide independently selectable words in prescribed disjoint blocks.

## An additive construction with four signed sums

Take $`m\ge1`$ and $`2\le u\le r`$. There is a growth estimate for positive binary supports at the two individual widths
```math
 s_{2m+4u}^{\,4}\ge \tfrac12\min(p,u s_m)\,s_{m+2u}^{\,3}.             \tag{C}
```
In particular $`s_{2m+4u}/s_m\ge(u/2)^{1/4}`$ whenever $`u s_m\le p`$. The proof first constructs an injective map on a Cartesian product when $`u s_m<\sqrt p`$.

Set $`S=S_m`$, $`B=S_{m+2u}`$, $`D=\{x^i:0\le i<u\}`$ and $`L=u|S|`$. Call $`z`$ bad if $`(a,d)\mapsto a+zd`$ identifies two inputs from $`S\times D`$. Zero is bad. Each bad $`z`$ has an expression
```math
               z=\frac{b-b'}{x^i-x^j},\qquad b,b'\in S,\quad i\ne j .
```
If the set of bad points is proper, translation by $`t=x^m\ne0`$ takes some bad $`z`$ to a good point. Then $`|S+(z+t)D|=L`$. This case always applies when $`L<\sqrt p`$, since the displayed ratios give at most $`u(u-1)|S|^2<p`$ bad points. If every point is bad, take $`t=0`$. Averaged over $`z`$, the number of ordered collisions, including identical inputs, is at most $`L+L^2/p`$: two distinct affine maps agree at most once. Cauchy–Schwarz gives a $`z`$ with $`|S+zD|\ge L/(1+L/p)\ge\min(L,p)/2`$.

For this $`z`$ choose the displayed ratio. Clearing its denominator on $`S+(z+t)D`$ gives the values
```math
 (x^i-x^j)a+x^h\big[(b+t x^i)-(b'+t x^j)\big],
                 \qquad a\in S,\quad 0\le h\lt u .
```
Each value lies in $`2B-2B`$, where $`2B=B+B`$. Indeed $`x^ia,x^ja\in B`$. When $`t=x^m`$, the single new site $`m+i`$ lies beyond the word for $`b`$, and $`m+j`$ lies beyond the word for $`b'`$. After the shift by $`h`$, all sites are still below $`m+2u`$. The same inclusions hold for $`t=0`$. Thus $`|2B-2B|\ge\min(L,p)/2`$. In the proper case the cleared map is injective on $`S\times D`$.

To pass to positive binary sums, use $`A=x^{m+2u}B`$, so $`|A|=|B|`$ and $`|A+B|=s_{2m+4u}`$ by concatenation. We give the short sumset inequality required here. Choose a nonempty $`X\subseteq A`$ minimizing $`K'=|X+B|/|X|`$. For every finite $`C`$ one has $`|X+B+C|\le K'|X+C|`$. Indeed, adjoin one $`c`$ to a set $`C'`$ already treated and let $`X'=\{w\in X:w+c\in X+C'\}`$. The new points in $`X+B+C`$ number at most $`|X+B|-|X'+B|\le K'(|X|-|X'|)`$ by minimality, interpreting the empty sumset as empty. The increase in $`|X+C|`$ is exactly $`|X|-|X'|`$. Taking $`C=B`$ yields $`|X+2B|\le(K')^2|X|`$. The additive triangle inequality proved above gives $`|2B-2B|\le|X+2B|^2/|X|`$. As $`K'\le|A+B|/|A|`$, this proves (C). [Petridis, *New proofs of Plünnecke-type estimates for product sets in groups*](https://doi.org/10.1007/s00493-012-2818-5)

For example, at $`n=\lceil\log_2 p\rceil`$ and $`r\ge n`$, (C) yields
```math
             \liminf_{p\to\infty}\frac{\log s_n}{(\log n)^2}
                         \ge \frac{1}{8\log2}.                         \tag{D}
```
To verify the constant, fix $`0<\epsilon<1/4`$, use $`u=\lfloor\epsilon m\rfloor`$, and take successive widths $`m'=\lceil(2+4\epsilon)m\rceil`$ up to $`n`$, starting at a fixed $`m\ge 2/\epsilon`$. If $`u s_m>p`$ at some such width, then $`s_n\ge p/n`$, more than needed. Otherwise each complete step adds $`(\log m)/4-O_\epsilon(1)`$ to the log of the cardinality. At the $`j`$th width, $`\log m=j\log(2+4\epsilon)+O_\epsilon(1)`$. Summing the triangular sequence and then letting $`\epsilon`$ decrease to zero gives (D).
