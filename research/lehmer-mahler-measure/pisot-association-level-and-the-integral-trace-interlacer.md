# Pisot association level and the integral trace interlacer

Let $`S`$ be the minimal polynomial of a Salem number $`\lambda`$, let $`t=\lambda+\lambda^{-1}`$, and let $`p`$ be the minimal polynomial of $`t`$. Write $`I(p)`$ for the least leading coefficient of a strict integral interlacer of $`p`$ with positive leading coefficient. Among the monic Pisot polynomials $`A`$ satisfying
```math
                     (z^2+1)S(z)=zA(z)+A^*(z)
```
whose exterior root exceeds $`\lambda`$, let $`L_+(S)`$ be the minimum of $`1+A(0)`$. Here $`A^*(z)=z^{\deg A}A(1/z)`$. For $`1<\lambda\le2`$ the minimum exists and satisfies
```math
          \frac{I(p)}{(\lambda+\lambda^{-1})^2}
          \ \le\ L_+(S)\ \le
          \ 1+\bigl(8+4\lambda(\lambda+\lambda^{-1})\bigr)I(p)
          \ \le\ 1+28I(p).
```
In particular the first crossing of an integral trace sequence produces a Pisot association with controlled constant coefficient and exactly the prescribed cyclotomic factor. The exterior-root condition is automatic below the smallest Pisot number, the real root of $`z^3-z-1`$. Bounding either quantity uniformly along Salem numbers approaching one remains open. A complementary construction prescribes every sufficiently large positive integer as the constant coefficient of the Pisot polynomial. Its threshold depends on the degree and the derivatives at the compact trace roots. [Prescribed levels from compact traces](prescribed-pisot-association-levels-from-compact-traces.md).

Boyd proved that every Salem minimal polynomial has infinitely many Pisot associations with this prescribed factor and sign. McKee and Smyth restate Boyd's result and use it to construct all Salem numbers via interlacing. We use their convention that a Pisot polynomial may contain a power of $`z`$ multiplying a Pisot minimal polynomial. The association constructed below has nonzero constant coefficient. [Boyd, *Small Salem numbers*, Theorem 4.1](https://doi.org/10.1215/S0012-7094-77-04413-1). [McKee and Smyth, Theorem 7.1 and Proposition 9.1](https://arxiv.org/pdf/1008.0731#page=16).

## A positive measure from a Pisot association

Suppose $`A`$ is monic with one simple real root $`\beta>\lambda`$ and all other roots strictly inside the unit disk. Assume $`A\in\mathbb Z[z]`$, $`k\ge1`$, $`\epsilon=\pm1`$ and
```math
              D=z^k A+\epsilon A^*
```
is the product of $`S`$ and a monic cyclotomic factor of arbitrary degree, with the factor $`1`$ allowed. Put $`n=\deg D=k+\deg A`$ and define
```math
        \Phi=\frac{z^kA}{\epsilon A^*},\qquad
        H=\frac{1-\Phi}{1+\Phi}=1-\frac{2z^kA}{D}.
```
The restriction of $`\Phi`$ to the unit circle takes values on the unit circle. Its winding number is $`n-2`$ by the argument principle because $`z^kA`$ has $`n-1`$ zeros inside and $`A^*`$ has one. The circle preimages of $`-1`$ have total multiplicity $`n-2`$ because $`\lambda,\lambda^{-1}`$ account for the other two roots of $`D`$. At an isolated preimage of multiplicity $`j`$ the local topological degree is zero for $`j`$ even and is $`\pm1`$ for $`j`$ odd, by the first nonzero term of the local real angle. Equality of the degree sum and the multiplicity sum forces every circle preimage to be simple and positively oriented.

For every root $`\zeta`$ of $`D`$ put $`w_\zeta=\zeta^{k-1}A(\zeta)/D'(\zeta)`$. The corresponding kernel has residue $`-2\zeta w_\zeta`$ at $`\zeta`$. This gives
```math
             H(z)=\sum_{D(\zeta)=0} w_\zeta\frac{\zeta+z}{\zeta-z},
             \qquad \sum_\zeta w_\zeta=1,\qquad
             w_\zeta=w_{\zeta^{-1}}.
```
Indeed the two sides of the expansion differ by a constant after matching residues. Evaluating at zero and infinity, where $`H`$ takes the values $`1`$ and $`-1`$, gives both the mass and the expansion. Uniqueness of the residues and $`H(1/z)=-H(z)`$ give the last identity. At each circle root $`w_\zeta`$ is the reciprocal of the angular derivative $`\zeta\Phi'(\zeta)/\Phi(\zeta)`$ and is positive. At the largest real root $`D'(\lambda)>0`$, whereas $`A(\lambda)<0`$ since $`1<\lambda<\beta`$. Both exterior-trace weights are negative.

Write $`m_j=\sum w_\zeta\zeta^j`$. The Taylor coefficients of $`H`$ at zero are $`1,2m_1,2m_2,\ldots`$ by inversion symmetry. Since $`D(0)=\epsilon`$, the formula for $`H`$ gives $`m_j\in\mathbb Z`$ for all $`j`$ and
```math
           m_1=0\quad(k\ge2),\qquad
           m_1=-\epsilon A(0)\quad(k=1).
```
Push the atomic weights to the real trace $`u=\zeta+\zeta^{-1}`$, obtaining a signed measure $`\mu`$. The measure $`d\nu=(1-u/2)\,d\mu`$ is positive and gives positive mass to $`t>2`$. Its support lies in $`[-2,2]\cup\{t\}`$. For every $`j>0`$ the moment $`\int u^j d\mu`$ is an even integer. Indeed the positive and negative powers in the binomial expansion pair and the central binomial coefficient in any positive even degree is even. Thus $`\nu`$ has integral power moments in every degree and its mass is
```math
              K=1-m_1=
              \begin{cases}
                1,& k\ge2,
                \\ 1+\epsilon A(0),& k=1.
              \end{cases}
```
In particular $`K`$ is a positive integer. With $`N_K=\lceil4\exp(8\pi K)\rceil`$ the positive integral moment estimate gives $`2\log\lambda>1/(1000N_K^2)`$. The estimate applies to any amount of cyclotomic padding. [Uniform spectral gap for positive integral moment measures](a-uniform-spectral-gap-for-positive-integral-moment-measures.md).

Timothy Alec Salem's November 2026 preprint already proves a qualitative gap at each bounded association level for $`\epsilon`$ equal to the sign of the nonzero constant term of the Pisot minimal polynomial. Its level is one for $`k\ge2`$ and $`1+|A(0)|`$ for $`k=1`$. Its Fourier representation also gives an effective bound when combined with the integral axial correlation estimate. The comparison below concerns the interlacer of the Salem trace polynomial itself with the fixed padding $`z^2+1`$. [T. A. Salem, *Salem's construction at a bounded level: limit points and the gap at 1*, preprint](https://doi.org/10.5281/zenodo.24662700). [Effective estimate for integral axial correlations](an-effective-fourier-gap-for-integral-axial-correlations.md).

## Removing the trace-zero padding

Write $`d=\deg p`$ and label the roots $`t_1<\cdots<t_d=t`$, with the first $`d-1`$ strictly between $`-2`$ and $`2`$. Then $`S(z)=z^dp(z+z^{-1})`$. Let $`F=\mathbb Q(t)`$. The trace dual of $`\mathbb Z[t]`$ consists of those $`v\in F`$ for which $`\mathrm{Tr}(v\mathbb Z[t])\subseteq\mathbb Z`$. Its totally positive elements of trace $`I`$ correspond to degree $`d-1`$ integral strict interlacers of $`p`$ with leading coefficient $`I`$. In fact, writing $`v_i`$ for the conjugate at $`t_i`$ gives the numerator of $`\sum_i v_i/(Y-t_i)`$ over $`p(Y)`$. It is integral by expansion at infinity, and has one zero in each open root interval. Conversely, an integral interlacer $`B`$ with positive leading coefficient gives $`v=B(t)/p'(t)`$ by partial fractions, whose moments are integers by the same expansion. The minimum exists since $`v=1`$ is admissible. [Yatsyna on integral interlacers and the trace dual](https://doi.org/10.4171/cmh/459).

For $`D=(z^2+1)S=zA+A^*`$ the only extra trace in $`\nu`$ is zero. Multiply by $`u^2`$ to remove its mass. The remaining integral moment measure has strictly positive weights at every $`t_i`$ since none is zero or two. The preceding numerator argument gives an integral strict interlacer whose leading coefficient is its total mass. Hence
```math
                       I(p)\le t^2(1+A(0)).
```

## Constructing the Pisot polynomial at the first trace crossing

Choose a totally positive $`v`$ in the trace dual with trace $`I=I(p)`$. Define $`C_j(z+z^{-1})=z^j+z^{-j}`$ and $`T_j=\sum_i v_i C_j(t_i)`$. The $`C_j`$ have integer coefficients, so all $`T_j`$ are integers. We have $`T_0=2I`$ and $`T_j\to+\infty`$ because $`v_d>0`$ and the compact terms are bounded. Let $`N\ge1`$ be the first index such that $`T_N>2I`$. Prescribe trace weights
```math
          u_i=2(2-C_N(t_i))v_i,\qquad
          u_0=1-\sum_{i=1}^d u_i=1-4I+2T_N.
```
The compact Salem traces have positive weights, since a conjugate of a Salem number cannot be a root of unity. The exterior weight $`u_d`$ is negative and the extra weight $`u_0\ge3`$ at trace zero is positive. Divide each weight equally between the two roots of $`z+z^{-1}=t_i`$, and divide $`u_0`$ equally between $`i`$ and $`-i`$. These weights $`w_\zeta`$ at the roots of $`D=(z^2+1)S`$ have total one and satisfy
```math
    m_j=\sum_\zeta w_\zeta\zeta^j
        =\sum_{i=1}^d (2-C_N(t_i))v_i C_j(t_i)
                      +u_0\,C_j(0)/2\in\mathbb Z.
```
Here $`C_j(0)/2=\cos(j\pi/2)`$ is integral and the first term is the trace of $`v`$ multiplied by an element of $`\mathbb Z[t]`$.

Form $`H`$ from the same weighted kernels and set $`A=D(1-H)/(2z)`$. The poles cancel, $`H(0)=1`$ and $`H(\infty)=-1`$, so $`A`$ is monic of degree $`\deg D-1`$. Its coefficients are integral by the Taylor expansion $`H=1+2\sum_{j\ge1}m_j z^j`$. Inversion of the kernels gives $`A^*=D(1+H)/2`$, so $`D=zA+A^*`$.

On the unit circle away from the poles $`H`$ is purely imaginary by its inversion symmetry and real coefficients. At each circle pole its weight is strictly positive. Thus $`A`$ never vanishes on the circle, and $`zA/A^*`$ takes the value $`-1`$ at exactly the $`\deg D-2`$ circle poles. Each crossing has positive angular derivative $`1/w_\zeta`$. If $`A`$ has $`e`$ exterior roots counted with multiplicities, the argument principle gives winding number $`\deg D-2e`$, hence $`e=1`$. At $`\lambda`$ the negative weight satisfies $`A(\lambda)=D'(\lambda)w_\lambda<0`$, so the unique exterior root is real and exceeds $`\lambda`$.

The constant coefficient is $`A(0)=-m_1`$. The positive compact weights have $`t_i<2`$ and the negative weight has $`t_d>2`$, hence
```math
                m_1=\sum_{i=1}^d (2-C_N(t_i))v_i t_i
                < 4I-2T_N\le-2.
```
Any monic integral factor of $`A`$ omitting its exterior root would now have nonzero integer constant coefficient of absolute value less than one. Thus $`A`$ is an irreducible Pisot polynomial.

Finally $`T_{N-1}\le2I`$ and $`C_{N-1}(t_i)\ge-2`$ on the compact traces give $`v_d C_{N-1}(t_d)\le4I-2v_d`$. Since $`C_N(t_d)\le\lambda C_{N-1}(t_d)`$, we get $`v_d(C_N(t_d)-2)<4\lambda I`$. Bounding $`2-C_N(t_i)`$ by four and $`|t_i|`$ by two on the compact traces yields
```math
                A(0)\le (8+4\lambda t_d) I.
```
For $`1<\lambda\le2`$ this proves the asserted comparison. In particular, along any hypothetical Salem sequence tending to one, every bounded-association-level subsequence is excluded by the positive measure estimate. Both $`L_+(S)`$ and $`I(p)`$ must tend to infinity.
