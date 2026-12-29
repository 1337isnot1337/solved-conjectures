# A sharp directional Fisher bound for Gaussian-smoothed sums of signs

Let $`u_j`$ be a finite or countable family in a finite-dimensional real Euclidean space, with $`\sum_j u_j u_j^\mathsf T=I`$ and $`\max_j\|u_j\|^2\le\eta`$. Let $`\epsilon_j`$ be independent uniform signs, and let $`G_\Sigma`$ be an independent centered Gaussian with $`3I/4\preceq\Sigma\preceq I`$. There are absolute constants $`C,\eta_0>0`$ such that for $`0<\eta\le\eta_0`$ one can choose a scalar $`w\asymp1/(\eta\log(1/\eta))`$ with
```math
 \left\|\mathcal I\!\left(\sqrt w\sum_j u_j\epsilon_j+G_\Sigma\right)\right\|
       \le C\eta\log(1/\eta).
```
Here $`\mathcal I(Y)=\mathbb E[\rho_Y(Y)\rho_Y(Y)^\mathsf T]`$ with score $`\rho_Y=\nabla\log p_Y`$, and the norm is the operator norm. The same $`w`$ works for all the indicated covariances and frames. Equal steps in dimension one attain this order even after optimizing $`w`$.

For a monic integral unit polynomial of logarithmic Mahler measure $`s>0`$, let $`h_2`$ be the limiting Shannon entropy per independent binary digit evaluated in its quotient. For sufficiently small $`s`$ the consequence is
```math
                     0\le s-h_2\le C s^2\log(1/s).
```
The companion construction uses a tight frame with $`\eta=1-e^{-2s}`$. Its entropy inequality is $`h_2\ge s-\tfrac12\int_{e^{-2s}}^1 v^\mathsf T\mathcal I(Y_t)v\,dt`$ for one unit vector $`v`$, with the Gaussian covariance of $`Y_t`$ between $`e^{-2s}I`$ and $`I`$. Thus the Fisher estimate applies throughout the integral. The entropy upper bound is algebraic lattice counting. This conclusion includes multiple roots and arbitrary degrees. [Stable companion, entropy inequality and the sign-flip expansion](binary-entropy-at-small-mahler-measure.md). [Breuillard and Varjú, Proposition 13](https://arxiv.org/pdf/1510.04043#page=14).

## Gaussian smoothing on one block

Consider $`Y=\sum_i x_i\epsilon_i+G_\Omega`$ with
```math
 Q=\sum_i x_ix_i^\mathsf T,\qquad
 \tfrac w2 I\preceq Q\preceq2wI,\quad
 \tfrac12 I\preceq\Omega\preceq I,\quad
 w\ge1,\quad \max_i\|x_i\|^2\le b\le1/32 .
```
For a unit vector $`v`$ put $`a=(Q+\Omega)^{-1}v`$, $`c_i=a^\mathsf T x_i`$, and $`R_v=v^\mathsf T\rho_Y(Y)+a^\mathsf T Y`$. Integration by parts gives
```math
 v^\mathsf T\mathcal I(Y)v=v^\mathsf T a+\mathbb E R_v^2,\qquad
 \mathbb E[R_v f(Y)]=\sum_i c_i\mathbb E[\epsilon_i f(Y)-D_{x_i}f(Y)].
```
The test function may first be smooth and compactly supported. Here $`\|a\|\le2/w`$ and $`\sum c_i^2\le8/w`$.

Write $`G_\Omega=\Omega^{1/2}Z`$ and $`y_i=\Omega^{-1/2}x_i`$. Flip $`\epsilon_i`$ and transfer the resulting translation by $`-2\epsilon_i x_i`$ to the Gaussian density. The multiplier in the pairing with $`f(Y)`$ becomes $`\epsilon_i(1-\exp(-2\epsilon_i y_i^\mathsf T Z-2\|y_i\|^2))/2`$. The linear term cancels $`D_{x_i}f`$. In order $`k\ge2`$ the remaining multiplier is
```math
 \frac{(-1)^{k+1}2^{k-1}}{k!}
       \sum_i c_i\epsilon_i^{k+1} H_k(y_i,Z).
```
We use the Hermite convention $`\exp(r y^\mathsf T Z-r^2\|y\|^2/2)=\sum_k r^k H_k(y,Z)/k!`$. Multiplying two generating functions and taking expectations gives covariance $`k!(y^\mathsf T y')^k`$ in equal positive orders and zero across different orders.

At even orders the independent signs remove all mixed indices in the squared norm. Using $`\|y_i\|^2\le2b`$, the entire even multiplier has squared norm at most
```math
       \frac2w\sum_{k\ge2}\frac{(8b)^k}{k!}\le128 b^2/w .
```
At odd orders the signs disappear. The physical symmetric tensor and its bound are
```math
           M_k=\sum_i c_i x_i^{\otimes k}
           ,\qquad
           \|M_k\|_{\mathrm{HS}}^2\le16b^{k-1}.
```
Indeed the step Gram matrix $`G=(x_i^\mathsf T x_j)`$ has operator norm at most $`2w`$. Schur multiplication by $`G`$ has operator norm at most $`b`$ on matrices in operator norm: send the coordinate unit vector $`e_i`$ to $`e_i\otimes x_i`$ and compress $`A\otimes I`$ by this map and its adjoint. Thus $`\|G^{\circ k}\|\le2wb^{k-1}`$. Testing against $`(c_i)`$ proves the claim. All these estimates apply first to finite partial sums and pass to countable frames by square summability. In particular $`\sum_i|c_i|\|x_i\|^k`$ is finite for each $`k\ge1`$.

Keeping the whole Gaussian for the odd terms bounds the squared norm of their sum by $`\sum_{k\ge3}4^{k-1}2^k\,16 b^{k-1}/k!\le3000b^2`$, by orthogonality. Conditioning on $`Y`$ only decreases norms. Consequently
```math
                         \|\mathcal I(Y)\|\le 10^4(w^{-1}+b^2).
```

## Keeping three independent scores in every odd order

Suppose the same $`Y`$ can be decomposed into the sum of three independent vectors $`Y_i/\sqrt3`$ and an independent Gaussian $`G_{\sigma I}`$, where $`\|\mathcal I(Y_i)\|\le j_0`$. Here $`\sigma`$ denotes the variance, and assume $`b/\sigma\le1`$. Then
```math
               \|\mathcal I(Y)\|\le 10^7(w^{-1}+b^2 j_0^3).
```
The even multiplier uses the previous bound. For odd $`k\ge3`$, Gaussian integration by parts converts its pairing to $`2^{k-1}\mathbb E[\langle M_k,D^k f(Y)\rangle]/k!`$, up to its sign. Integrate one derivative against each of the three independent vector densities and the remaining $`k-3`$ against $`G_{\sigma I}`$. The three score vectors for $`Y_i/\sqrt3`$ have individual second-moment operators bounded by $`3j_0 I`$. They are independent of one another and of the Gaussian. Its rank-$`k-3`$ integration-by-parts tensor has second-moment operator bounded by $`(k-3)!\,\sigma^{-(k-3)}I`$ on the Hilbert tensor space: the Hermite covariance formula gives the symmetrizing projection times that constant. The order-zero tensor is the scalar one.

Independence makes the four second-moment operators tensor together. Cauchy–Schwarz against $`f(Y)`$ therefore bounds the absolute contribution, divided by $`\|f(Y)\|_2`$, by
```math
        \frac{2^{k-1}}{k!}\,4 b^{(k-1)/2}
             (3j_0)^{3/2}\sqrt{(k-3)!}\,\sigma^{-(k-3)/2}.
```
Even though the rewritten orders need not be orthogonal, their norms sum. With $`l=k-3`$ use $`\sum_{l\ge0}2^l\sqrt{l!}/(l+3)!\le \sqrt2\,e^4/6`$, since $`(l+3)!\ge6l!`$ and Cauchy–Schwarz with weights $`2^{-l}`$ bounds $`\sum_l2^l/\sqrt{l!}`$. Thus the combined odd norm is at most $`1100 b j_0^{3/2}`$. Together with the even multiplier, $`v^\mathsf T a\le2/w`$ and $`b\le1/32`$ this proves the displayed bound. The absolutely summable bounds justify the replacements term by term in the pairing. Gaussian smoothing makes smooth compactly supported tests dense in the required $`L^2`$ space.

## Partition and normalization

Take $`R=3^h`$ to be the first power of three at least $`2\log(1/\eta)`$. Corollary 1.5 of Marcus, Spielman and Srivastava partitions the frame into $`R`$ classes each with frame operator at most $`(R^{-1/2}+\sqrt\eta)^2 I`$. For a countably infinite frame, normalize each sufficiently long finite prefix by the inverse square root of its frame operator, which tends to $`I`$. Extract a subsequence of colorings stabilizing on each finite set. The upper bounds for each finite subset give the same bound for every full limiting class. Subtracting the other $`R-1`$ classes gives a lower bound. In particular, each operator lies between $`I/(2R)`$ and $`2I/R`$ once $`(R-1)(2\sqrt{R\eta}+R\eta)\le1/2`$, as holds for all sufficiently small $`\eta`$. [Marcus, Spielman and Srivastava, Corollary 1.5](https://www.cs.yale.edu/homes/spielman/PAPERS/Marcus_Spielman_Srivastava_IFII.pdf#page=3).

Group the classes into a tree with three children per node and depth $`h`$. At depth $`l`$ a node contains $`R/3^l`$ classes. In its own coordinates its steps are $`x_i=\sqrt{3^l w}\,u_i`$. Thus $`wI/2\preceq Q\preceq2wI`$ at every node and each squared norm is at most $`b_l=3^l w\eta`$. Set
```math
       w=\frac{10^{-6}}{R\eta},\qquad \sigma_l=\frac{3^{l-h}}8
             \quad(0\le l\lt h).
```
Start with the specified $`\Omega_0=\Sigma`$. At depth $`l`$ retain Gaussian covariance $`\sigma_l I`$ at the node and distribute the remaining covariance equally among its three children. In child coordinates (scaled by $`\sqrt3`$), $`\Omega_{l+1}=\Omega_l-\sigma_l I`$. All the normalized covariances lie between $`I/2`$ and $`I`$ since $`\sum_{l<h}\sigma_l<1/8`$. The parent has exactly the independent decomposition used above. Also $`b_l\le10^{-6}`$ and $`b_l/\sigma_l=8\cdot10^{-6}`$ at every internal node.

Let $`J_l`$ be the largest Fisher operator norm at depth $`l`$. In the leaves the single-block bound gives $`J_h\le1/2`$ for sufficiently small $`\eta`$, since $`w\to\infty`$. The three-score estimate implies
```math
           J_l\le10^7/w+\tfrac12 J_{l+1}^3
             \le \max(2\cdot10^7/w,J_{l+1}^3).
```
Once $`2\cdot10^7/w\le1`$ the recursion gives $`J_0\le\max(2\cdot10^7/w,2^{-R})`$. Since $`2\log(1/\eta)\le R<6\log(1/\eta)`$, this proves the Fisher theorem with an absolute constant. All thresholds are independent of the ambient dimension.

## Sharpness for general tight frames

In dimension one take $`n`$ equal steps $`u_i=1/\sqrt n`$ and Gaussian variance one, hence $`\eta=1/n`$. For any $`w>0`$ the variance bound on Fisher information gives $`\mathcal I(Y)\ge1/(1+w)`$. For the multiples $`\xi=k\pi\sqrt{n/w}`$, the discrete sum has a characteristic function of modulus one. Integration by parts against $`e^{i\xi Y}`$ and Cauchy–Schwarz give
```math
                 \mathcal I(Y)\ge \xi^2|\mathbb E e^{i\xi Y}|^2
                                =\xi^2 e^{-\xi^2}.
```
For $`w\le2\pi^2 n/\log n`$ the variance bound is already $`\gg(\log n)/n`$. Otherwise the squared fundamental frequency is at most $`(\log n)/2`$. If this frequency is at least one, the last display gives $`\gg(\log n)/\sqrt n`$ for large $`n`$. If below one, some multiple is in $`[1,2]`$ and gives an absolute positive lower bound. Thus the infimum of the Fisher information over all amplitudes really is of order $`(\log n)/n`$ for these scalar frames. The example concerns the general smoothing bound. Sharpness of the entropy deficit for arithmetic companion frames is a separate question. [Bobkov and Marsiglietti on lattice frequencies in smoothed sums](https://doi.org/10.1137/S0040585X97T989829).
