# The centered period on large disjoint geodesic tubes

Use the even-trace-degree, finite-split Salem model at bounded measure $`B`$. Write $`d`$ for the trace-field degree, $`D`$ for its absolute discriminant, $`h`$ for the binary class count and $`L`$ for the primitive period. Assume $`d\to\infty`$ and $`D^{1/d}\to\infty`$. Give the oriented labels $`(a,i)`$ probability $`\nu_{a,i}=\pi_i/h`$. For any admissible assignment write $`A_j=A_5(s_j)`$ for the physical tube weight and $`D_A`$ for the corresponding diagonal operator. Omitted axes have radius zero, and coincident geometric axes receive the same radius.

Write $`TJ`$ for the quaternion genus-mean part of the joint synthesis $`\mathcal T`$, and $`\mathcal T P_{\rm c}=\mathcal T-TJ`$ for its centered part. Use either $`U=1`$ or $`U=(\mathcal R^\dagger)^{1/2}`$ on the output. The latter costs at most $`D^{o_B(1)}`$ on squared norms of period vectors. [Joint normalization AC6](all-binary-genus-covariance.md). [Scalar frame RF2](the-flat-binary-frame-at-all-ramified-dyadic-places.md).

## The weighted genus mean on the whole quotient

For every admissible assignment,
```math
              hL\|UTJ D_A^{1/2}\|^2\le D^{-7/16+o_B(1)}.             \tag{CTP1}
```
Take the common denominator $`\mathfrak b_0=4\mathfrak d_{E/F}`$ and put $`B_0=N_F\mathfrak b_0`$. A pure row in a finite chart of physical frequency $`x`$ has common effective norm $`n_0=B_0^2Dx`$. Let $`m_0(a)`$ be the least such $`n_0`$ for a pure row with a nonzero entry at coordinate $`a`$, or infinity if none exists. At a finite minimum, the integral $`E`$-ideal of the row is $`\mathfrak l=\mathfrak b_0\mathfrak t(x_\eta)I^{-1}`$ of absolute norm $`m_0(a)`$. The rational-direction estimate for reversible perpendiculars applies with $`J=\mathfrak b_0 O_E`$. Its quotient $`N_F(J\cap F)^2/N_E J`$ is one. Combining it with the total tube volume gives
```math
  \bar A_a=\sum_i\pi_i A_{a,i}
         \le C_B^d\min\!\left(D^{9/4},D^{4/3}m_0(a)^{4/3}\right).
```
Use the first bound for an unseen coordinate. [Common-denominator ideal LGM3](critical-low-frequency-mass-of-the-genus-mean.md). [Reversible perpendiculars and packing](sphere-packing-in-binary-classes-of-small-effective-norm.md). [Tube volume VP1](volume-packing-and-the-weighted-genus-mean.md).

A vector supported on $`m_0(a)\ge V`$ annihilates every pure row with $`n_0<V`$. For $`2\le V\le D`$ apply GET2 at cutoff $`V/2`$. The compression of $`A=hLT^*T`$ to these coordinates has norm at most $`D^{-2+o_B(1)}/V`$. The full norm gives this up to constants for $`1\le V<2`$. The suppressed factor is uniform in $`V`$. This is an estimate on the global physical norm and includes the mixed Fourier terms of the mean image. [Global compression GET2](global-eigenvalue-tail-of-the-genus-mean.md#selecting-the-subspace-by-actual-cusp-coefficients).

Since $`JD_AJ^*`$ is diagonal with entries $`\bar A_a`$, the weighted squared norm contributed by $`V\le m_0(a)<2V`$ is at most
```math
 D^{-2+o_B(1)} V^{-1}\min\{D^{9/4},D^{4/3}V^{4/3}\}.
```
Take dyadic intervals up to $`V_*=D^{11/16}`$, truncating the last interval there. Use the uniform compression with $`V=V_*`$ and the volume bound for all remaining coordinates together, including $`m_0=\infty`$. The two branches balance at $`V_*`$. Positive output covariances add on the $`O(\log D)`$ parts, proving (CTP1).

## Reduction to one radius and a set of separated geodesics

Set $`S_{\rm c}=\sqrt{hL}\,U\mathcal T P_{\rm c}`$. Its unweighted squared norm is at most $`D^{-5/2+o_B(1)}`$. For a set $`Y`$ of geometric axes, write $`P_Y`$ for restriction to all its oriented labels. Define $`\mathcal I(r)`$ by requiring all distinct lifts of the selected axes, including self-translates, to have disjoint open tubes of the single radius $`r`$. Fix $`0<\eta<1/8`$. If any assignment has full normalized weighted squared norm $`W\ge c^d`$ for fixed $`c>0`$, there are a radius $`r`$ and $`Y\in\mathcal I(r)`$ such that
```math
 \begin{gathered}
 (5/4-\eta)\log D\le r\le(15/8+o_B(1))\log D,
 \\ A_5(r)\|S_{\rm c}P_Y\|^2\ge \frac{(1-o(1))W}{C\log D}.
                                                                    \tag{CTP2}
 \end{gathered}
```
Conversely, each such set and radius is an admissible assignment. When its centered squared contribution is at least $`c^d`$, the full squared contribution agrees to relative error $`o(1)`$ by (CTP1) and the reverse triangle inequality. Since $`\log D=O_B(d\log(2d))`$, selecting one radius costs $`\exp(o(d))`$ on the degree-exponential scale. [Unweighted centered bound EC5](covariance-outside-the-unit-return-sector.md#relative-error-for-removing-an-entire-class-of-coefficients). [Discriminant growth in the bounded-measure family](second-moment-of-realized-rank-one-returns.md).

For the upper endpoint, the proper quaternion mass satisfies $`m_H\le C_B^d D^3`$ and each stabilizer has order $`w_i\le C^d`$, so $`\pi_i\ge C_B^{-d}D^{-3}`$. The sum in (VP1) gives $`\sinh^4 s_j\le D^{15/2+o_B(1)}`$ individually. Put $`r_0=(5/4-\eta)\log D`$. On weights below $`A_5(r_0)`$ the centered squared norm is at most $`D^{-2\eta+o_B(1)}`$ by EC5. The full mean squared norm is bounded by (CTP1). Take a unit top output vector $`g`$ for the given assignment. The triangle inequality for the weighted adjoints shows that centered energy on weights at least $`A_5(r_0)`$ is at least $`(1-o(1))W`$ on this same $`g`$. Partition these weights into the intervals $`[2^k A_5(r_0),2^{k+1} A_5(r_0))`$ for $`k\ge0`$. There are at most $`C\log D`$ nonempty intervals. In a largest-energy interval keep its geometric axes and give each the radius $`r=A_5^{-1}(2^k A_5(r_0))`$. This rounds each retained weight down by at most a factor two and proves (CTP2), also on the same $`g`$. [Summed tube volume](volume-packing-and-the-weighted-genus-mean.md). [Quaternion atoms and stabilizers](sphere-packing-in-binary-classes-of-small-effective-norm.md).

## Concentration required of the centered periods

Let $`p=S_{\rm c}^*g`$ for the unit output vector just chosen, so $`\mathbb E_\nu |p|^2\le D^{-5/2+o_B(1)}`$. Write $`\sigma=r/\log D`$. The selection from (CTP2) satisfies
```math
 \nu(Y)\le h^{-1}D^{9/2-4\sigma+o_B(1)},\qquad
 \frac{\mathbb E_\nu[\mathbf{1}_Y |p|^2]}
      {\mathbb E_\nu |p|^2}\ge D^{5/2-2\sigma-o_B(1)}.              \tag{CTP3}
```
The first bound is (VP1) at radius $`r`$. The second follows from (CTP2) on $`g`$ since $`A_5(r)=D^{2\sigma+o(1)}`$ and $`c^d=D^{o(1)}`$. The average centered intensity on $`Y`$ relative to its average on the full packet is therefore at least $`hD^{2\sigma-2-o_B(1)}`$. In this asymptotic conclusion one can require $`r\ge(5/4-o_B(1))\log D`$: take the lower cutoff in weight to be $`W/(d\,\|S_{\rm c}\|^2)`$. The discarded centered contribution is at most $`W/d`$ and the remaining weights lie in $`O(\log D)`$ dyadic intervals.

For any unit $`g`$ and any assignment, the volume budget and Cauchy–Schwarz give
```math
 \mathbb E_\nu[A_j |(S_{\rm c}^*g)_j|^2]\le
  h^{-1/2}D^{9/4+o_B(1)}
       \big(\mathbb E_\nu |S_{\rm c}^*g|^4\big)^{1/2}.             \tag{CTP4}
```
Thus an assignment achieving $`W\ge c^d`$ forces some actual output $`g`$ to satisfy
```math
 \mathbb E_\nu |S_{\rm c}^*g|^4 \ge h D^{-9/2-o_B(1)},\qquad
 \frac{\mathbb E_\nu |S_{\rm c}^*g|^4}{(\mathbb E_\nu |S_{\rm c}^*g|^2)^2}
                      \ge hD^{1/2-o_B(1)} .                          \tag{CTP5}
```
For example, an absolute fourth-moment upper bound $`h D^{-9/2-\delta}`$ for a fixed $`\delta>0`$ and all unit outputs would force every full weighted squared norm to be at most $`D^{-\min(\delta/2,7/16)+o_B(1)}`$. This is a sufficient test for failure of this tube comparison. A large fourth moment alone leaves open whether the labels carrying it have disjoint tubes. The quaternionic theta-kernel fourth-moment estimates of Khayutin, Nelson and Steiner concern eigenforms over the fixed base field $`\mathbb Q`$ in the weight and level aspects. Applying that method here requires control of these centered adjoints as the trace field varies. [Khayutin, Nelson and Steiner, fourth moments II](https://arxiv.org/abs/2207.12351).
