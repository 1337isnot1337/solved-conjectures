# Angular regularity at a weak optimum

OpenAI Codex and Cinna Davis, 27 December 2026

This note uses the probability of simple one-sided loops at a relaxed conformal minimum in <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/gromov-circle-filling/SOBOLEV.md>. We give an angular regularity criterion that would suffice to rule out the counterexample of <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/gromov-circle-filling/GLOBAL.md>. We do not know that the criterion holds in general. The full question is <https://github.com/1337isnot1337/solved-conjectures/issues/3035>.

Keep the notation of the Sobolev theorem. The conditional direction probability at a base point $`p`$ is $`\mu_p`$, even under reversal. In local oriented conformal coordinates $`z=x+iy`$ write the weighted metric as $`\sigma^2|dz|^2`$. Let $`m_j(p)=\int e^{ij\theta}\,d\mu_p(\theta)`$. Choose uniform probabilities on any zero set of the density.

**Theorem.** Suppose, locally in conformal coordinates, that the following two estimates hold on each compact subchart $`B`$,

```math
 \begin{aligned}
 &\int_B \sigma^2\sum_{j\in\mathbb Z}|m_j|^2\,dx\,dy\lt\infty ,
 \\ &\sup_{n\ge1}
   n^2\int_B |\nabla\sigma|^2
          \sum_{n\le j\lt 2n}|m_j|^2\,dx\,dy\lt\infty .
 \end{aligned} \tag{1}
```

It suffices to use a covering by such charts. Then the conditional probabilities are uniform almost everywhere for the area measure $`\rho^2\,dA_0`$. Consequently these conditions cannot hold for the isotropic family in the least-genus reduction. In particular a uniform $`H^1`$ bound for angular densities would suffice. No smoothness of the minimizing metric is assumed.

The key is to approximate the fiberwise Hilbert transform by finite sums along the actual loops. The derivative errors need only converge weakly. Their frequencies tend to infinity, so an $`L^2`$ bound suffices for this step.

## 1. Controlling spatial derivatives of the angular moments

Let $`T_j=\sigma m_j`$, $`\partial=(\partial_x-i\partial_y)/2`$, and write $`d\theta_0=d\theta/(2\pi)`$. By the Sobolev theorem,

```math
 \partial T_{j+1}+\bar\partial T_{j-1}
 =j(-m_{j+1}\partial\sigma+m_{j-1}\bar\partial\sigma). \tag{2}
```

On compact subcharts,

```math
 \|T_j\|_{W^{1,2}}\le C\sqrt{1+|j|} . \tag{3}
```

Indeed, choose a smooth real cutoff $`\eta`$ supported on a slightly larger compact subchart and equal to one on the one in question. All odd moments vanish. Start with $`T_0=\sigma`$. For compactly supported complex functions the $`L^2`$ norms of $`\partial`$ and $`\bar\partial`$ agree by Fourier transform, and either derivative in $`L^2`$ suffices for both. Thus for $`j=1,3,5,\ldots`$,

```math
 \begin{aligned}
 \|\partial(\eta T_{j+1})\|_2
 &\le\|\partial(\eta T_{j-1})\|_2
 \\ &\quad+Cj\big(\|m_{j+1}\nabla\sigma\|_2+\|m_{j-1}\nabla\sigma\|_2\big)
 \\ &\quad+C_\eta\big(\|T_{j+1}\|_2+\|T_{j-1}\|_2\big).
 \end{aligned}
```

On the right the uncut norms are restricted to the larger subchart. By (1) and Cauchy–Schwarz the sum of the last two lines for a dyadic block $`n\le j\lt 2n`$ is $`O(\sqrt n)`$. The index shifts require at most the neighboring dyadic blocks and the zero mode. Summing the geometric series proves (3), with negative indices obtained by conjugation.

## 2. A finite transform and its error

Choose a smooth even cutoff $`\psi`$ equal to one for $`|s|\le1`$ and zero for $`|s|\ge2`$. For integers $`n\ge2`$ put

```math
 c_j=i\,\mathop{\mathrm{sgn}}(j)\psi(j/n),\qquad
 h_n(p,\theta)=\sum_{j\in\mathbb Z}c_j m_j(p)e^{-ij\theta}.
```

This real function is independent of the choice of positively oriented frame and changes sign under reversal of frame orientation. Let $`e=(\cos\theta,\sin\theta)`$, $`e^\perp=(-\sin\theta,\cos\theta)`$. The directional error is

```math
 R_n=\sigma e\cdot\nabla h_n+
       (e^\perp\cdot\nabla\sigma)\partial_\theta h_n .
```

Here the first term uses $`\sigma\nabla m_j=\nabla T_j-m_j\nabla\sigma`$, which specifies the expression without division by $`\sigma`$. On the zero set of $`\sigma`$ these derivatives vanish almost everywhere. Equivalently, in distributions,

```math
 R_n=e\cdot\nabla(\sigma h_n)
       +\partial_\theta\big((e^\perp\cdot\nabla\sigma)h_n\big).
```

The coefficient of $`e^{-ij\theta}`$ is

```math
 c_{j+1}\big(\partial T_{j+1}+j m_{j+1}\partial\sigma\big)
 +c_{j-1}\big(\bar\partial T_{j-1}-j m_{j-1}\bar\partial\sigma\big).
```

The two parentheses sum to zero by (2). The apparent jump of the multiplier at zero contributes nothing. For $`j=1`$ the second parenthesis vanishes since $`m_0=1`$, for $`j=-1`$ the first does, and at zero both neighboring modes vanish. The remaining coefficients are differences of cutoffs of size $`O(1/n)`$ times the first parenthesis, supported in $`n-1\le |j|\le 2n+1`$. By (1), (3) and Parseval,

```math
 \|R_n\|_{L^2(B\times S^1,\,dx\,dy\,d\theta_0)}^2
 \ \le\ \frac{C}{n^2}\sum_{n-1\le |j|\le2n+1}
 \left(1+|j|+j^2\|m_{j+1}\nabla\sigma\|_{L^2(B)}^2\right)\le C' .
```

Since the frequency support goes to infinity, $`R_n`$ converges weakly to zero in this space.

## 3. Testing along the one-sided loops

The first part of (1) gives a density $`u(p,\theta)`$ of $`\mu_p`$ relative to $`d\theta_0`$ with $`\sigma u\in L^2`$ locally. Indeed a probability with square-summable Fourier coefficients has the $`L^2`$ density given by its Fourier series. In the same weighted norm $`h_n`$ converges to $`h=Hu`$, the fiberwise Hilbert transform. Thus

```math
 \int_B\sigma^2\int |h_n-h|u\,d\theta_0\,dx\,dy\longrightarrow0 . \tag{4}
```

On almost every sampled loop all the finitely or countably many $`T_j`$ used here have absolutely continuous traces on chart subarcs. This follows from their $`W^{1,2}`$ regularity and the arclength occupation density in $`L^2`$, by the same approximation as in Section 3 of the Sobolev proof. The trace of $`\sigma`$ is continuous and strictly positive there. Consequently $`m_j=T_j/\sigma`$ can be differentiated along these arcs. Using the Euclidean velocity angle equation in the Sobolev proof, the resulting identity along the curve is

```math
 \frac{d}{dl} h_n(p(l),\theta(l))=R_n(p(l),\theta(l))/\sigma(p(l)), \tag{5}
```

where $`l`$ is Euclidean arclength. The formulas for the finite sums agree along overlapping arcs with consistently chosen orientation. Equality almost everywhere there follows from occupation and the frame change law for the moments, and continuity of traces gives equality everywhere on the overlaps.

Parametrize each loop by weighted arclength $`t\in[0,1]`$ and lift continuously to the orientation cover, taking both choices of initial sheet with equal probabilities. Use the orientation on this cover to evaluate $`h_n`$ and $`h`$. The densities and (1) pull back in each lifted chart. The occupation in $`dt`$ on the base has density $`\sigma^2 u/A`$ relative to $`dx\,dy\,d\theta_0`$, where $`A`$ is the total weighted area. The additional choice of initial sheet splits this equally. The expression in (4) proves convergence of the evaluations of $`h_n`$ to those of $`h`$ in $`L^1`$ of the loop probability times $`dt`$, using a finite covering. Each evaluation of $`h_n`$ is absolutely continuous in time, with endpoint values opposite because the loop is one-sided. Equation (5) gives its time derivative $`R_n/\sigma^2`$ in any oriented chart.

We spell out how to pass to the limit here. Restrict the lifted loop probability to loops on which the minimum of the continuous trace of $`\rho`$ is at least $`1/j`$, for an arbitrary fixed integer $`j>0`$. These measurable sets increase to full measure. One can equivalently use the essential infimum in the arclength parameter. Work with a finite partition of unity supported on compact subcharts of the cover. On the restricted loops the trace of $`\sigma`$ is bounded below by a positive chart-dependent constant. For any bounded measurable function of the lifted loop and time, the mean integral of the time derivative against that function and a partition factor is a pairing of $`R_n`$ with a fixed $`L^2(dx\,dy\,d\theta_0)`$ function. Indeed disintegrate the bounded test with its restriction and partition factor over the evaluation at the current unit tangent. The density $`\sigma^2 u/(2A)`$ cancels the denominator $`\sigma^2`$. The remaining function is bounded by a constant times $`u`$ on a set where $`\sigma`$ is bounded below. This is in $`L^2`$ by (1). Thus these pairings tend to zero by weak convergence.

Test with an arbitrary bounded loop function times the indicator of a fixed time interval. The fundamental theorem on individual loops implies that the increments of $`h_n`$ over that interval tend weakly to zero against all bounded loop functions. The interval $`[0,1]`$ and the opposite endpoint values give the same conclusion for the initial values. To pass directly to the time integral, write each evaluation as the initial value plus the integral of its derivative. Testing against a bounded function of the loop and time, Fubini turns the derivative term into another pairing of the kind just treated. We conclude from the $`L^1`$ convergence that $`h=0`$ on almost every restricted loop at almost every time. Let $`j`$ tend to infinity. Occupation then yields $`u\,Hu=0`$ almost everywhere over points and angles with $`\sigma>0`$.

## 4. The fiber conclusion

On almost every such fiber the function $`u+iHu`$ belongs to $`L^2`$ and has only nonnegative angular frequencies, with mean one. Its square is in $`L^1`$, still has only nonnegative frequencies and is real by $`u\,Hu=0`$. It is therefore constant, with mean one. This follows directly by approximating the original function by its finite nonnegative-frequency sums in $`L^2`$. Hence the analytic power series with boundary data $`u+iHu`$ has square one in the disk. Its value at zero is one, so it is identically one. This proves uniformity.

For the last assertion, uniform directions make the expected transverse crossing count equal to $`2/(\pi A)`$ by Section 3 of the least-genus reduction. That count is at most one. Thus a least-genus counterexample with $`A\lt2/\pi`$ must violate (1). This argument does not assume differentiability of a geodesic flow.

A separate OpenAI Codex session checked this written proof. See <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/gromov-circle-filling/REVIEW.md>. There is no Lean verification.
