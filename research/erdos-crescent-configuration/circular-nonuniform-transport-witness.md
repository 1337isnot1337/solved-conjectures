# A nonuniform angular law passes the endpoint-resolved pin relaxation

**Erdős #217, issue #1188. An exact model obstruction, not a crescent.** The entire limiting transport system (1)–(2) of [endpoint-resolved pin transport](circular-endpoint-pin-transport.md), including original ranks, two edge marginals and the one-apex base budget, admits a smooth strictly positive nonuniform density. Consequently those constraints alone cannot force the surviving circle laws to be uniform, let alone settle finite realizability.

## Assign the highest ranks to short chords

Let $`f(x)=1+10^{-3}\cos(2\pi x)`$ on the unit-period circle, $`\mu=f(x)\,dx`$, $`r_0=7/8`$, and $`t\in(0,1/2)`$. Write
```math
 C(t)=\int\min(f(x),f(x+t))\,dx,\qquad
 g_t(x)=\frac{\min(f(x),f(x+t))}{C(t)} .
```
For ranks $`r\in(r_0,1)`$, put the color measure $`\Theta`$ on $`t=2(1-r)`$ with $`r`$-marginal $`dr`$. This gives angular density $`1/2`$ on $`0<t<1/4`$ for these colors. Define the conditional outgoing measure at each such color as $`r g_t(x)\,dx`$, and the incoming one by translation through $`t`$. These measures have mass $`r`$, and both are dominated by $`\mu`$: $`r\le C(t)`$ since the variation of $`f`$ is $`0.004`$ and hence $`1-C(t)\le0.002t<t/2=1-r`$. This construction does not attempt to put the highest ranks on all angular chords.

## Use the residual edges for the lower ranks

Let
```math
 b(x,t)=f(x)f(x+t)
         -\mathbf 1_{t<1/4}\,\frac{1-t/2}{2}\,g_t(x),
 \qquad A(t)=\int b(x,t)\,dx .
```
The first term is the required $`(x,t)`$ marginal of outgoing edges. The second is the just-chosen high-rank outgoing contribution. For reference, when $`f=1`$, $`b`$ has the value $`b_0(t)=1-\mathbf 1_{t<1/4}(1-t/2)/2`$, always between $`1/2`$ and $`1`$. In our example $`0.999\le f\le1.001`$, $`C\ge0.999`$ and $`0.999\le g_t\le1.003`$. These give $`|b-b_0|<0.004`$ (the product differs from 1 by at most $`0.002001`$). Thus $`b>0`$, $`A\le1.004`$, and
```math
       h_t(x):=b(x,t)/A(t)
       \ \le\ (b_0+0.004)/(b_0-0.004)\ <\ 1.017 .
```

The total mass of $`b`$ is $`r_0^2/2`$, since the required edge mass is $`1/2`$ and the high-rank piece has mass $`\int_{r_0}^1r\,dr`$. For $`0<r<r_0`$ define
```math
  \Theta(dt,dr)=\frac{2A(t)}{r_0^2}\,dt\,dr,\qquad
  E^+(dx\mid t,r)=r h_t(x)\,dx .
```
The angle integral of the color density is one, so the low-rank $`\Theta`$ has the required $`r`$-marginal $`dr`$. Integrating the outgoing measure over these ranks gives exactly $`b(x,t)\,dx\,dt`$. Let $`E^-`$ again be its angular translate through $`t`$. The source and target caps hold because $`r_0\cdot1.017<0.999`$; also $`r_0<C(t)`$ everywhere. Thus the full $`E^+`$ and $`E^-`$ have exactly the independent pair marginals required in the relaxation.

## The pins fit with slack at every base

The joint edge measures $`E^\pm`$ have densities $`e^\pm(x,t,r)`$ relative to $`dx\,\Theta(dt,dr)`$. Choose
```math
                    dP=[e^++e^--f(x)]_+\,dx\,d\Theta .
```
Because each $`e^\pm\le f(x)`$, this satisfies all incident-edge pin bounds in (1), including $`P\le E^+,E^-`$.

It remains to check the base budget (2). The $`(x,t)`$ projection of the high-rank part of $`P`$ has density at most $`1.003/2=0.5015`$, by domination by the high-rank $`E^+`$. The low-rank contribution has density bounded by
```math
 \frac{2\cdot1.004}{r_0^2}
       \int_0^{r_0}(2\cdot1.017\,r-0.999)_+\,dr
 < 0.4 .
```
For example, bound the prefactor by $`2.63`$; the integral equals $`(2\cdot1.017\cdot r_0-0.999)^2/(4\cdot1.017)`$. All decimals in these checks denote exact terminating rationals. Therefore the full projected pin density $`p(x,t)`$ is less than $`0.902`$ everywhere it is defined. At each base, the two inverse branches (one per endpoint order) have Jacobian two, so the symmetrized density is
```math
 \frac{p(x,t)+p(x+1/2,1/2-t)}4
       < 0.451
       < \frac12(0.999)^2
       \le \frac12 f(x-t)f(x+t).
```
This is exactly (2), with strict slack. The diagonal of the base product carries no mass.

The witness uses only continuum measures. It gives neither exact equal-distance edge colorings of finite sets nor finite configurations in general position. It shows that the endpoint-resolved relaxation needs an additional condition, for example one linking several colors along actual paths or using second-order geometry of radial deviations.
