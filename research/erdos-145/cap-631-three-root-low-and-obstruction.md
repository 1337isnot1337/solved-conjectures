# Low total slope exponent and a comparable-radius obstruction

**Erdős dot 2, #145. Unreviewed partial checkpoint.** Keep the bottom full-power-four band $0.15789\le h\le0.1602$ and the genuinely linear $D$ in the quadratic cap $(6,3,1)$. The three-root branch is now handled when $E\le0.390$. The higher, comparable-radius case is not handled; the fourth moment and the full conjecture remain open.

## Cover up to the total exponent 0.390

Use the [first three-root checkpoint](cap-631-three-root-localization.md), with stage exponent $z$, clipped radii $s\ge u\ge w$, and $E=s+u+w$. Remove $s\ge r_0(h)$ by the fixed-component root-neighborhood count. Remove $`s\le2z-p_*-2\varepsilon`$ by the root-free criterion. The original $E<0.215$ bound still applies. In the remaining region, $s\ge0.091$ and $s\le r_0(h)<z$ by a fixed margin.
- If $u\le0.08$, the two outside exponents total at most $0.16$. Use the [one-pole estimate](one-pole-slow-others.md) with its full $B=0.16$ allowance. Roots outside the small fixed disk cost only fixed factors.
- If $u\ge0.08$ and $w\le0.04$, the [uneven pair](split-uneven-pole-rank.md) or [balanced pair](balanced-intermediate-poles.md) theorem applies with outside exponent at most $0.04$. The root is away from the stage scale, so no balanced stage-width exception is needed.
- For $u\ge0.08$, $w\ge0.04$ and $0.215\le E\le0.390$, use the degree-six/seven/eight interpolants and one-, two-, or three-pole flags from the preceding checkpoint.

For this last case the [exact checker](check_cap_631_three_root_low.js) takes affine coordinates $(h,z-h,z-s,s-u,E)$. It splits at $E=0.365$ to keep the eighth-jet tail bound concave on each box. It certifies 1,687 boxes, using 54 one-pole, 52 two-pole and 1,581 three-pole witnesses. There were 3,374 visits, one empty box, and 144,321 exact corner tests. An earlier attempt to run a single box cover up to $E=0.418$ did not certify the near-comparable region; do not infer that higher cutoff.

## An explicit limitation of the grouped-flag saving

At $(h,z,s,u,w)=(0.158,0.158,0.1485,0.1485,0.1485)$, use $p=4h/3$ and optimistically drop all separation and projection losses, including taking $R=0$. This is below the raw root-window cutoff and above the new low-total bound. Selecting fewer than three poles cannot separate retained and excluded radii, and splitting three poles into different radial flags is not justified. The root-free test also fails. For the grouped flag, the best possible interpolation saving in the existing scheme is $\beta=0.330$, with order seven. At orders six and eight it is $0.2845$ and $0.3205$; all higher orders have smaller data bounds since $z>s$.

Let $am$ be the number of pure columns and $m$ the number of linear-cofactor columns, with $a\ge0$ (asymptotic ratios are enough here). In the original degree/index rearrangement, the total Taylor-degree sum starts at $(a+1)^2m^2/2+O(m)$ and the integer cost is $p(a^2+1)m^2/2+O(m)$. The highest degrees assigned to a grouped pole fraction $x$ have sum $[(a+1)x-x^2/2]m^2+O(m)$; the cofactor index gain is $Jx^2m^2/2+O(m)$ and the rank gain is $\beta x^2m^2/12+O(m)$, where $J=s+\beta/6$. Thus the optimistic saving at $x=3/4$ is
```math
 \frac{-2528a^2+4476a-2231}{96000}.
```
Its discriminant is $-2,525,296$. Changing just the pure/cofactor aspect ratio in this criterion cannot exclude this scale. This is an obstruction to the sufficient bound, not to the existence of a different determinant argument.

## Real compatibility of the scale

Put $\lambda=X^{-0.1485}$, $L=X^{-0.158}$ and $f=(1+\xi)^{-2}$. Choose coefficients so that $U_0=\lambda^3$, $U_1=U_2=0$, $U_3=1$ for $U=B+2Df$. This determines $B$ as the degree-three truncation of $\lambda^3+\xi^3-2Df$ for each $D=D_0+D_1\xi$. Set
```math
 D_0=-13/50+(11/25)\lambda^3,\qquad
 D_1=-5/16+\lambda^3/2,
 \qquad A=-[Bf+Df^2]_{\le6}.
```
The seventh and eighth coefficients of $W=A+Bf+Df^2$ are respectively $-8\lambda^3+5+16D_1$ and $9\lambda^3-6+25D_0-40D_1$, both zero. Its ninth coefficient is $-10\lambda^3+7-60D_0+73D_1=-17/80+O(\lambda^3)$. On bounded $t$-disks, $\lambda^{-3}U(\lambda t)\to1+t^3$, showing three roots of radius comparable to $\lambda$. No fourth root approaches zero since the limiting $U$ has order exactly three. On $L/2\le\xi\le L$ the small solution of $W+Ue+De^2=0$ is positive and $O(L^9/\lambda^3)=O(X^{-0.9765})$, inside the positive strip of width $X^{-0.842}$. This example is only in real normalized coordinates. It does not give lattice witnesses or a counterexample to a strip-count estimate.
