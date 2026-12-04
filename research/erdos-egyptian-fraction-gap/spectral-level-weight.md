# Transfer the averaged spectral level multiplicity to the input norm

Status: partial proof about one multiplier in Erdős #287, issue #238. Keeps the analytic estimates of [Peng, Appendix A, equation (22)](https://hexagonmath.org/pdf/2612.00039v1#page=26) as inputs. Does not prove those estimates independently or solve the conjecture.

## Weighted spectral Cauchy

Let m(l) count the pairs (u,v') at each level l=uv' in the completion block. For pairs that occur, use weights 1/m(l) and m(l) on the first and second columns of the spectral Cauchy inequality, respectively. These weights depend only on the level. The unweighted proof uses the same infinity-column coefficient A_f for every pair at a level; the second column B_{u,v',f} can depend on the pair and on the cusp. At fixed separated Fourier parameters:
```
 sum_{u,v',f} Y1^(2r_f) |A_f|^2/m(uv')
    = sum_{l occupied,f} Y1^(2r_f) |A_f|^2,
 sum_{u,v',f} m(uv') Y2^(2r_f) |B_{u,v',f}|^2
    << (1+T/L) sum_{u,v',n} m(uv') |B_{u,v',n}|^2.
```
The first sum is bounded by the same two unweighted level averages in Appendix A, now without their outside maximum multiplicity. The second inequality is the same fixed-level estimate pair by pair, multiplied by a nonnegative constant at that pair. No weighted spectral large sieve or equidistribution of exceptional eigenvalues in the levels is required. This relies on the level independence of the infinity column after Fourier separation and on having a uniform majorant for the transformed test. Both are used by the original Cauchy step.

Consequently, in the averaged exceptional part of (22), replace the product of the unweighted coefficient norm and sqrt(max tau(l)) by the norm with squared weight m(uv'). Bounding m(l)<=tau(l) is enough; the original bound is an immediate corollary. The fixed-level and Poisson-zero contributions may be left unchanged.

## Type I coefficients make this a logarithmic cost

At fixed stripped data in [Peng, §5.2](https://hexagonmath.org/pdf/2612.00039v1#page=13), the level indexed by (q,r1',r2') is BF q ℓ^2 r1'r2'. The extra squared-norm weight is at most
```
 tau(BF ℓ^2) tau(q) tau(r1') tau(r2').
```
On inserting this weight into the [weighted Type I determinant count](type-i-mean-determinants.md), it adds one fixed divisor power on each of r1' and r2'. The q factor is outside the fixed-q count. When summing in q it can be averaged with the ordinary divisor mean on the dyadic q-block; this retains both regimes and their length monomials, up to fixed log powers. The small-data factor tau(BF ℓ^2) is retained explicitly. This statement isolates the level multiplier, before carrying the separate auxiliary root-label and smooth-factor budgets into the full expression. If the q count has additional divisor powers they must be paid jointly, not assumed absent.

The move would not work by merely replacing max tau(l) with its mean in the original unweighted spectral inequality. It works here because the level weight can be transferred to the controllable, structured input column. Arbitrary B can concentrate on one level, so there is no claim of a smaller operator bound for arbitrary unweighted B.

## Checks

For 1,521 signed finite models with integer pairs (u,v') in dyadic blocks, I checked the exact weighted Cauchy bound and its comparison with the maximum-fiber bound. The weighted bound was strictly smaller in 1,444 cases; the models contained 77,875 pairs. This checks the elementary transfer, not the spectral theory.

This removes one remaining worst-case divisor loss in the averaged Type I spectral block at a fixed stripped choice. It does not quantify a revised common starting point, audit the analytic inputs, or bridge the finite range.
